/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedTailBound
public import Unisono.Solutions.Adaptive.UnifiedEstRun
public import Unisono.Solutions.Adaptive.UnifiedTransportBound
public import Unisono.Solutions.Adaptive.AlgorithmPlayoutBridge
public import Unisono.Solutions.Adaptive.AlgorithmCodedDelivery
public import Unisono.Solutions.Adaptive.AlgorithmDeviceFilter
public import Unisono.Solutions.Adaptive.UnifiedOptimal
public import Unisono.Solutions.Adaptive.UnifiedSliceDisturbances
public import Unisono.Solutions.Adaptive.UnifiedSliceNoise
public import Unisono.Spec.Models.UnifiedWorldGauge


/-!
# Local-Speaker Playout Contract, Invariants, and Deterministic Jump Decomposition

Part 1 of the unconditional closed-loop local-speaker playout and `< 1 / 16` mute-rate proof on
`UnifiedWorld`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}


/-! ## Section 1: Hardware Contract, Concrete Witness, and Pure-Abel Certificate Engine -/

section ContractAndCertificate

/-- Zero-leakage local hardware provisioning contract on `(dep, lookahead, u)` depending solely on
known `Deployment H R`, `lookahead`, and `u` (zero environment or disturbance parameters). -/
structure LocalPlayContract (dep : Deployment H R) (lookahead : ℕ+) (u : ℝ) : Prop where
  hR : 0 < R
  hlocal : ∀ r : Fin R, dep.host r = dep.sender
  hrate : 44100 ≤ dep.rate
  hcapDur_lo : 33 / 10000 ≤ (dep.devBlockSize none : ℝ) / dep.rate
  hcapDur_hi : (dep.devBlockSize none : ℝ) / dep.rate ≤ 7 / 2000
  houtDur_lo : ∀ r : Fin R, 33 / 10000 ≤ (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
  houtDur_hi : ∀ r : Fin R, (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate ≤ 7 / 2000
  hlead_lo : ∀ r : Fin R, 9 / 4000 ≤ dep.speakerLead r
  hlead_hi : ∀ r : Fin R, dep.speakerLead r ≤ 1 / 400
  hcapBuf : 20 ≤ (dep.captureBuffer : ℝ) * ((dep.devBlockSize none : ℝ) / dep.rate)
  hlookahead : ((lookahead : ℕ) : ℝ) + 3 ≤ dep.rate / 7000
  hu_nonneg : 0 ≤ u
  hu_le : u ≤ 1 / 400

/-- Weight regime for local closed-loop playout on `UnifiedWorld`: either `c.latency = 0` or
`c.tracking > 0` with `c.latency / (2 * c.tracking) ≤ 1 / 10000` (`≤ 0.1 ms` optimal base-target
shift), which includes all-6-nonzero physical audio weights such as `⟨1, 1 / 5000, 1, 1, 1, 1⟩`. -/
def LocalWeightOk (c : Weights) : Prop :=
  c.latency = 0 ∨ (0 < c.tracking ∧ (c.latency : ℝ) / (2 * (c.tracking : ℝ)) ≤ 1 / 10000)

private theorem unifiedBaseTarget_local_bounds {dep : Deployment H R} {lookahead : ℕ+}
    {c : Weights} {u adaptTime : ℝ} {ermWindow : ℕ} (hw : LocalWeightOk c) {t : ℝ} (ht : 0 ≤ t) :
    let p := (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base
    t - 1 / 10000 ≤ unifiedBaseTarget p t ∧ unifiedBaseTarget p t ≤ t := by
  intro p
  have hwL : p.weights.latency = (c.latency : ℝ) := rfl
  have hwT : p.weights.tracking = (c.tracking : ℝ) := rfl
  unfold unifiedBaseTarget
  rw [hwL, hwT]
  rcases hw with h0 | ⟨hTpos, hratio⟩
  · have hL0 : (c.latency : ℝ) = 0 := by exact_mod_cast h0
    rw [hL0]
    by_cases hT0 : (c.tracking : ℝ) = 0
    · simp only [hT0, ↓reduceIte]; exact ⟨by linarith, le_rfl⟩
    · simp only [hT0, ↓reduceIte, zero_div, sub_zero, max_eq_right ht]; exact ⟨by linarith, le_rfl⟩
  · have hTposR : (0 : ℝ) < (c.tracking : ℝ) := by exact_mod_cast hTpos
    have hTne : (c.tracking : ℝ) ≠ 0 := hTposR.ne'
    simp only [hTne, ↓reduceIte]
    have hnn : 0 ≤ (c.latency : ℝ) / (2 * (c.tracking : ℝ)) :=
      div_nonneg (NNReal.coe_nonneg _) (by linarith)
    exact ⟨le_trans (by linarith) (le_max_right _ _), max_le ht (by linarith)⟩

/-- Concrete `48 kHz` / `168`-sample (`3.5 ms`) local single-host witness deployment. -/
def localAudioWitnessDep : Deployment Unit 1 where
  rate := 48000
  rate_pos := by norm_num
  sender := ()
  host := fun _ => ()
  hosts_covered := fun h => Or.inl (Subsingleton.elim h ())
  device := fun r => r
  device_idem := fun _ => rfl
  device_host := fun _ => rfl
  devBlockSize := fun _ => 168
  devBlockSize_pos := fun _ => by decide
  speakerLead := fun _ => 1 / 400
  speakerLead_pos := fun _ => by norm_num
  captureBuffer := 6000
  captureBuffer_pos := by decide
  messages := 500
  messages_pos := by decide
  frames := 48000
  frames_pos := by decide

/-- Machine-checked non-vacuity of `LocalPlayContract` on standard `48 kHz` local audio hardware. -/
theorem exists_localPlayContract :
    ∃ (dep : Deployment Unit 1) (lookahead : ℕ+) (u : ℝ),
      Real.exp (2 * maxClockLogRate) - 1 < u ∧ LocalPlayContract dep lookahead u := by
  refine ⟨localAudioWitnessDep, ⟨1, by decide⟩, 1 / 500, ?_, ?_⟩
  · rw [show 2 * maxClockLogRate = (1 / 1000 : ℝ) by unfold maxClockLogRate; norm_num]
    have hbd := Real.exp_bound (x := (1 / 1000 : ℝ)) (n := 2) (by norm_num) (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at hbd
    have habs := (abs_le.mp hbd).2; norm_num at habs; linarith
  · refine ⟨by decide, fun _ => rfl, ?_, ?_, ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_,
      ?_, ?_, by norm_num, by norm_num⟩ <;> (dsimp [localAudioWitnessDep]; norm_num)

/-! ### Integer fixed-point (`10^8`) arithmetic, elementary bounds, and pure-Abel certificate -/

def zScale : ℤ := 100000000
def zToR (a : ℤ) : ℝ := (a : ℝ) / (zScale : ℝ)
theorem zScale_pos_int : (0 : ℤ) < zScale := by decide
theorem zScale_pos_real : (0 : ℝ) < (zScale : ℝ) := by unfold zScale; norm_num
def zMulHi (a b : ℤ) : ℤ := (a * b + zScale - 1) / zScale
def zMulLo (a b : ℤ) : ℤ := (a * b) / zScale
def zDivHi (a b : ℤ) : ℤ := (a * zScale + b - 1) / b
def zDivLo (a b : ℤ) : ℤ := (a * zScale) / b

private theorem int_le_ceil_div (n : ℤ) {d : ℤ} (hd : 0 < d) : n ≤ d * ((n + d - 1) / d) := by
  have := Int.mul_ediv_add_emod (n + d - 1) d; have := Int.emod_lt_of_pos (n + d - 1) hd; linarith
private theorem int_floor_div_le (n : ℤ) {d : ℤ} (hd : 0 < d) : d * (n / d) ≤ n := by
  have := Int.mul_ediv_add_emod n d; have := Int.emod_nonneg n hd.ne'; linarith

theorem zMulHi_ge (a b : ℤ) : zToR a * zToR b ≤ zToR (zMulHi a b) := by
  unfold zToR zMulHi; have hS := zScale_pos_real
  have h : ((a * b : ℤ) : ℝ) ≤ (zScale : ℝ) * (((a * b + zScale - 1) / zScale : ℤ) : ℝ) := by
    exact_mod_cast int_le_ceil_div (a * b) zScale_pos_int
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hS hS) hS]; push_cast at h; nlinarith

theorem zMulLo_le (a b : ℤ) : zToR (zMulLo a b) ≤ zToR a * zToR b := by
  unfold zToR zMulLo; have hS := zScale_pos_real
  have h : (zScale : ℝ) * (((a * b) / zScale : ℤ) : ℝ) ≤ ((a * b : ℤ) : ℝ) := by
    exact_mod_cast int_floor_div_le (a * b) zScale_pos_int
  rw [div_mul_div_comm, div_le_div_iff₀ hS (mul_pos hS hS)]; push_cast at h; nlinarith

theorem zDivHi_ge (a : ℤ) {b : ℤ} (hb : 0 < b) : zToR a / zToR b ≤ zToR (zDivHi a b) := by
  unfold zToR zDivHi; have hS := zScale_pos_real; have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have h : ((a * zScale : ℤ) : ℝ) ≤ (b : ℝ) * (((a * zScale + b - 1) / b : ℤ) : ℝ) := by
    exact_mod_cast int_le_ceil_div (a * zScale) hb
  rw [div_div_div_cancel_right₀ hS.ne', div_le_div_iff₀ hbR hS]; push_cast at h; nlinarith

theorem zDivLo_le (a : ℤ) {b : ℤ} (hb : 0 < b) : zToR (zDivLo a b) ≤ zToR a / zToR b := by
  unfold zToR zDivLo; have hS := zScale_pos_real; have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have h : (b : ℝ) * (((a * zScale) / b : ℤ) : ℝ) ≤ ((a * zScale : ℤ) : ℝ) := by
    exact_mod_cast int_floor_div_le (a * zScale) hb
  rw [div_div_div_cancel_right₀ hS.ne', div_le_div_iff₀ hS hbR]; push_cast at h; nlinarith

private theorem zToR_ediv_nat_le (a : ℤ) {k : ℕ} (hk : 0 < k) :
    zToR (a / (k : ℤ)) ≤ zToR a / (k : ℝ) := by
  unfold zToR; have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have h : ((k : ℤ) : ℝ) * ((a / (k : ℤ) : ℤ) : ℝ) ≤ (a : ℝ) := by
    exact_mod_cast int_floor_div_le a (by exact_mod_cast hk)
  rw [div_div, div_le_div_iff₀ zScale_pos_real (mul_pos zScale_pos_real hkR)]
  push_cast at h; nlinarith [zScale_pos_real]

private theorem real_exp_le_pade11 {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x < 2) :
    Real.exp x ≤ (2 + x) / (2 - x) := by
  rw [le_div_iff₀ (sub_pos.mpr hx2)]
  let g : ℝ → ℝ := fun t => (2 - t) * Real.exp t - (2 + t)
  let g' : ℝ → ℝ := fun t => (1 - t) * Real.exp t - 1
  have hg'_d : ∀ t, HasDerivAt g' (-t * Real.exp t) t := fun t => by
    convert (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).mul
      (Real.hasDerivAt_exp t)).sub (hasDerivAt_const t (1 : ℝ)) using 1
    simp only [Pi.sub_apply]; ring
  have hg_d : ∀ t, HasDerivAt g (g' t) t := fun t => by
    convert (((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id' t)).mul
      (Real.hasDerivAt_exp t)).sub ((hasDerivAt_const t (2 : ℝ)).add (hasDerivAt_id' t)) using 1
    show (1 - t) * Real.exp t - 1 = _; simp only [Pi.sub_apply]; ring
  have hg'_a : AntitoneOn g' (Set.Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t _ => (hg'_d t).continuousAt.continuousWithinAt)
    (fun t _ => (hg'_d t).differentiableAt.differentiableWithinAt) fun t ht => by
      rw [(hg'_d t).deriv]; have : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      nlinarith [Real.exp_pos t]
  have hg_a : AntitoneOn g (Set.Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t _ => (hg_d t).continuousAt.continuousWithinAt)
    (fun t _ => (hg_d t).differentiableAt.differentiableWithinAt) fun t ht => by
      rw [(hg_d t).deriv]
      simpa [g'] using hg'_a (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
        (interior_subset ht) (interior_subset ht)
  have hle := hg_a (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx0 hx0
  simp only [g, sub_zero, Real.exp_zero, mul_one, add_zero, sub_self] at hle; linarith

def zTaylorHorner (u : ℤ) : ℕ → ℤ → ℤ
  | 0, acc => acc
  | k + 1, acc => zTaylorHorner u k (zScale + zMulLo u acc / ((k + 1 : ℕ) : ℤ))
def zTaylorExpLo (u : ℤ) : ℤ :=
  if u ≤ 0 then zScale else zTaylorHorner (min u (16 * zScale)) 12 zScale

private theorem zTaylorHorner_ge_scale {u : ℤ} (hu : 0 ≤ u) :
    ∀ (k : ℕ) (acc : ℤ), zScale ≤ acc → zScale ≤ zTaylorHorner u k acc
  | 0, _, h => h
  | k + 1, acc, hacc => zTaylorHorner_ge_scale hu k _ (by
      have h1 : 0 ≤ zMulLo u acc :=
        Int.ediv_nonneg (mul_nonneg hu (zScale_pos_int.le.trans hacc)) zScale_pos_int.le
      have h2 : 0 ≤ zMulLo u acc / ((k + 1 : ℕ) : ℤ) := Int.ediv_nonneg h1 (by omega)
      linarith)

private theorem zTaylorHorner_le {u : ℤ} (hu : 0 ≤ u) :
    ∀ (k m : ℕ) (acc : ℤ),
      zToR acc ≤ ∑ j ∈ Finset.range (m + 1),
        (k.factorial : ℝ) / ((k + j).factorial : ℝ) * zToR u ^ j →
      zToR (zTaylorHorner u k acc) ≤ ∑ j ∈ Finset.range (k + m + 1),
        zToR u ^ j / (j.factorial : ℝ)
  | 0, _, _, hacc => by
      simpa [zTaylorHorner, Nat.factorial_zero, div_eq_mul_inv, mul_comm] using hacc
  | k + 1, m, acc, hacc => by
      dsimp only [zTaylorHorner]
      have huR : 0 ≤ zToR u := div_nonneg (by exact_mod_cast hu) zScale_pos_real.le
      have hstep : zToR (zScale + zMulLo u acc / ((k + 1 : ℕ) : ℤ))
          ≤ ∑ j ∈ Finset.range (m + 1 + 1),
            (k.factorial : ℝ) / ((k + j).factorial : ℝ) * zToR u ^ j := by
        rw [Finset.sum_range_succ']
        have hadd : zToR (zScale + zMulLo u acc / ((k + 1 : ℕ) : ℤ))
            = 1 + zToR (zMulLo u acc / ((k + 1 : ℕ) : ℤ)) := by
          unfold zToR; push_cast; rw [add_div, div_self zScale_pos_real.ne']
        have hfac : ((k.factorial : ℝ) / ((k + 0).factorial : ℝ)) = 1 := by
          rw [Nat.add_zero, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
        rw [hadd, pow_zero, mul_one, hfac, add_comm]; gcongr
        calc zToR (zMulLo u acc / ((k + 1 : ℕ) : ℤ))
            ≤ zToR (zMulLo u acc) / ((k + 1 : ℕ) : ℝ) := zToR_ediv_nat_le _ (Nat.succ_pos k)
          _ ≤ (zToR u * zToR acc) / ((k + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right (zMulLo_le u acc) (by positivity)
          _ ≤ (zToR u * ∑ j ∈ Finset.range (m + 1),
                ((k + 1).factorial : ℝ) / ((k + 1 + j).factorial : ℝ) * zToR u ^ j)
              / ((k + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hacc huR) (by positivity)
          _ = ∑ j ∈ Finset.range (m + 1),
                (k.factorial : ℝ) / ((k + (j + 1)).factorial : ℝ) * zToR u ^ (j + 1) := by
              rw [Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_
              have hfac' : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
                rw [Nat.factorial_succ, Nat.cast_mul]
              have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              rw [show k + (j + 1) = k + 1 + j by omega, hfac', pow_succ']; field_simp [hne]
      simpa only [show k + (m + 1) + 1 = k + 1 + m + 1 by omega] using
        zTaylorHorner_le hu k (m + 1) _ hstep

theorem zTaylorExpLo_ge_scale (u : ℤ) : zScale ≤ zTaylorExpLo u := by
  unfold zTaylorExpLo; split_ifs with hu
  · exact le_rfl
  · exact zTaylorHorner_ge_scale (le_min (by omega) (by unfold zScale; decide)) 12 zScale le_rfl

private theorem zTaylorExpLo_le {u : ℤ} (hu : 0 ≤ u) :
    zToR (zTaylorExpLo u) ≤ Real.exp (zToR u) := by
  unfold zTaylorExpLo; split_ifs with hle
  · have : u = 0 := by omega
    subst this; simp [zToR, div_self zScale_pos_real.ne']
  · set a := min u (16 * zScale); have ha0 : 0 ≤ a := le_min hu (by unfold zScale; decide)
    have hau : zToR a ≤ zToR u :=
      div_le_div_of_nonneg_right (by exact_mod_cast min_le_left u (16 * zScale)) zScale_pos_real.le
    have hsum := zTaylorHorner_le ha0 12 0 zScale (by
      have hfac : ((Nat.factorial 12 : ℝ) / (Nat.factorial 12 : ℝ)) = 1 :=
        div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 12))
      simp [zToR, div_self zScale_pos_real.ne', hfac])
    exact hsum.trans ((Real.sum_le_exp_of_nonneg
      (div_nonneg (by exact_mod_cast ha0) zScale_pos_real.le) 13).trans (Real.exp_le_exp.mpr hau))

def zExpNegHi (u : ℤ) : ℤ := if u ≤ 0 then zScale else zDivHi zScale (zTaylorExpLo u)

theorem zExpNegHi_ge {u : ℤ} (hu : 0 ≤ u) : Real.exp (-zToR u) ≤ zToR (zExpNegHi u) := by
  unfold zExpNegHi; split_ifs with hle
  · have : u = 0 := by omega
    subst this; simp [zToR, div_self zScale_pos_real.ne']
  · have hden : 0 < zTaylorExpLo u := lt_of_lt_of_le zScale_pos_int (zTaylorExpLo_ge_scale u)
    have hdenR : 0 < zToR (zTaylorExpLo u) := div_pos (by exact_mod_cast hden) zScale_pos_real
    calc Real.exp (-zToR u) = 1 / Real.exp (zToR u) := by rw [Real.exp_neg, one_div]
      _ ≤ 1 / zToR (zTaylorExpLo u) := one_div_le_one_div_of_le hdenR (zTaylorExpLo_le hu)
      _ = zToR zScale / zToR (zTaylorExpLo u) := by unfold zToR; rw [div_self zScale_pos_real.ne']
      _ ≤ zToR (zDivHi zScale (zTaylorExpLo u)) := zDivHi_ge zScale hden

def zExpPosHi (x : ℤ) : ℤ :=
  if x ≤ 0 then zScale else
    let r := zDivHi (32 * zScale + x) (32 * zScale - x)
    let r2 := zMulHi r r; let r4 := zMulHi r2 r2; let r8 := zMulHi r4 r4; zMulHi r8 r8

private theorem zExpPosHi_ge {x : ℤ} (hx0 : 0 ≤ x) (hx16 : x ≤ 16 * zScale) :
    Real.exp (zToR x) ≤ zToR (zExpPosHi x) := by
  unfold zExpPosHi; split_ifs with hle
  · have : x = 0 := by omega
    subst this; simp [zToR, div_self zScale_pos_real.ne']
  · have hS := zScale_pos_real; have hden : 0 < 32 * zScale - x := by unfold zScale at *; omega
    have ht0 : 0 ≤ zToR x / 16 := by unfold zToR; positivity
    have ht2 : zToR x / 16 < 2 := by
      unfold zToR; have hxR : (x : ℝ) ≤ 16 * (zScale : ℝ) := by exact_mod_cast hx16
      linarith [(div_le_iff₀ hS).mpr hxR]
    set r := zDivHi (32 * zScale + x) (32 * zScale - x)
    have hpade : Real.exp (zToR x / 16) ≤ zToR r :=
      (real_exp_le_pade11 ht0 ht2).trans ((le_of_eq (by
        unfold zToR; have hdenR : (0 : ℝ) < (32 * zScale - x : ℝ) := by exact_mod_cast hden
        push_cast; field_simp [hS.ne', hdenR.ne']; ring)).trans (zDivHi_ge _ hden))
    have hsq : ∀ {a : ℤ} {u : ℝ}, 0 ≤ u → u ≤ zToR a → u ^ 2 ≤ zToR (zMulHi a a) := by
      intro a u hu hau; rw [sq]
      exact (mul_le_mul hau hau hu (hu.trans hau)).trans (zMulHi_ge _ _)
    have h4 := hsq (sq_nonneg _) (hsq (sq_nonneg _) (hsq (sq_nonneg _)
      (hsq (Real.exp_pos _).le hpade)))
    rwa [show (((Real.exp (zToR x / 16) ^ 2) ^ 2) ^ 2) ^ 2 = Real.exp (zToR x) by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← Real.exp_natCast_mul]; congr 1; push_cast; ring] at h4

def zExpHi (x : ℤ) : ℤ := if 0 ≤ x then zExpPosHi x else zExpNegHi (-x)
def zExpLo (x : ℤ) : ℤ :=
  if 0 ≤ x then zTaylorExpLo x else if -x ≤ 16 * zScale then zDivLo zScale (zExpPosHi (-x)) else 0

theorem zExpHi_ge {x : ℤ} (hx : x ≤ 16 * zScale) : Real.exp (zToR x) ≤ zToR (zExpHi x) := by
  unfold zExpHi; split_ifs with h0
  · exact zExpPosHi_ge h0 hx
  · have h := zExpNegHi_ge (u := -x) (by omega)
    rwa [show -zToR (-x) = zToR x by unfold zToR; push_cast; ring] at h

private theorem zExpLo_le (x : ℤ) : zToR (zExpLo x) ≤ Real.exp (zToR x) := by
  unfold zExpLo; split_ifs with h0 h16
  · exact zTaylorExpLo_le h0
  · have hhi := zExpPosHi_ge (x := -x) (by omega) h16
    have hden : 0 < zExpPosHi (-x) := by
      by_contra hle; push Not at hle
      have : zToR (zExpPosHi (-x)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle) zScale_pos_real.le
      linarith [Real.exp_pos (zToR (-x))]
    have hnx : zToR (-x) = -zToR x := by unfold zToR; push_cast; ring
    calc zToR (zDivLo zScale (zExpPosHi (-x))) ≤ zToR zScale / zToR (zExpPosHi (-x)) :=
            zDivLo_le zScale hden
      _ = 1 / zToR (zExpPosHi (-x)) := by unfold zToR; rw [div_self zScale_pos_real.ne']
      _ ≤ 1 / Real.exp (zToR (-x)) := one_div_le_one_div_of_le (Real.exp_pos _) hhi
      _ = Real.exp (zToR x) := by rw [hnx, Real.exp_neg, one_div, inv_inv]
  · simp [zToR, (Real.exp_pos _).le]

def zSigmoidHi (x : ℤ) : ℤ := zDivHi zScale (zScale + zExpLo (-x))

theorem zSigmoidHi_ge (x : ℤ) : sigmoid (zToR x) ≤ zToR (zSigmoidHi x) := by
  unfold sigmoid zSigmoidHi
  have hlo : zToR (zExpLo (-x)) ≤ Real.exp (-zToR x) := by
    have h := zExpLo_le (-x); rwa [show zToR (-x) = -zToR x by unfold zToR; push_cast; ring] at h
  have hexp0 : 0 ≤ zExpLo (-x) := by
    unfold zExpLo; split_ifs with h0 h16
    · exact le_trans zScale_pos_int.le (zTaylorExpLo_ge_scale (-x))
    · have hhi := zExpPosHi_ge (by omega : 0 ≤ - -x) h16
      have hpos : 0 < zExpPosHi (- -x) := by
        by_contra hle; push Not at hle
        have : zToR (zExpPosHi (- -x)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle) zScale_pos_real.le
        linarith [Real.exp_pos (zToR (- -x))]
      exact Int.ediv_nonneg (mul_nonneg zScale_pos_int.le zScale_pos_int.le) hpos.le
    · exact le_rfl
  have hden : 0 < zScale + zExpLo (-x) := by linarith [zScale_pos_int]
  have hexpR : 0 ≤ zToR (zExpLo (-x)) := div_nonneg (by exact_mod_cast hexp0) zScale_pos_real.le
  have hadd : zToR (zScale + zExpLo (-x)) = 1 + zToR (zExpLo (-x)) := by
    unfold zToR; push_cast; rw [add_div, div_self zScale_pos_real.ne']
  calc (1 + Real.exp (-zToR x))⁻¹ = 1 / (1 + Real.exp (-zToR x)) := (one_div _).symm
    _ ≤ 1 / (1 + zToR (zExpLo (-x))) := one_div_le_one_div_of_le (by linarith) (by linarith)
    _ = zToR zScale / zToR (zScale + zExpLo (-x)) := by
        rw [hadd]; unfold zToR; rw [div_self zScale_pos_real.ne']
    _ ≤ zToR (zDivHi zScale (zScale + zExpLo (-x))) := zDivHi_ge zScale hden

def zGtailHi (z : ℤ) : ℤ :=
  if z ≤ 0 then zScale
  else zMulHi (min (zScale / 2) (zDivHi (2 * zScale / 5) z)) (zExpNegHi (zMulLo z z / 2))

def zLogHiGo (y : ℤ) : ℕ → ℤ → ℤ → ℤ
  | 0, _, hi => hi
  | f + 1, lo, hi =>
      let m := (lo + hi) / 2; if y ≤ zExpLo m then zLogHiGo y f lo m else zLogHiGo y f m hi
def zLogHi (y : ℤ) : ℤ := zLogHiGo y 12 (-8 * zScale) (8 * zScale)

private theorem zLogHiGo_spec {y : ℤ} :
    ∀ (f : ℕ) (lo hi : ℤ), y ≤ zExpLo hi → y ≤ zExpLo (zLogHiGo y f lo hi)
  | 0, _, _, h => h
  | f + 1, lo, hi, h => by
      unfold zLogHiGo; dsimp only; split_ifs with hm
      · exact zLogHiGo_spec f lo _ hm
      · exact zLogHiGo_spec f _ hi h

theorem zLogHi_ge {y : ℤ} (hy : 0 < y) (hyHi : y ≤ zExpLo (8 * zScale)) :
    Real.log (zToR y) ≤ zToR (zLogHi y) := by
  have hyExp : zToR y ≤ Real.exp (zToR (zLogHi y)) :=
    (div_le_div_of_nonneg_right
      (by exact_mod_cast zLogHiGo_spec 12 (-8 * zScale) (8 * zScale) hyHi)
      zScale_pos_real.le).trans (zExpLo_le _)
  have := Real.log_le_log (div_pos (by exact_mod_cast hy) zScale_pos_real) hyExp
  rwa [Real.log_exp] at this

/-! ### Pure-Abel upper-bound evaluator and single-shot kernel-checked `< 1 / 16` certificate -/

def zAbelGo (f tail : ℤ → ℤ) (M : ℤ) : List ℤ → ℤ
  | [] => 0
  | [c] => zMulHi (max 0 (M - f c)) (tail c)
  | c :: c' :: cs => zMulHi (max 0 (f c' - f c)) (tail c) + zAbelGo f tail M (c' :: cs)

def zAbelPos (f : ℤ → ℤ) (cuts : List ℤ) (M : ℤ) : ℤ :=
  match cuts with
  | [] => M
  | c0 :: _ => (f 0 + f c0 + 1) / 2 + zAbelGo f zGtailHi M cuts

def zAbelMax2 (f : ℤ → ℤ) (cuts : List ℤ) (M : ℤ) : ℤ :=
  match cuts with
  | [] => M
  | c0 :: _ =>
      (f 0 + 3 * f c0 + 3) / 4
        + zAbelGo f (fun c => min (3 * zScale / 4) (2 * zGtailHi c)) M cuts

def cutsG1Z : List ℤ := [50, 100, 150, 200, 250, 300].map (· * (zScale / 100))
def cutsZZ : List ℤ :=
  [25, 50, 75, 100, 125, 150, 175, 200, 250, 300, 350, 400, 450, 500].map (· * (zScale / 100))
def cutsQZ : List ℤ :=
  [25, 50, 75, 100, 125, 150, 200, 250, 300, 350, 400].map (· * (zScale / 100))
def eHiZ : ℤ := zExpHi zScale
def em1HiZ : ℤ := zExpNegHi zScale
def ekZ : ℤ := zExpHi (zScale / 2000)
def emkZ : ℤ := zExpLo (-(zScale / 2000))
def e2kZ : ℤ := zExpHi (zScale / 1000)
def em2kZ : ℤ := zExpLo (-(zScale / 1000))
def evalVolZ (h : ℤ → ℤ) : ℤ :=
  (h zScale + zAbelPos (fun g => h (zExpHi (zSigmoidHi (-(zScale / 2) + g / 2))))
    cutsG1Z (h eHiZ) + 1) / 2
def dLoZ : ℤ := 33 * zScale / 10000
def dHiZ : ℤ := 7 * zScale / 2000
def ldLoZ : ℤ := 9 * zScale / 4000
def ldHiZ : ℤ := zScale / 400
def uHiZ : ℤ := zScale / 400
def laOverRZ : ℤ := (zScale + 6899) / 6900
def dMinZ : ℤ := zMulLo emkZ dLoZ
def dCbSpkZ : ℤ := zMulLo emkZ ldLoZ
def gateFracZ : ℤ :=
  let gTol := zScale / 2 + zDivLo (131 * 12 * zScale / 10000) (9994 * zScale / 10000)
  zMulLo (gTol - 131 * (zExpHi (330 * (zScale / 1000000)) - zScale)) emkZ
def d1Z : ℤ := zMulLo (gateFracZ - zScale / 200) dLoZ
def d2Z : ℤ := d1Z + dMinZ
def dCapZ : ℤ := 2 * zScale / 1000
def epsLinZ : ℤ :=
  zMulHi (zScale / 1000 + (zExpHi (330 * (zScale / 1000000)) - zScale)) (131 * dHiZ)
def epsGpZ : ℤ := 15 * zScale / 10000
def epsPbZ : ℤ := 45 * zScale / 100000
def epsLaZ : ℤ := zMulHi ekZ laOverRZ
def deltaHiZ : ℤ := zMulHi ekZ (ldHiZ + 2 * dHiZ) + dCapZ
def extraLinZ : ℤ :=
  zMulHi (zMulHi ekZ (e2kZ - zScale)) (max (deltaHiZ + 4 * zMulHi ekZ dHiZ) (20 * zMulHi ekZ dHiZ))
def lBaseZ : ℤ :=
  zMulHi e2kZ (ldHiZ + 2 * dHiZ) + zMulHi ekZ dCapZ + 2 * (epsLinZ + epsGpZ + epsPbZ)
    + zMulHi ekZ epsLaZ + extraLinZ + zScale / 10000
def lSupZ : ℤ := zMulHi (26 * dHiZ) ekZ
def lipMarginZ : ℤ := (lSupZ + 19) / 20
def pClkZ : ℤ :=
  3 * (zAbelPos (fun c => min zScale (2 * zGtailHi (zDivLo (8 * zScale) (zExpHi (2 * c / 5)))))
    cutsZZ zScale + 2 * zGtailHi (7 * zScale / 2))
def elZ : ℤ :=
  let fac := zScale + (17 * ((eHiZ + em1HiZ + 1) / 2 - zScale) + 63) / 64
  zMulHi ((fac + 3) / 4) (zExpNegHi (5795 * (zScale / 1000)))
def pJZ (d : ℤ) : ℤ :=
  evalVolZ fun v => zAbelPos (fun z =>
    zExpNegHi (zDivLo (10000 * d) (zMulHi v (zExpHi (zMulHi 64031300 z))))) cutsZZ zScale
def c4Z : ℤ :=
  let ev4 := evalVolZ fun v => let v2 := zMulHi v v; zMulHi v2 v2
  24 * zMulHi ev4 (zExpHi (328 * (zScale / 100))) / zScale + 1
def pFifoTailZ (d : ℤ) : ℤ :=
  let d2m := d + 2 * dMinZ; let denom := 3 * dMinZ * d2m * d2m * d2m
  min zScale ((c4Z * (zScale * zScale * zScale) + denom - 1) / denom)
def pFifoZ (d : ℤ) : ℤ :=
  pJZ d + pJZ (d + dMinZ) + pJZ (d + 2 * dMinZ) + pFifoTailZ d
def pGpOneZ (eps : ℤ) : ℤ :=
  evalVolZ fun v => zAbelPos (fun z =>
    zGtailHi (zDivLo eps (zMulHi (zMulHi (zScale / 10000) v) (zExpHi (2 * z / 5)))))
    cutsZZ (zScale / 2)
def pGpZ : ℤ := 18 * (pGpOneZ epsGpZ + pGpOneZ (9 * zScale / 1000))
def pPbZ : ℤ :=
  zMulHi (2 * (zScale + 400000)) (zGtailHi (zDivLo (231 * (zScale / 100)) 72111100)) + 4000
def pOutZ : ℤ := 2 * (zMulHi (zScale + 400000) (zGtailHi (446 * (zScale / 100))) + 9100)
def pTgtZ : ℤ :=
  let pLo (L : ℤ) : ℤ :=
    zGtailHi (zDivLo (-zLogHi (20 * L)) (7 * zScale / 20))
  zAbelMax2 (fun m => pLo (lBaseZ + (zExpHi (m / 2) + 1999) / 2000)) cutsQZ zScale
    + zDivHi (zMulHi (zExpHi (zScale / 2)) lSupZ) (600 * zScale)
    + zGtailHi (5 * zScale)
def loPenZ : ℤ := zDivHi zScale (44100 * dLoZ)
def mBlkZ : ℤ := zScale + loPenZ + zDivHi (zMulHi ekZ deltaHiZ + laOverRZ) dLoZ
def mSupZ : ℤ := zScale + loPenZ + zDivHi (zMulHi ekZ deltaHiZ + laOverRZ) (20 * dLoZ)
def driftZ : ℤ := zDivHi (zScale + uHiZ - em2kZ) (zScale + uHiZ)
def ratePenZ : ℤ := zDivHi (2 * ekZ) (44100 * zScale)
def pCapDropCbZ : ℤ := (3424 * 2 * c4Z + 3 * dMinZ - 1) / (3 * dMinZ)
def elArrZ : ℤ :=
  let fac := zScale + (17 * ((eHiZ + em1HiZ + 1) / 2 - zScale) + 63) / 64
  let ev1 := evalVolZ id
  let ev3 := evalVolZ fun v => zMulHi (zMulHi v v) v
  let t0 := zMulHi ((fac + 3) / 4)
    (zMulHi (584 * (zScale / 10000)) (zMulHi ev1 (zExpNegHi (578 * (zScale / 100)))))
  let t1 := zMulHi ((fac + 3) / 4)
    (zMulHi (zDivHi (1039 * (zScale / 1000000)) (zMulLo (1000 * dMinZ) (1000 * dMinZ)))
      (zMulHi ev3 (zExpNegHi (324 * (zScale / 100)))))
  t0 + t1
def elBlZ : ℤ := elZ + elArrZ
def pWinZ : ℤ := (2 * 157 * (pFifoZ d1Z + elBlZ) + 94) / 95
def pAncZ : ℤ := (2 * 288 * (pFifoZ d2Z + elBlZ) + 131) / 132
def pSpkSwZ : ℤ := pFifoZ (dMinZ + dCbSpkZ) + elBlZ
def totCertZ : ℤ :=
  pClkZ + zMulHi (zScale + loPenZ) (pFifoZ dCbSpkZ) + zMulHi (zScale + loPenZ) (pFifoZ dCapZ)
    + zMulHi (2 * zScale + 2 * loPenZ) elBlZ + zMulHi (zScale + loPenZ) (elZ + pCapDropCbZ)
    + zMulHi mSupZ (pWinZ + pAncZ + pTgtZ + pPbZ + pSpkSwZ) + zMulHi mBlkZ (pOutZ + pGpZ)
    + driftZ + ratePenZ

theorem certChecks :
    totCertZ ≤ 6250000
      ∧ zSigmoidHi (-350 * (zScale / 100) + 223 * (zScale / 100)) ≤ 22 * zScale / 100
      ∧ zMulHi (zExpNegHi ((3 * zScale / 2 * 14) / 36))
          (zScale - 11 * zScale / 100 + zMulHi (11 * zScale / 100) (zExpHi (3 * zScale / 2)))
        ≤ 77205755
      ∧ ekZ = 100050039 ∧ zExpHi (330 * (zScale / 1000000)) = 100033025
      ∧ dMinZ = 329834 ∧ d1Z = 200879 ∧ d2Z = 530713 := by decide +kernel

theorem chPow36_le : ((77205755 : ℝ) / (zScale : ℝ)) ^ 36 ≤ (9100 : ℝ) / (zScale : ℝ) := by
  unfold zScale; norm_num

end ContractAndCertificate

/-! ## Section 2: Local-Host State Invariants and Asymmetric `deviceFilter` Accuracy -/

section LocalHostInvariants

theorem local_host_eq_sender {dep : Deployment H R} {lookahead : ℕ+} {u : ℝ}
    (hC : LocalPlayContract dep lookahead u) (h : H) : h = dep.sender := by
  rcases dep.hosts_covered h with rfl | ⟨r, hr⟩
  · rfl
  · exact hr.symm.trans (hC.hlocal r)

private theorem unifiedBase_devWin_eq (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) :
    (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.devWin = 131 := by
  unfold paramsOfDeployment deriveUnifiedParams
  dsimp only
  rw [show (4 : ℝ) / ((1 / 2 - 1 / 4) * (1 / 2 - 1 / 4)) = ((64 : ℕ) : ℝ) by norm_num,
    Nat.floor_natCast]

private theorem unifiedBase_cacheCap_pos (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) :
    1 ≤ (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.cacheCap := by
  unfold paramsOfDeployment deriveUnifiedParams; dsimp only; omega

variable [DecidableEq H]

private theorem local_cfg_remotes_nil {dep : Deployment H R} {lookahead : ℕ+} {u : ℝ}
    (hC : LocalPlayContract dep lookahead u) : (UnifiedConfig.ofDeployment dep).remotes = [] := by
  unfold UnifiedConfig.remotes; rw [List.filter_eq_nil_iff]
  intro d _; simp [local_host_eq_sender hC d, UnifiedConfig.ofDeployment]

private theorem local_cfg_peers_nil {dep : Deployment H R} {lookahead : ℕ+} {u : ℝ}
    (hC : LocalPlayContract dep lookahead u) (h : H) :
    (UnifiedConfig.ofDeployment dep).peers h = [] := by
  unfold UnifiedConfig.peers; rw [List.filter_eq_nil_iff]
  intro d _; simp [local_host_eq_sender hC d, local_host_eq_sender hC h]

private theorem runUnifiedHostStep_concat (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ)
    (h : H) (evs : List (HostEvent H R ℝ)) (e : HostEvent H R ℝ) :
    runUnifiedHostStep Nat.floor Int.floor cfg up h (evs ++ [e])
      = unifiedStepHost Nat.floor Int.floor cfg up h
          (runUnifiedHostStep Nat.floor Int.floor cfg up h evs).1 e := by
  unfold runUnifiedHostStep; simp [List.foldl_append]

def SortedHeld (ranges : List (ℕ × ℕ)) (M : ℕ) : Prop :=
  (∀ iv ∈ ranges, iv.1 ≤ iv.2 ∧ iv.2 < M) ∧ ranges.Pairwise (fun a b => a.2 + 1 < b.1)

private theorem insertHeld_mem_gt {lo' : ℕ} :
    ∀ (l : List (ℕ × ℕ)) (n : ℕ), (∀ x ∈ l, lo' < x.1) → lo' < n →
      ∀ y ∈ insertHeld l n, lo' < y.1
  | [], n, _, hn, y, hy => by simp [insertHeld] at hy; subst hy; exact hn
  | (lo, hi) :: tl, n, hl, hn, y, hy => by
      have ha : lo' < lo := hl (lo, hi) List.mem_cons_self
      have htl : ∀ x ∈ tl, lo' < x.1 := fun x hx => hl x (List.mem_cons_of_mem _ hx)
      unfold insertHeld at hy; split_ifs at hy
      · rcases List.mem_cons.mp hy with rfl | hy'; exact hn; exact hl y hy'
      · rcases List.mem_cons.mp hy with rfl | hy'; exact hn; exact htl y hy'
      · exact hl y hy
      · cases tl with
        | nil => simp at hy; subst hy; exact ha
        | cons _ _ =>
            dsimp only at hy; split_ifs at hy
            · rcases List.mem_cons.mp hy with rfl | hy'
              · exact ha
              · exact htl y (List.mem_cons_of_mem _ hy')
            · rcases List.mem_cons.mp hy with rfl | hy'; exact ha; exact htl y hy'
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact ha
        · exact insertHeld_mem_gt tl n htl hn y hy'

private theorem insertHeld_append_high :
    ∀ (ranges : List (ℕ × ℕ)) (n : ℕ), SortedHeld ranges n →
      SortedHeld (insertHeld ranges n) (n + 1)
        ∧ (match ranges.getLast? with
            | some (lo, hi) => (insertHeld ranges n).getLast?
                = some (if hi + 1 = n then lo else n, n)
            | none => (insertHeld ranges n).getLast? = some (n, n))
        ∧ ∀ j, inRanges (insertHeld ranges n) j → inRanges ranges j ∨ j = n
  | [], n, _ => ⟨⟨fun _ h => by simp [insertHeld] at h; subst h; omega, by simp [insertHeld]⟩,
      by simp [insertHeld], fun j ⟨iv, hiv, h1, h2⟩ => by
        simp [insertHeld] at hiv; subst hiv; exact Or.inr (by omega)⟩
  | (lo, hi) :: rest, n, hs => by
      have hhd := hs.1 (lo, hi) List.mem_cons_self; have hpw := List.pairwise_cons.mp hs.2
      have hrest : SortedHeld rest n := ⟨fun iv hiv => hs.1 iv (List.mem_cons_of_mem _ hiv), hpw.2⟩
      unfold insertHeld
      simp only [show ¬ n + 1 < lo by omega, show ¬ n + 1 = lo by omega,
        show ¬ n ≤ hi by omega, ↓reduceIte]
      split_ifs with h4
      · cases rest with
        | nil =>
            refine ⟨⟨fun _ h => by simp at h; subst h; omega, by simp⟩, by simp [h4.symm], ?_⟩
            intro j ⟨iv, hiv, h1, h2⟩; simp at hiv; subst hiv
            by_cases hj : j = n
            · exact Or.inr hj
            · exact Or.inl ⟨(lo, hi), List.mem_cons_self, h1, by omega⟩
        | cons b _ =>
            have := hpw.1 b List.mem_cons_self
            have := hs.1 b (List.mem_cons_of_mem _ List.mem_cons_self); omega
      · obtain ⟨ihS, ihL, ihM⟩ := insertHeld_append_high rest n hrest
        refine ⟨⟨fun iv hiv => ?_, List.pairwise_cons.mpr
          ⟨insertHeld_mem_gt rest n hpw.1 (by omega), ihS.2⟩⟩, ?_, ?_⟩
        · rcases List.mem_cons.mp hiv with rfl | hiv'; omega; exact ihS.1 iv hiv'
        · cases rest with
          | nil => simp [insertHeld, show ¬ hi + 1 = n by omega]
          | cons b rest2 =>
              have hne : insertHeld (b :: rest2) n ≠ [] := by
                intro he; rw [he] at ihL
                cases hgl : (b :: rest2).getLast? <;> simp [hgl] at ihL
              have hgl_eq : ((lo, hi) :: insertHeld (b :: rest2) n).getLast?
                  = (insertHeld (b :: rest2) n).getLast? := by
                cases h : insertHeld (b :: rest2) n with
                | nil => exact absurd h hne | cons _ _ => simp
              cases hgl : (b :: rest2).getLast? with
              | none => simp at hgl
              | some q =>
                  rcases q with ⟨lo2, hi2⟩; rw [hgl] at ihL
                  rw [List.getLast?_cons_cons, hgl]; exact hgl_eq.trans ihL
        · intro j ⟨iv, hiv, h1, h2⟩
          rcases List.mem_cons.mp hiv with rfl | hiv'
          · exact Or.inl ⟨(lo, hi), List.mem_cons_self, h1, h2⟩
          · rcases ihM j ⟨iv, hiv', h1, h2⟩ with ⟨iv2, hiv2, a1, a2⟩ | rfl
            · exact Or.inl ⟨iv2, List.mem_cons_of_mem _ hiv2, a1, a2⟩
            · exact Or.inr rfl

private theorem foldl_insertHeld_range'_high :
    ∀ (len start : ℕ) (ranges : List (ℕ × ℕ)), 0 < len → SortedHeld ranges start →
      SortedHeld ((List.range' start len).foldl insertHeld ranges) (start + len)
        ∧ (match ranges.getLast? with
            | some (lo, hi) => ((List.range' start len).foldl insertHeld ranges).getLast?
                = some (if hi + 1 = start then lo else start, start + len - 1)
            | none => ((List.range' start len).foldl insertHeld ranges).getLast?
                = some (start, start + len - 1))
        ∧ ∀ j, inRanges ((List.range' start len).foldl insertHeld ranges) j →
            inRanges ranges j ∨ j ∈ List.range' start len
  | 0, _, _, h0, _ => absurd h0 (Nat.lt_irrefl 0)
  | 1, start, ranges, _, hs => by
      obtain ⟨h1, h2, h3⟩ := insertHeld_append_high ranges start hs
      exact ⟨h1, h2, fun j hj => by simpa [List.range'] using h3 j hj⟩
  | k + 2, start, ranges, _, hs => by
      rw [List.range'_succ, List.foldl_cons]
      obtain ⟨hs1, hl1, hm1⟩ := insertHeld_append_high ranges start hs
      obtain ⟨hs2, hl2, hm2⟩ := foldl_insertHeld_range'_high (k + 1) (start + 1) _
        (Nat.succ_pos k) hs1
      rw [show start + 1 + (k + 1) = start + (k + 2) by omega] at hs2 hl2
      refine ⟨hs2, ?_, fun j hj => ?_⟩
      · cases hgl : ranges.getLast? with
        | none => rw [hgl] at hl1; rw [hl1] at hl2; simpa using hl2
        | some p =>
            rcases p with ⟨lo, hi⟩; rw [hgl] at hl1; rw [hl1] at hl2
            simpa only [show start + 1 = start + 1 from rfl, ↓reduceIte] using hl2
      · rcases hm2 j hj with h | h
        · rcases hm1 j h with h0 | rfl
          · exact Or.inl h0
          · exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem _ h)

private theorem drop_getLast?_eq {α : Type} {l : List α} {cap : ℕ} (hcap : 1 ≤ cap) (hne : l ≠ []) :
    (l.drop (l.length - cap)).getLast? = l.getLast? := by
  have hdne : l.drop (l.length - cap) ≠ [] := by
    intro h; have := congrArg List.length h; simp at this
    have := List.length_pos_iff.mpr hne; omega
  rw [List.getLast?_eq_some_getLast hdne, List.getLast?_eq_some_getLast hne]; congr 1
  simp [List.getLast_eq_getElem, List.getElem_drop,
    show l.length - cap + (l.length - (l.length - cap) - 1) = l.length - 1 by
      have := List.length_pos_iff.mpr hne; omega]

abbrev localS (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (ermWindow : ℕ) (w : World H R) (n : ℕ) : CodedState H R (Msg H R ℝ) :=
  (unifiedSolution dep lookahead c u adaptTime ermWindow).states w lookahead n

abbrev localSt (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (ermWindow : ℕ) (w : World H R) (n : ℕ) : UnifiedState H R ℝ :=
  unifiedHostStateAt dep lookahead c u adaptTime ermWindow w lookahead dep.sender n

/-- Host-clock cross-checked capture device timestamp stored in `capRing`. -/
def localCapSafeRep (dep : Deployment H R) (w : World H R) (b : ℕ) : ℝ :=
  let Dc := (dep.devBlockSize none : ℝ) / dep.rate
  devSafeReport (devBiasTol Dc (-Dc)) (-Dc)
    ((w.clock dep.sender).read (w.source.handed b)) (w.source.reported b)

/-- Host-clock cross-checked speaker device timestamp stored in `outRing r`. -/
def localOutSafeRep (dep : Deployment H R) (w : World H R) (r : Fin R) (b : ℕ) : ℝ :=
  let Ds := (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
  devSafeReport (devBiasTol Ds (dep.speakerLead r)) (dep.speakerLead r)
    ((w.clock dep.sender).read ((w.speaker r).asked b)) ((w.speaker r).reported b)

/-- Full local-deployment state invariant along `unifiedSolution` on `UnifiedWorld`. -/
structure LocalRunInv (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) (w : World H R) (n : ℕ) : Prop where
  hinFlight : (localS dep lookahead c u adaptTime ermWindow w n).inFlight = []
  hcapCount : (localSt dep lookahead c u adaptTime ermWindow w n).capCount
      = (localS dep lookahead c u adaptTime ermWindow w n).handedNext
  houtCount : ∀ r : Fin R, (localSt dep lookahead c u adaptTime ermWindow w n).outCount r
      = (localS dep lookahead c u adaptTime ermWindow w n).askedNext r
  hexcess : ∀ r : Fin R, 0 ≤ (localSt dep lookahead c u adaptTime ermWindow w n).excess r
      ∧ (localSt dep lookahead c u adaptTime ermWindow w n).excess r ≤ 10
  hcapRing : (localSt dep lookahead c u adaptTime ermWindow w n).capRing
      = if (localS dep lookahead c u adaptTime ermWindow w n).handedNext = 0 then []
        else deviceRing 262 (fun b => (w.clock dep.sender).read (w.source.handed b))
          (localCapSafeRep dep w)
          ((localS dep lookahead c u adaptTime ermWindow w n).handedNext - 1)
  houtRing : ∀ r : Fin R, (localSt dep lookahead c u adaptTime ermWindow w n).outRing r
      = if (localS dep lookahead c u adaptTime ermWindow w n).askedNext r = 0 then []
        else deviceRing 262 (fun b => (w.clock dep.sender).read ((w.speaker r).asked b))
          (localOutSafeRep dep w r)
          ((localS dep lookahead c u adaptTime ermWindow w n).askedNext r - 1)
  hheldSub : ∀ j, inRanges (localSt dep lookahead c u adaptTime ermWindow w n).held j →
      j ∈ (localS dep lookahead c u adaptTime ermWindow w n).held dep.sender
  hsorted : SortedHeld (localSt dep lookahead c u adaptTime ermWindow w n).held
      ((localS dep lookahead c u adaptTime ermWindow w n).handedNext * dep.devBlockSize none)
  hcontig : ∀ b_lo < (localS dep lookahead c u adaptTime ermWindow w n).handedNext,
      (∀ b', b_lo ≤ b' → b' < (localS dep lookahead c u adaptTime ermWindow w n).handedNext →
        w.source.kept b' = true) →
      ∃ lo ≤ b_lo * dep.devBlockSize none,
        (localSt dep lookahead c u adaptTime ermWindow w n).held.getLast?
          = some (lo, (localS dep lookahead c u adaptTime ermWindow w n).handedNext
              * dep.devBlockSize none - 1)
  hcapRef :
      ((localSt dep lookahead c u adaptTime ermWindow w n).capRef = none
        ∧ (localSt dep lookahead c u adaptTime ermWindow w n).held = [])
      ∨ ∃ b_ref < (localS dep lookahead c u adaptTime ermWindow w n).handedNext,
          w.source.kept b_ref = true
          ∧ (∀ j, b_ref < j → j < (localS dep lookahead c u adaptTime ermWindow w n).handedNext →
              w.source.kept j = false)
          ∧ SortedHeld (localSt dep lookahead c u adaptTime ermWindow w n).held
              ((b_ref + 1) * dep.devBlockSize none)
          ∧ ∃ capRead,
              (localSt dep lookahead c u adaptTime ermWindow w n).capRef
                = some (b_ref * dep.devBlockSize none, capRead,
                    w.target (b_ref * dep.devBlockSize none))
              ∧ (localSt dep lookahead c u adaptTime ermWindow w n).capRefRx
                  = (w.clock dep.sender).read (w.source.handed b_ref)
              ∧ capRead ≤ (localSt dep lookahead c u adaptTime ermWindow w n).capRefRx
              ∧ let Dc := (dep.devBlockSize none : ℝ) / dep.rate
                ∃ slow : List (ℕ × ℝ),
                ∀ e, (deviceFilterWithSlow 131
                    (paramsOfDeployment dep lookahead c u adaptTime ermWindow).capSlowStride
                    (gateTol physRateBound 131 Dc) Dc
                    (deviceRing 262 (fun b => (w.clock dep.sender).read (w.source.handed b))
                      (localCapSafeRep dep w) b_ref) slow).1 = some e →
                  capRead = max ((localSt dep lookahead c u adaptTime ermWindow w n).capRefRx
                      - 2 * (UnifiedConfig.ofDeployment dep).capBufDur)
                    (min (localSt dep lookahead c u adaptTime ermWindow w n).capRefRx
                      (e.readAt dep.rate Dc (b_ref * dep.devBlockSize none)))

private theorem pushBounded_deviceRing_step (tcb rep : ℕ → ℝ) (b : ℕ) :
    pushBounded 262 (b, tcb b, rep b) (if b = 0 then [] else deviceRing 262 tcb rep (b - 1))
      = deviceRing 262 tcb rep b := by
  cases b with
  | zero => exact pushBounded_deviceRing_zero (by decide) tcb rep
  | succ b' => simpa using pushBounded_deviceRing 262 tcb rep b'

private theorem local_handle_props {dep : Deployment H R} {lookahead : ℕ+} {c : Weights}
    {u adaptTime : ℝ} {ermWindow : ℕ} (hC : LocalPlayContract dep lookahead u)
    (w : World H R) (st : CodedState H R (Msg H R ℝ)) (t : Time)
    (obs : Observation H R (Msg H R ℝ × CodedSend)) (hinf : st.inFlight = [])
    (hnoRx : ∀ o m br s, obs ≠ .received o m br s) :
    let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
    (st.handle σ w lookahead dep.sender t obs).inFlight = []
      ∧ (st.handle σ w lookahead dep.sender t obs).held dep.sender
          = st.held dep.sender ∪ obs.frames := by
  intro σ
  have hrem := local_cfg_remotes_nil hC; have hpeers := local_cfg_peers_nil hC dep.sender
  have hsends : (σ dep.sender (st.views dep.sender ++ [⟨(w.clock dep.sender).read t, obs⟩])).sends
      = [] := by
    change ((runUnifiedHostStep Nat.floor Int.floor (UnifiedConfig.ofDeployment dep)
      (paramsOfDeployment dep lookahead c u adaptTime ermWindow) dep.sender
      ((st.views dep.sender ++
        [({ reading := (w.clock dep.sender).read t,
            observation := obs } : Event H R (Msg H R ℝ × CodedSend))]).map
        toHostEvent)).2.sends.map _) = []
    rw [List.map_append, List.map_singleton, congrArg Prod.snd (runUnifiedHostStep_concat ..)]
    have h0 : ∀ st0, (unifiedStepHost Nat.floor Int.floor (UnifiedConfig.ofDeployment dep)
        (paramsOfDeployment dep lookahead c u adaptTime ermWindow) dep.sender st0
        (⟨(w.clock dep.sender).read t, toObs obs⟩ : HostEvent H R ℝ)).2.sends = [] := by
      intro st0; unfold unifiedStepHost; dsimp only
      cases obs with
      | handed _ _ =>
          dsimp only [toObs, unifiedStepHanded]
          simp only [hrem, List.flatMap_nil, List.map_nil, List.append_nil,
            gateSends, List.foldl_nil, ite_self]
      | asked _ _ _ =>
          dsimp only [toObs, unifiedStepAsked]
          simp only [List.map_nil, List.append_nil, gateSends, List.foldl_nil, ite_self]
      | timer =>
          dsimp only [toObs]; unfold unifiedStepTimer; rw [hpeers, hrem]
          simp only [UnifiedConfig.ofDeployment, ↓reduceIte, List.filterMap_nil,
            List.map_nil, List.append_nil, gateSends, List.foldl_nil]
      | received _ _ _ _ => exact absurd rfl (hnoRx _ _ _ _)
    dsimp only [toHostEvent]; rw [h0]; rfl
  simp only [CodedState.handle, hsends, CodedState.sendAll, CodedState.observe, List.foldl_nil,
    Function.update_self]
  exact ⟨hinf, trivial⟩

private theorem localRunInv_handed {dep : Deployment H R} {lookahead : ℕ+} {c : Weights}
    {u adaptTime : ℝ} {ermWindow : ℕ} (hC : LocalPlayContract dep lookahead u)
    (p : UnifiedSpace H R) {n : ℕ}
    (ih : LocalRunInv dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n)
    (hev : earliest
      ((localS dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).toState.key
        (unifiedWorld dep p))
      ((localS dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).toState.due)
      = some (.handed
        (localS dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).handedNext)) :
    LocalRunInv dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) (n + 1) := by
  set w := unifiedWorld dep p; set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  set cfg := UnifiedConfig.ofDeployment dep
  set up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
  set s := localS dep lookahead c u adaptTime ermWindow w n
  set st := localSt dep lookahead c u adaptTime ermWindow w n
  set st1 := localSt dep lookahead c u adaptTime ermWindow w (n + 1)
  set b := s.handedNext; set t := w.source.handed b
  set obs : Observation H R (Msg H R ℝ × CodedSend) :=
    .handed ((w.source.brings b).map fun k => (k, w.target k)) (w.source.reported b)
  have hdevW := unifiedBase_devWin_eq dep lookahead c u adaptTime ermWindow
  have hcapPos := unifiedBase_cacheCap_pos dep lookahead c u adaptTime ermWindow
  have hBcap : cfg.capBlock = dep.devBlockSize none := Nat.max_eq_right (dep.devBlockSize_pos none)
  have hDc : cfg.blockDur = (dep.devBlockSize none : ℝ) / dep.rate := by
    unfold UnifiedConfig.blockDur; rw [hBcap]; rfl
  have hcapBuf_nn : 0 ≤ cfg.capBufDur := by
    unfold UnifiedConfig.capBufDur; rw [hDc]; have := dep.rate_pos; positivity
  have hmaxLat0 : (0 : ℝ) ≤ up.base.maxLat := by
    unfold up paramsOfDeployment deriveUnifiedParams; norm_num
  have hs1 : localS dep lookahead c u adaptTime ermWindow w (n + 1)
      = { s.handle σ w lookahead dep.sender t obs with handedNext := b + 1 } := by
    change s.step σ w lookahead = _; unfold CodedState.step; rw [hev]; rfl
  have hst1 : st1 = (unifiedStepHost Nat.floor Int.floor cfg up dep.sender st
      (⟨(w.clock dep.sender).read t, toObs obs⟩ : HostEvent H R ℝ)).1 := by
    change (runUnifiedHostStep Nat.floor Int.floor cfg up dep.sender
      (((localS dep lookahead c u adaptTime ermWindow w (n + 1)).views dep.sender).map
        toHostEvent)).1 = _
    rw [hs1, handle_views_eq, Function.update_self, List.map_append, List.map_singleton,
      congrArg Prod.fst (runUnifiedHostStep_concat ..)]; rfl
  obtain ⟨hinf1, hsh1⟩ := local_handle_props hC w s t obs ih.hinFlight (fun _ _ _ _ => nofun)
  have hhn1 : (localS dep lookahead c u adaptTime ermWindow w (n + 1)).handedNext = b + 1 := by
    rw [hs1]
  have han1 : ∀ r', (localS dep lookahead c u adaptTime ermWindow w (n + 1)).askedNext r'
      = s.askedNext r' := fun r' => by
    rw [hs1]; exact congrFun (handle_counts σ w lookahead s dep.sender t obs).2.1 r'
  have hbr : w.source.brings b = if w.source.kept b then
      List.range' (b * dep.devBlockSize none) (dep.devBlockSize none) else [] := by
    unfold CaptureDevice.brings CaptureDevice.block
    show (if w.source.kept b then List.range' (b * dep.devBlockSize none)
      ((b + 1) * dep.devBlockSize none - b * dep.devBlockSize none) else []) = _
    simp [Nat.succ_mul]
  have hfst : (((w.source.brings b).map fun k => (k, w.target k)).head?.map Prod.fst).getD
      (b * cfg.capBlock) = b * dep.devBlockSize none := by
    rw [hbr, hBcap]; cases w.source.kept b
    · simp
    · obtain ⟨k, hk'⟩ : ∃ k, dep.devBlockSize none = k + 1 :=
        ⟨dep.devBlockSize none - 1, by have := dep.devBlockSize_pos none; omega⟩
      simp [hk', List.range'_succ]
  set ring1 := pushBounded 262 (b, (w.clock dep.sender).read t, localCapSafeRep dep w b) st.capRing
  have hst1_e :
    st1.capCount = b + 1 ∧ (∀ r', st1.outCount r' = st.outCount r')
      ∧ (∀ r', st1.outRing r' = st.outRing r') ∧ st1.capRing = ring1
      ∧ st1.held = addHeld up.base.cacheCap st.held (w.source.brings b)
      ∧ (w.source.kept b = false → st1.capRef = st.capRef ∧ st1.capRefRx = st.capRefRx)
      ∧ (w.source.kept b = true →
          let capEst? := (deviceFilterWithSlow 131 up.capSlowStride
            (gateTol physRateBound 131 cfg.blockDur) cfg.blockDur ring1 st.capSlowRing).1
          let raw := match capEst?.or st.lastCapEst with
            | some e => e.readAt cfg.rate cfg.blockDur (b * dep.devBlockSize none)
            | none => ((b * dep.devBlockSize none : ℕ) : ℝ) / cfg.rate
          let now := (w.clock dep.sender).read t
          st1.capRef = some (b * dep.devBlockSize none,
              max (now - 2 * cfg.capBufDur) (min now raw), w.target (b * dep.devBlockSize none))
            ∧ st1.capRefRx = now) := by
    rw [hst1]; unfold unifiedStepHost; dsimp only [obs, toObs, unifiedStepHanded]
    have hst0 : let st0 := if st.ticking then st
          else { st with epochStart := (w.clock dep.sender).read t }
      st0.capCount = b ∧ st0.capRing = st.capRing ∧ st0.outCount = st.outCount
        ∧ st0.outRing = st.outRing ∧ st0.held = st.held ∧ st0.lastCapEst = st.lastCapEst
        ∧ st0.capRef = st.capRef ∧ st0.capRefRx = st.capRefRx
        ∧ st0.capSlowRing = st.capSlowRing := by
      dsimp only; split_ifs <;> exact ⟨ih.hcapCount, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨hcc, hcr, hoc, hor, hhld, hlce, hcref, hcrx, hcsr⟩ := hst0
    have hmf : (((w.source.brings b).map fun k => (k, w.target k)).map Prod.fst)
        = w.source.brings b := by simp [List.map_map, Function.comp_def]
    have hsub0 : (((b * dep.devBlockSize none : ℕ) : ℝ) - ((b * cfg.capBlock : ℕ) : ℝ))
        / cfg.rate = 0 := by rw [hBcap, sub_self, zero_div]
    have hr_eq : pushBounded (2 * up.base.devWin) (b, (w.clock dep.sender).read t,
        devSafeReport (devBiasTol cfg.blockDur (-cfg.blockDur)) (-cfg.blockDur)
          ((w.clock dep.sender).read t) (w.source.reported b)
        - (((((w.source.brings b).map fun k =>
          (k, w.target k)).head?.map Prod.fst).getD (b * cfg.capBlock) : ℝ)
          - ((b * cfg.capBlock : ℕ) : ℝ)) / cfg.rate) st.capRing = ring1 := by
      dsimp only [ring1]; rw [hdevW, hfst, hsub0, sub_zero, hDc]; rfl
    refine ⟨by rw [hcc], fun r' => by rw [hoc], fun r' => by rw [hor],
      by rw [hcc, hcr]; exact hr_eq, by rw [hhld, hmf], fun hkf => ?_, fun hk => ?_⟩
    · have hem : ((w.source.brings b).map fun k => (k, w.target k)).isEmpty = true := by
        rw [hbr, hkf]; rfl
      simp only [hem, ↓reduceIte, hcref, hcrx, and_self]
    · obtain ⟨k, hk'⟩ : ∃ k, dep.devBlockSize none = k + 1 :=
        ⟨dep.devBlockSize none - 1, by have := dep.devBlockSize_pos none; omega⟩
      have hne_br : ((w.source.brings b).map fun k => (k, w.target k)).isEmpty = false := by
        rw [hbr, hk, hk']; simp [List.range'_succ]
      have htgt : (((w.source.brings b).map fun k => (k, w.target k)).head?.map Prod.snd).getD
          (if st.ticking then st
            else { st with epochStart := (w.clock dep.sender).read t }).lastTarget
          = w.target (b * dep.devBlockSize none) := by
        rw [hbr, hk, hk']; simp [List.range'_succ]
      rw [hcc, hcr, hlce, hcsr, hr_eq, hdevW, hfst, htgt, hne_br]
      simp only [Bool.false_eq_true, ↓reduceIte]
      generalize (deviceFilterWithSlow 131 up.capSlowStride
        (gateTol physRateBound 131 cfg.blockDur) cfg.blockDur ring1 st.capSlowRing).1 = ce
      exact ⟨by congr 3; cases ce <;> cases st.lastCapEst <;> simp [Option.or], trivial⟩
  have hcapR1 : st1.capRing = deviceRing 262
        (fun j => (w.clock dep.sender).read (w.source.handed j))
        (localCapSafeRep dep w) b := by
    rw [hst1_e.2.2.2.1]; dsimp only [ring1, t]; rw [ih.hcapRing]
    exact pushBounded_deviceRing_step _ _ b
  have hheld_step : SortedHeld st1.held ((b + 1) * dep.devBlockSize none)
      ∧ (∀ j, inRanges st1.held j → inRanges st.held j ∨ j ∈ w.source.brings b)
      ∧ (∀ b_lo < b + 1, (∀ b', b_lo ≤ b' → b' < b + 1 → w.source.kept b' = true) →
          ∃ lo ≤ b_lo * dep.devBlockSize none,
            st1.held.getLast? = some (lo, (b + 1) * dep.devBlockSize none - 1)) := by
    rw [hst1_e.2.2.2.2.1, hbr]; cases hk : w.source.kept b
    · simp only [Bool.false_eq_true, ↓reduceIte, addHeld, List.foldl_nil]
      refine ⟨⟨fun iv hiv => ⟨(ih.hsorted.1 iv (List.mem_of_mem_drop hiv)).1,
        lt_of_lt_of_le (ih.hsorted.1 iv (List.mem_of_mem_drop hiv)).2
          (Nat.mul_le_mul_right _ (Nat.le_succ b))⟩, List.Pairwise.drop ih.hsorted.2⟩,
        fun j ⟨iv, hiv, h1, h2⟩ => Or.inl ⟨iv, List.mem_of_mem_drop hiv, h1, h2⟩,
        fun b_lo hlt hall => by have := hall b (by omega) (Nat.lt_succ_self b); simp [hk] at this⟩
    · simp only [↓reduceIte]
      obtain ⟨hsM, hlastM, hmemM⟩ := foldl_insertHeld_range'_high (dep.devBlockSize none)
        (b * dep.devBlockSize none) st.held (dep.devBlockSize_pos none) ih.hsorted
      rw [show b * dep.devBlockSize none + dep.devBlockSize none
        = (b + 1) * dep.devBlockSize none by ring] at hsM hlastM
      have hneM : ((List.range' (b * dep.devBlockSize none) (dep.devBlockSize none)).foldl
          insertHeld st.held) ≠ [] := by
        intro h; rw [h] at hlastM; cases hgl : st.held.getLast? <;> simp [hgl] at hlastM
      have hgl_drop := drop_getLast?_eq hcapPos hneM
      refine ⟨⟨fun iv hiv => hsM.1 iv (List.mem_of_mem_drop hiv),
        List.Pairwise.drop hsM.2⟩,
        fun j ⟨iv, hiv, h1, h2⟩ => hmemM j ⟨iv, List.mem_of_mem_drop hiv, h1, h2⟩,
        fun b_lo hlt hall => ?_⟩
      by_cases hbe : b_lo = b
      · subst hbe; cases hgl : st.held.getLast? with
        | none =>
            rw [hgl] at hlastM; exact ⟨b * dep.devBlockSize none, le_rfl, hgl_drop.trans hlastM⟩
        | some q =>
            rcases q with ⟨lo, hi⟩; rw [hgl] at hlastM; dsimp only at hlastM
            split_ifs at hlastM with heq
            · have := (ih.hsorted.1 (lo, hi) (List.mem_of_getLast? hgl)).1
              exact ⟨lo, by omega, hgl_drop.trans hlastM⟩
            · exact ⟨b * dep.devBlockSize none, le_rfl, hgl_drop.trans hlastM⟩
      · obtain ⟨lo, hlo, hgl⟩ := ih.hcontig b_lo (by change b_lo < b; omega)
          (fun b' h1 h2 => hall b' h1 (Nat.lt_succ_of_lt h2))
        have hposB := Nat.mul_pos (show 0 < b by omega) (dep.devBlockSize_pos none)
        rw [hgl] at hlastM; dsimp only at hlastM
        rw [ite_eq_left (show (s.handedNext * dep.devBlockSize none - 1) + 1
          = b * dep.devBlockSize none by change (b * _ - 1) + 1 = _; omega)] at hlastM
        exact ⟨lo, hlo, hgl_drop.trans hlastM⟩
  refine ⟨by rw [hs1]; exact hinf1, by rw [hhn1]; exact hst1_e.1,
    fun r' => by rw [han1]; exact (hst1_e.2.1 r').trans (ih.houtCount r'),
    (by change ∀ r', 0 ≤ st1.excess r' ∧ st1.excess r' ≤ 10
        rw [hst1]; exact unifiedStepHost_excess_bounds cfg up hmaxLat0 dep.sender st _
          ih.hexcess (fun _ _ _ _ h => by simp [obs, toObs] at h)),
    (by change st1.capRing = if (localS dep lookahead c u adaptTime ermWindow w (n + 1)).handedNext
          = 0 then [] else deviceRing 262 (fun j => (w.clock dep.sender).read (w.source.handed j))
            (localCapSafeRep dep w)
            ((localS dep lookahead c u adaptTime ermWindow w (n + 1)).handedNext - 1)
        rw [hhn1]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; exact hcapR1),
    fun r' => by rw [han1, hst1_e.2.2.1 r']; exact ih.houtRing r',
    (fun j hj => by
      rw [hs1]; dsimp only; rw [hsh1]
      rcases hheld_step.2.1 j hj with h0 | h1
      · exact Finset.mem_union_left _ (ih.hheldSub j h0)
      · refine Finset.mem_union_right _ ?_
        simp only [obs, Observation.frames, List.toFinset_map, Finset.mem_image, List.mem_toFinset]
        exact ⟨(j, w.target j), ⟨j, h1, rfl⟩, rfl⟩),
    by rw [hhn1]; exact hheld_step.1, by rw [hhn1]; exact hheld_step.2.2, ?_⟩
  cases hkb : w.source.kept b
  · obtain ⟨hcr_eq, hcrx_eq⟩ := hst1_e.2.2.2.2.2.1 hkb
    have hheld_eq : st1.held = st.held.drop (st.held.length - up.base.cacheCap) := by
      rw [hst1_e.2.2.2.2.1, hbr, hkb]; simp [addHeld]
    rcases ih.hcapRef with ⟨hnone, hnil⟩ |
        ⟨b_ref, hblt, hkref, hnone_gt, hsr, capR, hcr, hcrx, hle, hflt⟩
    · exact Or.inl ⟨hcr_eq.trans hnone, by rw [hheld_eq, hnil]; simp⟩
    · obtain ⟨slow0, hflt0⟩ := hflt
      refine Or.inr ⟨b_ref, by rw [hhn1]; exact Nat.lt_succ_of_lt hblt, hkref, ?_,
        ⟨fun iv hiv => hsr.1 iv (by rw [hheld_eq] at hiv; exact List.mem_of_mem_drop hiv),
          by rw [hheld_eq]; exact List.Pairwise.drop hsr.2⟩,
        capR, hcr_eq.trans hcr, hcrx_eq.trans hcrx, by rw [hcrx_eq]; exact hle,
        slow0, fun e he => by rw [hcrx_eq]; exact hflt0 e he⟩
      intro j h1 h2; rw [hhn1] at h2
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h2) with hlt | rfl
      · exact hnone_gt j h1 hlt
      · exact hkb
  · obtain ⟨hcr, hcrx⟩ := hst1_e.2.2.2.2.2.2 hkb
    refine Or.inr ⟨b, by rw [hhn1]; exact Nat.lt_succ_self b, hkb,
      fun j h1 h2 => by rw [hhn1] at h2; omega, hheld_step.1, _, hcr, hcrx,
      by rw [hcrx]; exact max_le (sub_le_self _ (by linarith only [hcapBuf_nn])) (min_le_left _ _),
      st.capSlowRing, fun e he => ?_⟩
    have he' : (deviceFilterWithSlow 131 up.capSlowStride
        (gateTol physRateBound 131 cfg.blockDur) cfg.blockDur ring1 st.capSlowRing).1
        = some e := by rw [hDc, ← hst1_e.2.2.2.1, hcapR1]; exact he
    rw [hcrx, he']; dsimp only [Option.or]; rw [hDc]; rfl

private theorem localRunInv_asked {dep : Deployment H R} {lookahead : ℕ+} {c : Weights}
    {u adaptTime : ℝ} {ermWindow : ℕ} (hC : LocalPlayContract dep lookahead u)
    (p : UnifiedSpace H R) {n : ℕ} {r : Fin R}
    (ih : LocalRunInv dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n)
    (hev : earliest
      ((localS dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).toState.key
        (unifiedWorld dep p))
      ((localS dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).toState.due)
      = some (.asked r
        ((localS dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).askedNext r))) :
    LocalRunInv dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) (n + 1) := by
  set w := unifiedWorld dep p; set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  set cfg := UnifiedConfig.ofDeployment dep
  set up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
  set s := localS dep lookahead c u adaptTime ermWindow w n
  set st := localSt dep lookahead c u adaptTime ermWindow w n
  set st1 := localSt dep lookahead c u adaptTime ermWindow w (n + 1)
  set b := s.askedNext r; set t := (w.speaker r).asked b
  set obs : Observation H R (Msg H R ℝ × CodedSend) :=
    .asked r ((w.speaker r).block b) ((w.speaker r).reported b)
  have hdevW := unifiedBase_devWin_eq dep lookahead c u adaptTime ermWindow
  have hBout : cfg.outBlock r = dep.devBlockSize (some (dep.device r)) :=
    Nat.max_eq_right (dep.devBlockSize_pos (some (dep.device r)))
  have hDout : cfg.outBlockDur r = (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate := by
    unfold UnifiedConfig.outBlockDur; rw [hBout]; rfl
  have hmaxLat0 : (0 : ℝ) ≤ up.base.maxLat := by
    unfold up paramsOfDeployment deriveUnifiedParams; norm_num
  have hwHost : w.host r = dep.sender := local_host_eq_sender hC (w.host r)
  have hs1 : localS dep lookahead c u adaptTime ermWindow w (n + 1)
      = { s.handle σ w lookahead dep.sender t obs with
          askedNext := Function.update s.askedNext r (b + 1) } := by
    change s.step σ w lookahead = _; unfold CodedState.step; rw [hev]; dsimp only; rw [hwHost]
  have hst1 : st1 = (unifiedStepHost Nat.floor Int.floor cfg up dep.sender st
      (⟨(w.clock dep.sender).read t, toObs obs⟩ : HostEvent H R ℝ)).1 := by
    change (runUnifiedHostStep Nat.floor Int.floor cfg up dep.sender
      (((localS dep lookahead c u adaptTime ermWindow w (n + 1)).views dep.sender).map
        toHostEvent)).1 = _
    rw [hs1, handle_views_eq, Function.update_self, List.map_append, List.map_singleton,
      congrArg Prod.fst (runUnifiedHostStep_concat ..)]; rfl
  obtain ⟨hinf1, hsh1⟩ := local_handle_props hC w s t obs ih.hinFlight (fun _ _ _ _ => nofun)
  have hhn1 : (localS dep lookahead c u adaptTime ermWindow w (n + 1)).handedNext
      = s.handedNext := by
    rw [hs1]; exact (handle_counts σ w lookahead s dep.sender t obs).1
  have han1 : ∀ r', (localS dep lookahead c u adaptTime ermWindow w (n + 1)).askedNext r'
      = Function.update s.askedNext r (b + 1) r' := fun _ => by rw [hs1]
  have hfst : ((w.speaker r).block b).head?.getD 0
      = b * dep.devBlockSize (some (dep.device r)) := by
    unfold PlaybackDevice.block
    obtain ⟨k, hk'⟩ : ∃ k, dep.devBlockSize (some (dep.device r)) = k + 1 :=
      ⟨dep.devBlockSize (some (dep.device r)) - 1,
        by have := dep.devBlockSize_pos (some (dep.device r)); omega⟩
    show (List.range' (b * dep.devBlockSize (some (dep.device r)))
      ((b + 1) * dep.devBlockSize (some (dep.device r))
        - b * dep.devBlockSize (some (dep.device r)))).head?.getD 0 = _
    simp [Nat.succ_mul, hk', List.range'_succ]
  have hst1_e :
    st1.capCount = st.capCount ∧ st1.capRing = st.capRing ∧ st1.held = st.held
      ∧ st1.capRef = st.capRef ∧ st1.capRefRx = st.capRefRx
      ∧ st1.outCount = Function.update st.outCount r (b + 1)
      ∧ st1.outRing = Function.update st.outRing r
          (pushBounded 262 (b, (w.clock dep.sender).read t, localOutSafeRep dep w r b)
            (st.outRing r)) := by
    rw [hst1]; unfold unifiedStepHost; dsimp only [obs, toObs, unifiedStepAsked]
    have hsub0 : (((b * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ)
        - ((b * cfg.outBlock r : ℕ) : ℝ)) / cfg.rate = 0 := by rw [hBout, sub_self, zero_div]
    split_ifs <;> refine ⟨rfl, rfl, rfl, rfl, rfl, by rw [ih.houtCount r], ?_⟩ <;>
      (rw [ih.houtCount r, hdevW, hfst, hsub0, sub_zero, hDout]; rfl)
  refine ⟨by rw [hs1]; exact hinf1, by rw [hhn1]; exact hst1_e.1.trans ih.hcapCount, fun r' => ?_,
    (by change ∀ r', 0 ≤ st1.excess r' ∧ st1.excess r' ≤ 10
        rw [hst1]; exact unifiedStepHost_excess_bounds cfg up hmaxLat0 dep.sender st _
          ih.hexcess (fun _ _ _ _ h => by simp [obs, toObs] at h)),
    by rw [hhn1, hst1_e.2.1]; exact ih.hcapRing, fun r' => ?_,
    (fun j hj => by
      rw [hst1_e.2.2.1] at hj; rw [hs1]; dsimp only; rw [hsh1]
      simp only [obs, Observation.frames, Finset.union_empty]; exact ih.hheldSub j hj),
    by rw [hhn1, hst1_e.2.2.1]; exact ih.hsorted,
    by rw [hhn1, hst1_e.2.2.1]; exact ih.hcontig,
    by rw [hhn1, hst1_e.2.2.1, hst1_e.2.2.2.1, hst1_e.2.2.2.2.1]; exact ih.hcapRef⟩
  · rw [han1, hst1_e.2.2.2.2.2.1]
    by_cases hrr : r' = r
    · subst hrr; simp
    · simp [Function.update_of_ne hrr]; exact ih.houtCount r'
  · rw [han1, hst1_e.2.2.2.2.2.2]
    by_cases hrr : r' = r
    · subst hrr
      simp only [Function.update_self, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      dsimp only [t]; rw [ih.houtRing r']; exact pushBounded_deviceRing_step _ _ b
    · simp only [Function.update_of_ne hrr]; exact ih.houtRing r'

private theorem localRunInv_timer {dep : Deployment H R} {lookahead : ℕ+} {c : Weights}
    {u adaptTime : ℝ} {ermWindow : ℕ} (hC : LocalPlayContract dep lookahead u)
    (p : UnifiedSpace H R) {n q : ℕ}
    (ih : LocalRunInv dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n)
    (hq : q < (localS dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).timers.length)
    (hev : earliest
      ((localS dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).toState.key
        (unifiedWorld dep p))
      ((localS dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).toState.due)
      = some (.timer q)) :
    LocalRunInv dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) (n + 1) := by
  set w := unifiedWorld dep p; set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  set cfg := UnifiedConfig.ofDeployment dep
  set up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
  set s := localS dep lookahead c u adaptTime ermWindow w n
  set st := localSt dep lookahead c u adaptTime ermWindow w n
  set st1 := localSt dep lookahead c u adaptTime ermWindow w (n + 1)
  set uT := s.timers[q]; have huH := local_host_eq_sender hC uT.host
  have hmaxLat0 : (0 : ℝ) ≤ up.base.maxLat := by
    unfold up paramsOfDeployment deriveUnifiedParams; norm_num
  have hs1 : localS dep lookahead c u adaptTime ermWindow w (n + 1)
      = ({ s with timers := s.timers.eraseIdx q }).handle σ w lookahead dep.sender
          uT.time .timer := by
    change s.step σ w lookahead = _; unfold CodedState.step; rw [hev]
    simp [List.getElem?_eq_getElem hq, uT, huH]
  have hst1 : st1 = (unifiedStepHost Nat.floor Int.floor cfg up dep.sender st
      (⟨(w.clock dep.sender).read uT.time, .timer⟩ : HostEvent H R ℝ)).1 := by
    change (runUnifiedHostStep Nat.floor Int.floor cfg up dep.sender
      (((localS dep lookahead c u adaptTime ermWindow w (n + 1)).views dep.sender).map
        toHostEvent)).1 = _
    rw [hs1, handle_views_eq, Function.update_self, List.map_append, List.map_singleton,
      congrArg Prod.fst (runUnifiedHostStep_concat ..)]; rfl
  obtain ⟨hinf1, hsh1⟩ := local_handle_props hC w { s with timers := s.timers.eraseIdx q }
    uT.time .timer ih.hinFlight (fun _ _ _ _ => nofun)
  have hhn1 : (localS dep lookahead c u adaptTime ermWindow w (n + 1)).handedNext
      = s.handedNext := by
    rw [hs1]; exact (handle_counts σ w lookahead _ dep.sender uT.time .timer).1
  have han1 : ∀ r', (localS dep lookahead c u adaptTime ermWindow w (n + 1)).askedNext r'
      = s.askedNext r' := fun r' => by
    rw [hs1]; exact congrFun (handle_counts σ w lookahead _ dep.sender uT.time .timer).2.1 r'
  have hk : st1.capCount = st.capCount ∧ st1.outCount = st.outCount ∧ st1.capRing = st.capRing
      ∧ st1.outRing = st.outRing ∧ st1.held = st.held ∧ st1.capRef = st.capRef
      ∧ st1.capRefRx = st.capRefRx := by
    rw [hst1]; unfold unifiedStepHost unifiedStepTimer; dsimp only
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨by rw [hs1]; exact hinf1, by rw [hhn1]; exact hk.1.trans ih.hcapCount,
    fun r' => by rw [han1, hk.2.1]; exact ih.houtCount r',
    (by change ∀ r', 0 ≤ st1.excess r' ∧ st1.excess r' ≤ 10
        rw [hst1]; exact unifiedStepHost_excess_bounds cfg up hmaxLat0 dep.sender st _
          ih.hexcess (fun _ _ _ _ h => by simp at h)),
    by rw [hhn1, hk.2.2.1]; exact ih.hcapRing,
    fun r' => by rw [han1, hk.2.2.2.1]; exact ih.houtRing r',
    (fun j hj => by
      rw [hk.2.2.2.2.1] at hj; rw [hs1, hsh1]
      simp only [Observation.frames, Finset.union_empty]; exact ih.hheldSub j hj),
    by rw [hhn1, hk.2.2.2.2.1]; exact ih.hsorted,
    by rw [hhn1, hk.2.2.2.2.1]; exact ih.hcontig,
    by rw [hhn1, hk.2.2.2.2.1, hk.2.2.2.2.2.1, hk.2.2.2.2.2.2]; exact ih.hcapRef⟩

private theorem localRunInv_all {dep : Deployment H R} {lookahead : ℕ+} {c : Weights}
    {u adaptTime : ℝ} {ermWindow : ℕ} (hC : LocalPlayContract dep lookahead u)
    (p : UnifiedSpace H R) :
    ∀ n, LocalRunInv dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n := by
  set w := unifiedWorld dep p
  intro n; induction n with
  | zero =>
      have hst0 : localSt dep lookahead c u adaptTime ermWindow w 0 = UnifiedState.init := by
        unfold localSt unifiedHostStateAt
        simp [CodedSolution.states, CodedState.start, State.start, runUnifiedHostStep]
      refine ⟨rfl, by rw [hst0]; rfl, fun _ => by rw [hst0]; rfl,
        (fun _ => by rw [hst0]; exact ⟨le_rfl, by norm_num [UnifiedState.init]⟩),
        by rw [hst0]; rfl, fun _ => by rw [hst0]; rfl,
        (fun _ hj => by rw [hst0] at hj; obtain ⟨_, h, _⟩ := hj; cases h),
        (by rw [hst0]; exact ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩),
        fun _ h => absurd h (Nat.not_lt_zero _), Or.inl ⟨by rw [hst0]; rfl, by rw [hst0]; rfl⟩⟩
  | succ n ih =>
      obtain ⟨ev, hev⟩ := earliest_exists
        ((localS dep lookahead c u adaptTime ermWindow w n).toState.key w)
        (localS dep lookahead c u adaptTime ermWindow w n).toState.due_ne_nil
      rcases (localS dep lookahead c u adaptTime ermWindow w n).toState.mem_due
          (earliest_spec _ _ _ hev).1 with rfl | ⟨r, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · exact localRunInv_handed hC p ih hev
      · exact localRunInv_asked hC p ih hev
      · rw [ih.hinFlight] at hq; simp at hq
      · exact localRunInv_timer hC p ih hq hev

end LocalHostInvariants

/-! ### Clock-rate difference, `pauseGateAccepts`, and asymmetric `deviceFilter` accuracy -/

section DeviceFilterBounds

private theorem exp_kappa_and_330_le :
    Real.exp maxClockLogRate ≤ zToR 100050039 ∧ Real.exp (330 / 1000000 : ℝ) ≤ zToR 100033025 := by
  refine ⟨?_, ?_⟩
  · rw [show maxClockLogRate = zToR (zScale / 2000) by unfold maxClockLogRate zToR zScale; norm_num,
      ← certChecks.2.2.2.1]; exact zExpHi_ge (by unfold zScale; decide)
  · have h := zExpHi_ge (x := 330 * (zScale / 1000000)) (by unfold zScale; decide)
    rw [certChecks.2.2.2.2.1] at h
    rwa [show zToR (330 * (zScale / 1000000)) = 330 / 1000000 by
      unfold zToR zScale; norm_num] at h

private theorem filter_length_le_of_mem {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = true → q x = true) : (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => exact le_rfl
  | cons a xs ih =>
      have hih := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      simp only [List.filter_cons]; cases hp : p a
      · cases q a <;> simp <;> omega
      · rw [h a List.mem_cons_self hp]; simp; omega

private theorem abs_hostReading_devTime_sub_le (θ : HyperPaths H R) (ω : DynPaths H R)
    (hreg : PathsRegular θ ω) (dep : Deployment H R) (x : Option (Fin R)) (tStart : Time)
    {κ₁ : ℝ} (hh : ∀ t, |PathSample.hostLogRateAt θ ω (PathSample.devHost dep x) t| ≤ κ₁)
    (hd : ∀ t, |PathSample.devLogRateAt θ ω dep x t| ≤ κ₁) (a₁ a₂ : ℝ) :
    let h := PathSample.devHost dep x
    |(PathSample.hostReading θ ω h (PathSample.devTimeOf θ ω dep x tStart a₂)
        - PathSample.hostReading θ ω h (PathSample.devTimeOf θ ω dep x tStart a₁)) - (a₂ - a₁)|
      ≤ (Real.exp (2 * κ₁) - 1) * |a₂ - a₁| := by
  intro h
  have hcd := PathSample.continuous_devLogRateAt θ ω hreg dep x
  have hch := PathSample.continuous_hostLogRateAt θ ω hreg h
  have hsurj : Function.Surjective (clockAdvance (PathSample.devLogRateAt θ ω dep x)) :=
    clockAdvance_surjective hcd
      (StreamingWorld.clockAdvance_tendsto_atTop_of_bdd hcd
        (PathSample.abs_devLogRateAt_le θ ω dep x))
      (StreamingWorld.clockAdvance_tendsto_atBot_of_bdd hcd
        (PathSample.abs_devLogRateAt_le θ ω dep x))
  have hone : ∀ u₁ u₂ : ℝ, u₁ ≤ u₂ →
      let s₁ := PathSample.devTimeOf θ ω dep x tStart u₁
      let s₂ := PathSample.devTimeOf θ ω dep x tStart u₂
      |(clockAdvance (PathSample.hostLogRateAt θ ω h) s₂
          - clockAdvance (PathSample.hostLogRateAt θ ω h) s₁) - (u₂ - u₁)|
        ≤ (Real.exp (2 * κ₁) - 1) * (u₂ - u₁) := by
    intro u₁ u₂ hu s₁ s₂
    have hsle : s₁ ≤ s₂ := by
      rcases eq_or_lt_of_le hu with rfl | hlt
      · exact le_rfl
      · exact (clockAdvanceTime_strictMono hcd hsurj (by linarith)).le
    have hdb := StreamingWorld.clockAdvance_sub_bounds hcd hd hsle
    have hhb := StreamingWorld.clockAdvance_sub_bounds hch hh hsle
    rw [show clockAdvance (PathSample.devLogRateAt θ ω dep x) s₂
      - clockAdvance (PathSample.devLogRateAt θ ω dep x) s₁ = u₂ - u₁ by
        dsimp only [s₁, s₂]; unfold PathSample.devTimeOf
        rw [clockAdvance_clockAdvanceTime hsurj, clockAdvance_clockAdvanceTime hsurj]; ring] at hdb
    have hdt_lo : Real.exp (-κ₁) * (u₂ - u₁) ≤ s₂ - s₁ := by
      have h1 := mul_le_mul_of_nonneg_left hdb.2 (Real.exp_pos (-κ₁)).le
      rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h1
    have hdt_hi : s₂ - s₁ ≤ Real.exp κ₁ * (u₂ - u₁) := by
      have h1 := mul_le_mul_of_nonneg_left hdb.1 (Real.exp_pos κ₁).le
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h1
    have hhi : clockAdvance (PathSample.hostLogRateAt θ ω h) s₂
        - clockAdvance (PathSample.hostLogRateAt θ ω h) s₁ ≤ Real.exp (2 * κ₁) * (u₂ - u₁) :=
      hhb.2.trans ((mul_le_mul_of_nonneg_left hdt_hi (Real.exp_pos _).le).trans_eq
        (by rw [← mul_assoc, ← Real.exp_add, two_mul]))
    have hlo : Real.exp (-(2 * κ₁)) * (u₂ - u₁)
        ≤ clockAdvance (PathSample.hostLogRateAt θ ω h) s₂
          - clockAdvance (PathSample.hostLogRateAt θ ω h) s₁ :=
      (le_of_eq (by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring)).trans
        ((mul_le_mul_of_nonneg_left hdt_lo (Real.exp_pos _).le).trans hhb.1)
    have hsym : 1 - Real.exp (-(2 * κ₁)) ≤ Real.exp (2 * κ₁) - 1 := by
      have h1 : 0 ≤ (Real.exp (2 * κ₁) - 1) ^ 2 * Real.exp (-(2 * κ₁)) := by positivity
      have h2 : Real.exp (2 * κ₁) * Real.exp (-(2 * κ₁)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith
    rw [abs_le]; constructor <;> nlinarith [sub_nonneg.mpr hu]
  have hhr : PathSample.hostReading θ ω h (PathSample.devTimeOf θ ω dep x tStart a₂)
      - PathSample.hostReading θ ω h (PathSample.devTimeOf θ ω dep x tStart a₁)
      = clockAdvance (PathSample.hostLogRateAt θ ω h) (PathSample.devTimeOf θ ω dep x tStart a₂)
        - clockAdvance (PathSample.hostLogRateAt θ ω h)
            (PathSample.devTimeOf θ ω dep x tStart a₁) := by unfold PathSample.hostReading; ring
  rw [hhr]; rcases le_total a₁ a₂ with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact hone a₁ a₂ hle
  · rw [abs_sub_comm a₂ a₁, abs_of_nonneg (sub_nonneg.mpr hle)]
    have hneg := hone a₂ a₁ hle; dsimp only at hneg
    have hsw : (clockAdvance (PathSample.hostLogRateAt θ ω h)
        (PathSample.devTimeOf θ ω dep x tStart a₁) - clockAdvance (PathSample.hostLogRateAt θ ω h)
        (PathSample.devTimeOf θ ω dep x tStart a₂)) - (a₁ - a₂)
        = -((clockAdvance (PathSample.hostLogRateAt θ ω h)
          (PathSample.devTimeOf θ ω dep x tStart a₂) - clockAdvance (PathSample.hostLogRateAt θ ω h)
          (PathSample.devTimeOf θ ω dep x tStart a₁)) - (a₂ - a₁)) := by ring
    rwa [hsw, abs_neg] at hneg

private theorem ringValue_deviceRing_eq {cap b j : ℕ} {tcb rep : ℕ → ℝ} (D : ℝ)
    (pick : ℝ × ℝ → ℝ) (hj : j ∈ lastBlocks cap b) :
    ringValue D pick (deviceRing cap tcb rep b) j = pick (tcb j, rep j) := by
  unfold ringValue deviceRing
  have hsome : ((lastBlocks cap b).find? fun i => decide (i = j)) = some j := by
    cases hf : (lastBlocks cap b).find? (fun i => decide (i = j)) with
    | none => exact absurd (List.find?_eq_none.mp hf j hj) (by simp)
    | some k =>
        have hkj : k = j := decide_eq_true_eq.mp (List.find?_some (p := fun i => decide (i = j)) hf)
        subst hkj; rfl
  rw [List.find?_map, show (fun e : ℕ × ℝ × ℝ => decide (e.1 = j))
    ∘ (fun i => (i, tcb i, rep i)) = fun i => decide (i = j) from rfl, hsome]; rfl

private theorem pauseGateAccepts_of_clean (θ : HyperPaths H R) (ω : DynPaths H R)
    (hreg : PathsRegular θ ω) (dep : Deployment H R) (x : Option (Fin R)) (tStart shift : Time)
    {b j : ℕ} {D : ℝ} (hDlo : 33 / 10000 ≤ D) (hb261 : 261 ≤ b) (hj : b - 130 ≤ j ∧ j ≤ b)
    (hclk_h : ∀ t, |PathSample.hostLogRateAt θ ω (PathSample.devHost dep x) t| ≤ 165 / 1000000)
    (hclk_d : ∀ t, |PathSample.devLogRateAt θ ω dep x t| ≤ 165 / 1000000)
    (fifo bl : ℕ → ℝ) (hfifo0 : ∀ i, 0 ≤ fifo i) (hbl0 : ∀ i, 0 ≤ bl i)
    (hfifo_j : fifo j ≤ zToR d1Z) (hbl_j : bl j = 0) (rep : ℕ → ℝ) :
    let h := PathSample.devHost dep x
    let tcb : ℕ → ℝ := fun i => PathSample.hostReading θ ω h
      (PathSample.devTimeOf θ ω dep x tStart ((i : ℝ) * D + shift) + fifo i + bl i)
    pauseGateAccepts 131 (gateTol physRateBound 131 D) D
      (ringValue D Prod.fst (deviceRing 262 tcb rep b)) j = true := by
  intro h tcb; set ring := deviceRing 262 tcb rep b
  unfold pauseGateAccepts; rw [decide_eq_true_eq, sub_le_iff_le_add]
  rw [ringValue_deviceRing_eq D Prod.fst (mem_lastBlocks.mpr ⟨by omega, hj.2⟩)]; dsimp only
  have hinf : ∀ i ∈ Finset.Icc (j - 131) j,
      tcb j - (j : ℝ) * D ≤ gateTol physRateBound 131 D
        + (ringValue D Prod.fst ring i - (i : ℝ) * D) := by
    intro i hi; rw [Finset.mem_Icc] at hi
    rw [ringValue_deviceRing_eq D Prod.fst (mem_lastBlocks.mpr ⟨by omega, by omega⟩)]; dsimp only
    set ri := PathSample.devTimeOf θ ω dep x tStart ((i : ℝ) * D + shift)
    set rj := PathSample.devTimeOf θ ω dep x tStart ((j : ℝ) * D + shift)
    have hch := PathSample.continuous_hostLogRateAt θ ω hreg h
    have hbh := PathSample.abs_hostLogRateAt_le θ ω h
    have htcb_i : PathSample.hostReading θ ω h ri ≤ tcb i := by
      have h1 := (StreamingWorld.clockAdvance_sub_bounds hch hbh (show ri ≤ ri + fifo i + bl i by
        linarith [hfifo0 i, hbl0 i])).1
      have h2 := mul_nonneg (Real.exp_pos (-maxClockLogRate)).le
        (show 0 ≤ ri + fifo i + bl i - ri by linarith [hfifo0 i, hbl0 i])
      unfold tcb PathSample.hostReading; linarith
    have htcb_j : tcb j ≤ PathSample.hostReading θ ω h rj + Real.exp maxClockLogRate * fifo j := by
      have h1 := (StreamingWorld.clockAdvance_sub_bounds hch hbh (show rj ≤ rj + fifo j + bl j by
        linarith [hfifo0 j, hbl0 j])).2
      unfold tcb PathSample.hostReading; rw [hbl_j, add_zero] at h1 ⊢; linarith
    have hclk := abs_hostReading_devTime_sub_le θ ω hreg dep x tStart hclk_h hclk_d
      ((i : ℝ) * D + shift) ((j : ℝ) * D + shift)
    have hdiff : |(j : ℝ) * D + shift - ((i : ℝ) * D + shift)| ≤ 131 * D := by
      have hji : (j : ℝ) - (i : ℝ) ≤ 131 := by
        have : ((j - i : ℕ) : ℝ) ≤ 131 := by exact_mod_cast (show j - i ≤ 131 by omega)
        rwa [Nat.cast_sub hi.2] at this
      rw [show (j : ℝ) * D + shift - ((i : ℝ) * D + shift) = ((j : ℝ) - (i : ℝ)) * D by ring,
        abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi.2)) (by linarith))]
      exact mul_le_mul_of_nonneg_right hji (by linarith)
    have hclk_bd : (PathSample.hostReading θ ω h rj - PathSample.hostReading θ ω h ri)
        - ((j : ℝ) * D - (i : ℝ) * D) ≤ (Real.exp (330 / 1000000) - 1) * (131 * D) := by
      have h1 := (abs_le.mp hclk).2
      have h3 := mul_le_mul_of_nonneg_left hdiff
        (sub_nonneg.mpr (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 330 / 1000000)))
      rw [show 2 * (165 / 1000000 : ℝ) = 330 / 1000000 by norm_num] at h1; linarith
    have hnum : Real.exp maxClockLogRate * zToR d1Z + (Real.exp (330 / 1000000) - 1) * (131 * D)
        ≤ gateTol physRateBound 131 D := by
      obtain ⟨hek, he330⟩ := exp_kappa_and_330_le
      rw [certChecks.2.2.2.2.2.2.1]
      dsimp only [gateTol, physRateBound, zToR, zScale] at hek he330 ⊢
      norm_num at hek he330 ⊢; nlinarith only [hDlo, hek, he330]
    have hfj := mul_le_mul_of_nonneg_left hfifo_j (Real.exp_pos maxClockLogRate).le
    linarith only [htcb_i, htcb_j, hclk_bd, hnum, hfj]
  have hle : tcb j - (j : ℝ) * D - gateTol physRateBound 131 D
      ≤ (Finset.Icc (j - 131) j).inf' ⟨j, Finset.mem_Icc.mpr ⟨Nat.sub_le j 131, le_rfl⟩⟩
          (fun i => ringValue D Prod.fst ring i - (i : ℝ) * D) :=
    Finset.le_inf' _ _ fun i hi => by linarith only [hinf i hi]
  unfold slidingMinEnv; linarith only [hle]

private theorem backlog_le_of_pauseGateAccepts (θ : HyperPaths H R) (ω : DynPaths H R)
    (hreg : PathsRegular θ ω) (dep : Deployment H R) (x : Option (Fin R)) (tStart shift : Time)
    {b j i₀ : ℕ} {D : ℝ} (hD0 : 0 ≤ D) (hDhi : D ≤ 7 / 2000) (hb261 : 261 ≤ b)
    (hj : b - 130 ≤ j ∧ j ≤ b) (hi₀ : j - 131 ≤ i₀ ∧ i₀ ≤ j)
    (hclk_h : ∀ t, |PathSample.hostLogRateAt θ ω (PathSample.devHost dep x) t| ≤ 165 / 1000000)
    (hclk_d : ∀ t, |PathSample.devLogRateAt θ ω dep x t| ≤ 165 / 1000000)
    (fifo bl : ℕ → ℝ) (hfifo0 : ∀ i, 0 ≤ fifo i) (hbl0 : ∀ i, 0 ≤ bl i)
    (hfifo_i0 : fifo i₀ ≤ zToR d2Z) (hbl_i0 : bl i₀ = 0) (rep : ℕ → ℝ)
    (hacc : pauseGateAccepts 131 (gateTol physRateBound 131 D) D
      (ringValue D Prod.fst (deviceRing 262
        (fun i => PathSample.hostReading θ ω (PathSample.devHost dep x)
          (PathSample.devTimeOf θ ω dep x tStart ((i : ℝ) * D + shift) + fifo i + bl i))
        rep b)) j = true) :
    fifo j + bl j ≤ 8841 / 1000000 := by
  set h := PathSample.devHost dep x
  set tcb : ℕ → ℝ := fun i => PathSample.hostReading θ ω h
    (PathSample.devTimeOf θ ω dep x tStart ((i : ℝ) * D + shift) + fifo i + bl i)
  set ring := deviceRing 262 tcb rep b
  unfold pauseGateAccepts at hacc; rw [decide_eq_true_eq] at hacc
  have hmin : slidingMinEnv 131 (fun i => ringValue D Prod.fst ring i - (i : ℝ) * D) j
      ≤ ringValue D Prod.fst ring i₀ - (i₀ : ℝ) * D := Finset.inf'_le _ (Finset.mem_Icc.mpr hi₀)
  rw [ringValue_deviceRing_eq D Prod.fst (mem_lastBlocks.mpr ⟨by omega, hj.2⟩)] at hacc
  rw [ringValue_deviceRing_eq D Prod.fst (mem_lastBlocks.mpr ⟨by omega, by omega⟩)] at hmin
  dsimp only at hacc hmin
  set ri := PathSample.devTimeOf θ ω dep x tStart ((i₀ : ℝ) * D + shift)
  set rj := PathSample.devTimeOf θ ω dep x tStart ((j : ℝ) * D + shift)
  have hch := PathSample.continuous_hostLogRateAt θ ω hreg h
  have hbh := PathSample.abs_hostLogRateAt_le θ ω h
  have htcb_j : PathSample.hostReading θ ω h rj + Real.exp (-maxClockLogRate) * (fifo j + bl j)
      ≤ tcb j := by
    have h1 := (StreamingWorld.clockAdvance_sub_bounds hch hbh (show rj ≤ rj + fifo j + bl j by
      linarith [hfifo0 j, hbl0 j])).1
    unfold tcb PathSample.hostReading; linarith
  have htcb_i : tcb i₀ ≤ PathSample.hostReading θ ω h ri
      + Real.exp maxClockLogRate * zToR d2Z := by
    have h1 := (StreamingWorld.clockAdvance_sub_bounds hch hbh (show ri ≤ ri + fifo i₀ + bl i₀ by
      linarith [hfifo0 i₀, hbl0 i₀])).2
    have h2 := mul_le_mul_of_nonneg_left hfifo_i0 (Real.exp_pos maxClockLogRate).le
    unfold tcb PathSample.hostReading; rw [hbl_i0, add_zero] at h1 ⊢; linarith
  have hclk := abs_hostReading_devTime_sub_le θ ω hreg dep x tStart hclk_h hclk_d
    ((i₀ : ℝ) * D + shift) ((j : ℝ) * D + shift)
  have hdiff : |(j : ℝ) * D + shift - ((i₀ : ℝ) * D + shift)| ≤ 131 * (7 / 2000) := by
    have hji : (j : ℝ) - (i₀ : ℝ) ≤ 131 := by
      have : ((j - i₀ : ℕ) : ℝ) ≤ 131 := by exact_mod_cast (show j - i₀ ≤ 131 by omega)
      rwa [Nat.cast_sub hi₀.2] at this
    rw [show (j : ℝ) * D + shift - ((i₀ : ℝ) * D + shift) = ((j : ℝ) - (i₀ : ℝ)) * D by ring,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi₀.2)) hD0)]
    exact (mul_le_mul_of_nonneg_right hji hD0).trans (mul_le_mul_of_nonneg_left hDhi (by norm_num))
  have hclk_lo : -((Real.exp (330 / 1000000) - 1) * (131 * (7 / 2000)))
      ≤ (PathSample.hostReading θ ω h rj - PathSample.hostReading θ ω h ri)
        - ((j : ℝ) * D - (i₀ : ℝ) * D) := by
    have h1 := (abs_le.mp hclk).1
    have h3 := mul_le_mul_of_nonneg_left hdiff
      (sub_nonneg.mpr (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 330 / 1000000)))
    rw [show 2 * (165 / 1000000 : ℝ) = 330 / 1000000 by norm_num] at h1; linarith
  obtain ⟨hek, he330⟩ := exp_kappa_and_330_le
  have hbl_e : Real.exp (-maxClockLogRate) * (fifo j + bl j)
      ≤ Real.exp maxClockLogRate * zToR d2Z + gateTol physRateBound 131 D
        + (Real.exp (330 / 1000000) - 1) * (131 * (7 / 2000)) := by
    linarith only [hacc, hmin, htcb_j, htcb_i, hclk_lo]
  have hmul := mul_le_mul_of_nonneg_left hbl_e (Real.exp_pos maxClockLogRate).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
    certChecks.2.2.2.2.2.2.2] at hmul
  dsimp only [gateTol, physRateBound, zToR, zScale] at hmul hek he330
  norm_num at hmul hek he330 ⊢
  nlinarith only [hmul, hek, he330, hDhi, Real.exp_pos maxClockLogRate]

private theorem deviceFilterWithSlow_eq_some {win stride : ℕ} {tol D : ℝ}
    {ring : List (ℕ × ℝ × ℝ)} {slow : List (ℕ × ℝ)} {bRef : ℕ} {rRef : ℝ}
    (hlast : ((((ring.drop (ring.length - win)).map Prod.fst).filter
      (pauseGateAccepts win tol D (ringValue D Prod.fst ring))).map
        fun j => (j, ringValue D Prod.snd ring j - (j : ℝ) * D)).getLast?
      = some (bRef, rRef)) :
    let acc := (((ring.drop (ring.length - win)).map Prod.fst).filter
      (pauseGateAccepts win tol D (ringValue D Prod.fst ring))).map
        fun j => (j, ringValue D Prod.snd ring j - (j : ℝ) * D)
    let nextSlow := updateSlowRing stride slow acc
    let slopeSrc := if 8 ≤ nextSlow.length then nextSlow else acc
    let slopes := halfWindowSlopes D slopeSrc
    let slope := if slopes.isEmpty then (0 : ℝ) else medianOf slopes
    let origs := acc.map fun (j, r) => r - slope * (((j : ℝ) - (bRef : ℝ)) * D)
    (deviceFilterWithSlow win stride tol D ring slow).1 = some ⟨bRef, medianOf origs, slope⟩ := by
  unfold deviceFilterWithSlow; dsimp only; rw [hlast]

private theorem abs_slope_of_halfWindowSlopes_le (D : ℝ) (acc : List (ℕ × ℝ)) :
    |(if (halfWindowSlopes D acc).isEmpty then (0 : ℝ)
      else medianOf (halfWindowSlopes D acc))| ≤ 1 / 1000 := by
  set slopes := halfWindowSlopes D acc; split_ifs with hem
  · norm_num
  · have hsne : slopes ≠ [] := by simpa [List.isEmpty_iff] using hem
    have hflt : (slopes.filter fun s => decide (-(1 / 1000 : ℝ) ≤ s ∧ s ≤ 1 / 1000)) = slopes :=
      List.filter_eq_self.mpr fun s hs => by
        unfold slopes halfWindowSlopes at hs; rw [List.mem_filterMap] at hs
        obtain ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _, hsome⟩ := hs; dsimp only at hsome
        split_ifs at hsome; injection hsome with hs'; subst hs'
        refine decide_eq_true (abs_le.mp ?_); unfold clampSkew maxRelSkew; rw [abs_le]
        exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    exact abs_le.mpr (medianOf_mem_Icc_of_majority hsne (by
      rw [hflt]; exact Nat.div_lt_self (List.length_pos_iff.mpr hsne) (by decide)))

private theorem deviceFilterWithSlow_readAt_bounds_of_acc (θ : HyperPaths H R) (ω : DynPaths H R)
    (hreg : PathsRegular θ ω) (dep : Deployment H R) (x : Option (Fin R)) (tStart : Time)
    {b idx stride : ℕ} {D ε_lo ε_hi : ℝ} (hD : D = (dep.devBlockSize x : ℝ) / dep.rate)
    (hb261 : 261 ≤ b) (hidx_lo : b * dep.devBlockSize x ≤ idx)
    (hidx_hi : idx ≤ (b + 1) * dep.devBlockSize x)
    (hclk_h : ∀ t, |PathSample.hostLogRateAt θ ω (PathSample.devHost dep x) t| ≤ 165 / 1000000)
    (hclk_d : ∀ t, |PathSample.devLogRateAt θ ω dep x t| ≤ 165 / 1000000)
    (tcb rep : ℕ → ℝ) (hDhi : D ≤ 7 / 2000) (ring : List (ℕ × ℝ × ℝ))
    (slow : List (ℕ × ℝ)) (hring_def : ring = deviceRing 262 tcb rep b) :
    let tol := gateTol physRateBound 131 D
    let accBlocks := ((ring.drop (ring.length - 131)).map Prod.fst).filter
      (pauseGateAccepts 131 tol D (ringValue D Prod.fst ring))
    let good (j : ℕ) : Bool := decide (
      PathSample.hostReading θ ω (PathSample.devHost dep x)
          (PathSample.devTimeOf θ ω dep x tStart ((j : ℝ) * D)) - ε_lo ≤ rep j
      ∧ rep j ≤ PathSample.hostReading θ ω (PathSample.devHost dep x)
          (PathSample.devTimeOf θ ω dep x tStart ((j : ℝ) * D)) + ε_hi)
    accBlocks ≠ [] → accBlocks.length / 2 < (accBlocks.filter good).length →
    ∃ e, (deviceFilterWithSlow 131 stride tol D ring slow).1 = some e
      ∧ PathSample.hostReading θ ω (PathSample.devHost dep x)
            (PathSample.devTimeOf θ ω dep x tStart ((idx : ℝ) / dep.rate))
            - (ε_lo + zToR epsLinZ) ≤ e.readAt dep.rate D idx
      ∧ e.readAt dep.rate D idx ≤ PathSample.hostReading θ ω (PathSample.devHost dep x)
            (PathSample.devTimeOf θ ω dep x tStart ((idx : ℝ) / dep.rate))
            + (ε_hi + zToR epsLinZ) := by
  intro tol accBlocks good hne hmaj
  have hDpos : 0 < D := by
    rw [hD]; exact div_pos (by exact_mod_cast dep.devBlockSize_pos x) dep.rate_pos
  set acc := accBlocks.map fun j => (j, ringValue D Prod.snd ring j - (j : ℝ) * D)
  have hacc_ne : acc ≠ [] := fun h => hne (List.map_eq_nil_iff.mp h)
  obtain ⟨⟨bRef, rRef⟩, hlast⟩ := Option.ne_none_iff_exists'.mp
    (Option.isSome_iff_ne_none.mp (List.getLast?_isSome.mpr hacc_ne))
  set nextSlow := updateSlowRing stride slow acc
  set slopeSrc := if 8 ≤ nextSlow.length then nextSlow else acc
  set slope := if (halfWindowSlopes D slopeSrc).isEmpty then (0 : ℝ)
    else medianOf (halfWindowSlopes D slopeSrc)
  set origs := acc.map fun (j, r) => r - slope * (((j : ℝ) - (bRef : ℝ)) * D)
  have hdf : (deviceFilterWithSlow 131 stride tol D ring slow).1
      = some ⟨bRef, medianOf origs, slope⟩ :=
    deviceFilterWithSlow_eq_some hlast
  have hslope_bd : |slope| ≤ 1 / 1000 := abs_slope_of_halfWindowSlopes_le D slopeSrc
  have hring_len : ring.length = 262 := by
    rw [hring_def]; unfold deviceRing lastBlocks; rw [List.length_map, List.length_range']; omega
  have hacc_sub : ∀ j ∈ accBlocks, b - 130 ≤ j ∧ j ≤ b ∧ j ∈ lastBlocks 262 b := fun j hj => by
    have hj' := (List.mem_filter.mp hj).1; rw [hring_len, List.mem_map] at hj'
    obtain ⟨e, he, rfl⟩ := hj'; rw [hring_def] at he; unfold deviceRing at he
    rw [← List.map_drop, List.mem_map] at he; obtain ⟨k, hk, heq⟩ := he
    have : k = e.1 := by rw [← heq]
    subst this
    have hdrop : (lastBlocks 262 b).drop (262 - 131) = List.range' (b - 130) 131 := by
      unfold lastBlocks; rw [List.drop_range']
      rw [show b + 1 - 262 + (262 - 131) = b - 130 by omega,
        show b + 1 - (b + 1 - 262) - (262 - 131) = 131 by omega]
    rw [hdrop, List.mem_range'_1] at hk
    exact ⟨hk.1, by omega, mem_lastBlocks.mpr ⟨by omega, by omega⟩⟩
  set nomT : ℝ := (idx : ℝ) / dep.rate
  set t_idx := PathSample.devTimeOf θ ω dep x tStart nomT
  set targetOrig : ℝ := PathSample.hostReading θ ω (PathSample.devHost dep x) t_idx
    - nomT - slope * (nomT - (bRef : ℝ) * D)
  have hlin_bd : (1 / 1000 + (Real.exp (330 / 1000000) - 1)) * (131 * D) ≤ zToR epsLinZ := by
    have he330 : Real.exp (330 / 1000000 : ℝ) ≤ zToR (zExpHi (330 * (zScale / 1000000))) := by
      rw [certChecks.2.2.2.2.1]; exact exp_kappa_and_330_le.2
    have hf1 : 1 / 1000 + (Real.exp (330 / 1000000 : ℝ) - 1)
        ≤ zToR (zScale / 1000 + (zExpHi (330 * (zScale / 1000000)) - zScale)) := by
      rw [show zToR (zScale / 1000 + (zExpHi (330 * (zScale / 1000000)) - zScale))
        = 1 / 1000 + (zToR (zExpHi (330 * (zScale / 1000000))) - 1) by
          unfold zToR zScale; push_cast; ring]; linarith
    have hf2 : 131 * D ≤ zToR (131 * dHiZ) := by
      rw [show zToR (131 * dHiZ) = 131 * (7 / 2000 : ℝ) by unfold zToR dHiZ zScale; norm_num]
      linarith
    have h0a := add_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000)
      (sub_nonneg.mpr (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 330 / 1000000)))
    exact (mul_le_mul hf1 hf2 (by positivity) (h0a.trans hf1)).trans (zMulHi_ge _ _)
  have horigs_eq : origs = accBlocks.map fun j =>
      (ringValue D Prod.snd ring j - (j : ℝ) * D) - slope * (((j : ℝ) - (bRef : ℝ)) * D) := by
    simp [origs, acc, List.map_map, Function.comp_def]
  have hmaj_origs : origs.length / 2 < (origs.filter fun o =>
      decide (targetOrig - (ε_lo + zToR epsLinZ) ≤ o
        ∧ o ≤ targetOrig + (ε_hi + zToR epsLinZ))).length := by
    rw [horigs_eq, List.length_map, List.filter_map, List.length_map]
    refine lt_of_lt_of_le hmaj (filter_length_le_of_mem fun j hj hgj => ?_)
    have hrep := decide_eq_true_eq.mp hgj; obtain ⟨hj1, hj2, hjm⟩ := hacc_sub j hj
    have hspan : |nomT - (j : ℝ) * D| ≤ 131 * D := by
      have hb_lo : (b : ℝ) * D ≤ nomT := by
        rw [hD]; dsimp only [nomT]; rw [mul_div_assoc', ← Nat.cast_mul]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hidx_lo) dep.rate_pos.le
      have hb_hi : nomT ≤ ((b + 1 : ℕ) : ℝ) * D := by
        rw [hD]; dsimp only [nomT]; rw [mul_div_assoc', ← Nat.cast_mul]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hidx_hi) dep.rate_pos.le
      have hj_lo : ((b : ℝ) - 130) ≤ (j : ℝ) := by
        have : ((b - 130 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        rwa [Nat.cast_sub (by omega)] at this
      push_cast at hb_hi
      have h1 := mul_le_mul_of_nonneg_right hj_lo hDpos.le
      have h2 := mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ (b : ℝ) by exact_mod_cast hj2) hDpos.le
      rw [abs_le]; constructor <;> linarith only [hb_lo, hb_hi, h1, h2, hDpos]
    have hclk := abs_hostReading_devTime_sub_le θ ω hreg dep x tStart
      hclk_h hclk_d ((j : ℝ) * D) nomT
    have hclk_bd : |(PathSample.hostReading θ ω (PathSample.devHost dep x) t_idx
        - PathSample.hostReading θ ω (PathSample.devHost dep x)
          (PathSample.devTimeOf θ ω dep x tStart ((j : ℝ) * D))) - (nomT - (j : ℝ) * D)|
        ≤ (Real.exp (330 / 1000000) - 1) * (131 * D) := by
      rw [show 2 * (165 / 1000000 : ℝ) = 330 / 1000000 by norm_num] at hclk
      exact hclk.trans (mul_le_mul_of_nonneg_left hspan
        (sub_nonneg.mpr (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 330 / 1000000))))
    have hts : |slope * (nomT - (j : ℝ) * D)| ≤ (1 / 1000) * (131 * D) := by
      rw [abs_mul]; exact mul_le_mul hslope_bd hspan (abs_nonneg _) (by norm_num)
    have hrv : ringValue D Prod.snd ring j = rep j := by
      rw [hring_def]; exact ringValue_deviceRing_eq D Prod.snd hjm
    simp only [Function.comp_apply, decide_eq_true_eq]; rw [hrv]
    have hrew : (rep j - (j : ℝ) * D) - slope * (((j : ℝ) - (bRef : ℝ)) * D) - targetOrig
        = (rep j - PathSample.hostReading θ ω (PathSample.devHost dep x)
            (PathSample.devTimeOf θ ω dep x tStart ((j : ℝ) * D)))
          - ((PathSample.hostReading θ ω (PathSample.devHost dep x) t_idx
              - PathSample.hostReading θ ω (PathSample.devHost dep x)
                (PathSample.devTimeOf θ ω dep x tStart ((j : ℝ) * D))) - (nomT - (j : ℝ) * D))
          + slope * (nomT - (j : ℝ) * D) := by dsimp only [targetOrig]; ring
    have hc1 := abs_le.mp hclk_bd; have hs1 := abs_le.mp hts
    exact ⟨by linarith only [hrew, hrep.1, hc1.2, hs1.1, hlin_bd],
      by linarith only [hrew, hrep.2, hc1.1, hs1.2, hlin_bd]⟩
  refine ⟨⟨bRef, medianOf origs, slope⟩, hdf, ?_⟩
  have hmed := medianOf_mem_Icc_of_majority (by rw [horigs_eq]; simp [hne]) hmaj_origs
  have hdiff_eq : (DevEst.mk bRef (medianOf origs) slope).readAt dep.rate D idx
      - PathSample.hostReading θ ω (PathSample.devHost dep x) t_idx
      = medianOf origs - targetOrig := by
    unfold DevEst.readAt; dsimp only [targetOrig, nomT]; ring
  exact ⟨by linarith only [hdiff_eq, hmed.1], by linarith only [hdiff_eq, hmed.2]⟩

end DeviceFilterBounds

/-! ## Section 3: Deterministic Closed-Loop Playout Liveness and Zero-Multiplier Mute Bound -/

section DeterministicPlayout

variable [DecidableEq H]

def ClkOk (dep : Deployment H R) (r : Fin R) (p : UnifiedSpace H R) : Prop :=
  let θ := extractHyper p.1; let ω := extractDyn p.2
  ∀ t : Time, |PathSample.hostLogRateAt θ ω dep.sender t| ≤ 165 / 1000000
    ∧ |PathSample.devLogRateAt θ ω dep none t| ≤ 165 / 1000000
    ∧ |PathSample.devLogRateAt θ ω dep (some (dep.device r)) t| ≤ 165 / 1000000

def capFifo (dep : Deployment H R) (p : UnifiedSpace H R) (c : ℕ) : ℝ :=
  PathSample.capturePrePause (extractHyper p.1) (extractDyn p.2) dep c
    - PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
        ((c + 1) * dep.devBlockSize none - 1)

def capBl (dep : Deployment H R) (p : UnifiedSpace H R) (c : ℕ) : ℝ :=
  GenerativeWorld.backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) dep.sender)
    (PathSample.capturePrePause (extractHyper p.1) (extractDyn p.2) dep c)

def spkFifo (dep : Deployment H R) (r : Fin R) (p : UnifiedSpace H R) (b : ℕ) : ℝ :=
  PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r b
    - PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b

def spkBl (dep : Deployment H R) (r : Fin R) (p : UnifiedSpace H R) (b : ℕ) : ℝ :=
  GenerativeWorld.backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) dep.sender)
    (PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r b)

omit [DecidableEq H] in
private theorem capFifo_nonneg (dep : Deployment H R) (p : UnifiedSpace H R) (c : ℕ) :
    0 ≤ capFifo dep p c := by
  unfold capFifo PathSample.capturePrePause
  have h1 := StreamingWorld.le_fifoMax (fun b' =>
    let lastCap := PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
      ((b' + 1) * dep.devBlockSize none - 1)
    lastCap + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep none b' lastCap) c
  have h2 := PathSample.devCbJitter_nonneg (extractHyper p.1) (extractDyn p.2) dep none c
    (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
      ((c + 1) * dep.devBlockSize none - 1))
  linarith

omit [DecidableEq H] in
private theorem spkFifo_nonneg (dep : Deployment H R) (r : Fin R) (p : UnifiedSpace H R) (b : ℕ) :
    0 ≤ spkFifo dep r p b := by
  unfold spkFifo PathSample.speakerPrePause
  have h1 := StreamingWorld.le_fifoMax (fun b' =>
    let req := PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b'
    req + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep
      (some (dep.device r)) b' req) b
  have h2 := PathSample.devCbJitter_nonneg (extractHyper p.1) (extractDyn p.2) dep
    (some (dep.device r)) b (PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b)
  linarith

omit [DecidableEq H] in
theorem devTimeOf_sub_le_ge (θ : HyperPaths H R) (ω : DynPaths H R)
    (hreg : PathsRegular θ ω) (dep : Deployment H R) (x : Option (Fin R)) (tStart : Time)
    {a₁ a₂ : ℝ} (h12 : a₁ ≤ a₂) :
    Real.exp (-maxClockLogRate) * (a₂ - a₁)
      ≤ PathSample.devTimeOf θ ω dep x tStart a₂ - PathSample.devTimeOf θ ω dep x tStart a₁
    ∧ PathSample.devTimeOf θ ω dep x tStart a₂ - PathSample.devTimeOf θ ω dep x tStart a₁
      ≤ Real.exp maxClockLogRate * (a₂ - a₁) := by
  have hcd := PathSample.continuous_devLogRateAt θ ω hreg dep x
  have hbd := PathSample.abs_devLogRateAt_le θ ω dep x
  have hsurj := clockAdvance_surjective hcd
    (StreamingWorld.clockAdvance_tendsto_atTop_of_bdd hcd hbd)
    (StreamingWorld.clockAdvance_tendsto_atBot_of_bdd hcd hbd)
  set s₁ := PathSample.devTimeOf θ ω dep x tStart a₁
  set s₂ := PathSample.devTimeOf θ ω dep x tStart a₂
  have hsle : s₁ ≤ s₂ := by
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · exact (clockAdvanceTime_strictMono hcd hsurj (by linarith)).le
  have hdb := StreamingWorld.clockAdvance_sub_bounds hcd hbd hsle
  rw [show clockAdvance (PathSample.devLogRateAt θ ω dep x) s₂
    - clockAdvance (PathSample.devLogRateAt θ ω dep x) s₁ = a₂ - a₁ by
      dsimp only [s₁, s₂]; unfold PathSample.devTimeOf
      rw [clockAdvance_clockAdvanceTime hsurj, clockAdvance_clockAdvanceTime hsurj]; ring] at hdb
  constructor
  · have h := mul_le_mul_of_nonneg_left hdb.2 (Real.exp_pos (-maxClockLogRate)).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h
  · have h := mul_le_mul_of_nonneg_left hdb.1 (Real.exp_pos maxClockLogRate).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h

theorem exists_cap_ge (dep : Deployment H R) (p : UnifiedSpace H R) (t : Time) :
    ∃ c : ℕ, t ≤ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
      ((c + 1) * dep.devBlockSize none - 1) := by
  have hB : 0 < dep.devBlockSize none := dep.devBlockSize_pos none
  have hrate : 0 < dep.rate := dep.rate_pos
  have hexp : 0 < Real.exp (-maxClockLogRate) := Real.exp_pos _
  set N := Nat.ceil (max 0 t * dep.rate / Real.exp (-maxClockLogRate)) + 1
  refine ⟨N, ?_⟩
  have h0 := unifiedWorld_capture_zero dep p
  have hsub := (unifiedWorld_capture_sub_bounds dep p (m := 0)
    (n := (N + 1) * dep.devBlockSize none - 1) (Nat.zero_le _)).1
  have hge : (N : ℝ) ≤ (((N + 1) * dep.devBlockSize none - 1 : ℕ) : ℝ) := by
    have hmul1 : N + 1 ≤ (N + 1) * dep.devBlockSize none :=
      Nat.le_mul_of_pos_right _ hB
    exact_mod_cast (show N ≤ (N + 1) * dep.devBlockSize none - 1 by omega)
  have hN : max 0 t * dep.rate / Real.exp (-maxClockLogRate) ≤ (N : ℝ) := by
    have := Nat.le_ceil (max 0 t * dep.rate / Real.exp (-maxClockLogRate))
    have : (Nat.ceil (max 0 t * dep.rate / Real.exp (-maxClockLogRate)) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.le_succ _
    linarith
  have hmul : max 0 t ≤ Real.exp (-maxClockLogRate) * ((N : ℝ) / dep.rate) := by
    rw [div_le_iff₀ hexp] at hN; rw [mul_div_assoc', le_div_iff₀ hrate]; linarith
  have h1 : (unifiedWorld dep p).source.capture 0 = 0 := h0
  change (unifiedWorld dep p).source.capture ((N + 1) * dep.devBlockSize none - 1) ≥ t
  rw [h1, sub_zero, Nat.cast_zero, sub_zero] at hsub
  have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hge hrate.le) hexp.le
  linarith [le_max_right (0 : ℝ) t]

theorem exists_handed_gt (dep : Deployment H R) (r : Fin R) (p : UnifiedSpace H R)
    (b : ℕ) : ∃ c : ℕ, ((unifiedWorld dep p).speaker r).asked b
      < (unifiedWorld dep p).source.handed c := by
  obtain ⟨c, hc⟩ := exists_cap_ge dep p (((unifiedWorld dep p).speaker r).asked b + 1)
  exact ⟨c, lt_of_lt_of_le (by linarith) (hc.trans ((unifiedWorld dep p).source.handed_after c))⟩

def capIdx0 (dep : Deployment H R) (r : Fin R) (p : UnifiedSpace H R) (b : ℕ) : ℕ :=
  Nat.find (exists_cap_ge dep p
    (PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b - zToR dCapZ)) - 1

def capIdx1 (dep : Deployment H R) (r : Fin R) (p : UnifiedSpace H R) (b : ℕ) : ℕ :=
  Nat.find (exists_cap_ge dep p
    (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
      ((b + 1) * dep.devBlockSize (some (dep.device r))))) - 1

def mStart (dep : Deployment H R) (r : Fin R) (p : UnifiedSpace H R) : ℕ :=
  230 + Nat.ceil (16 * max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)))

theorem exp_emk_bounds :
    zToR emkZ ≤ Real.exp (-maxClockLogRate) ∧ Real.exp maxClockLogRate ≤ zToR ekZ
      ∧ zToR em2kZ ≤ Real.exp (-(2 * maxClockLogRate))
      ∧ Real.exp (2 * maxClockLogRate) ≤ zToR e2kZ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := zExpLo_le (-(zScale / 2000))
    rwa [show zToR (-(zScale / 2000)) = -maxClockLogRate by
      unfold maxClockLogRate zToR zScale; norm_num] at h
  · rw [certChecks.2.2.2.1]; exact exp_kappa_and_330_le.1
  · have h := zExpLo_le (-(zScale / 1000))
    rwa [show zToR (-(zScale / 1000)) = -(2 * maxClockLogRate) by
      unfold maxClockLogRate zToR zScale; norm_num] at h
  · have h := zExpHi_ge (x := zScale / 1000) (by unfold zScale; decide)
    rwa [show zToR (zScale / 1000) = 2 * maxClockLogRate by
      unfold maxClockLogRate zToR zScale; norm_num] at h

theorem dMin_le_cap_step {dep : Deployment H R} {lookahead : ℕ+} {u : ℝ}
    (hC : LocalPlayContract dep lookahead u) (p : UnifiedSpace H R) {c₁ c₂ : ℕ} (h12 : c₁ ≤ c₂) :
    ((c₂ - c₁ : ℕ) : ℝ) * zToR dMinZ
      ≤ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
          ((c₂ + 1) * dep.devBlockSize none - 1)
        - PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
          ((c₁ + 1) * dep.devBlockSize none - 1) := by
  have hB : 0 < dep.devBlockSize none := dep.devBlockSize_pos none
  have hsub := (unifiedWorld_capture_sub_bounds dep p
    (m := (c₁ + 1) * dep.devBlockSize none - 1)
    (n := (c₂ + 1) * dep.devBlockSize none - 1)
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right h12 1)) 1)).1
  have hdiff : ((((c₂ + 1) * dep.devBlockSize none - 1 : ℕ) : ℝ)
      - (((c₁ + 1) * dep.devBlockSize none - 1 : ℕ) : ℝ)) / dep.rate
      = ((c₂ - c₁ : ℕ) : ℝ) * ((dep.devBlockSize none : ℝ) / dep.rate) := by
    have h1 : 1 ≤ (c₁ + 1) * dep.devBlockSize none := Nat.mul_pos (Nat.succ_pos _) hB
    have h2 : 1 ≤ (c₂ + 1) * dep.devBlockSize none := Nat.mul_pos (Nat.succ_pos _) hB
    rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h12]; push_cast; ring
  have hdMin : zToR dMinZ
      ≤ Real.exp (-maxClockLogRate) * ((dep.devBlockSize none : ℝ) / dep.rate) := by
    have hlo : zToR dLoZ ≤ (dep.devBlockSize none : ℝ) / dep.rate := by
      rw [show zToR dLoZ = 33 / 10000 by unfold zToR dLoZ zScale; norm_num]; exact hC.hcapDur_lo
    exact (zMulLo_le emkZ dLoZ).trans (mul_le_mul exp_emk_bounds.1 hlo
      (by unfold zToR dLoZ zScale; norm_num) (Real.exp_pos _).le)
  rw [hdiff] at hsub
  have hm := mul_le_mul_of_nonneg_left hdMin (Nat.cast_nonneg (c₂ - c₁))
  exact (by linarith : ((c₂ - c₁ : ℕ) : ℝ) * zToR dMinZ ≤ _).trans hsub

theorem capIdx_props {dep : Deployment H R} {lookahead : ℕ+} {u : ℝ}
    (hC : LocalPlayContract dep lookahead u) (r : Fin R) (p : UnifiedSpace H R) {m b : ℕ}
    (hm : mStart dep r p ≤ m) (hb1 : 20 * m ≤ b) (hb2 : b ≤ 20 * m + 19) :
    let θ := extractHyper p.1; let ω := extractDyn p.2
    let Bc := dep.devBlockSize none; let Bs := dep.devBlockSize (some (dep.device r))
    261 ≤ b ∧ 3400 ≤ capIdx0 dep r p (20 * m)
      ∧ capIdx0 dep r p (20 * m) ≤ capIdx0 dep r p b
      ∧ capIdx0 dep r p b ≤ capIdx1 dep r p b
      ∧ capIdx1 dep r p b ≤ capIdx1 dep r p (20 * m + 19)
      ∧ capIdx1 dep r p (20 * m + 19) ≤ capIdx0 dep r p (20 * m) + 23
      ∧ PathSample.captureAt θ ω dep ((capIdx0 dep r p b + 1) * Bc - 1) + zToR dCapZ
          < PathSample.requestAt θ ω dep r b
      ∧ PathSample.requestAt θ ω dep r b
          ≤ PathSample.captureAt θ ω dep ((capIdx0 dep r p b + 2) * Bc - 1) + zToR dCapZ
      ∧ ∀ c, PathSample.captureAt θ ω dep ((c + 1) * Bc - 1)
          < PathSample.outAt θ ω dep r ((b + 1) * Bs) → c ≤ capIdx1 dep r p b := by
  intro θ ω Bc Bs
  have hB : 0 < Bc := dep.devBlockSize_pos none
  have hBs : 0 < Bs := dep.devBlockSize_pos (some (dep.device r))
  have hreg := extractRegular p.1 p.2
  have hek := exp_emk_bounds.2.1; have hemk := exp_emk_bounds.1
  have hreq_mono : Monotone (PathSample.requestAt θ ω dep r) := fun a₁ a₂ h12 => by
    have hle : ((a₁ * Bs : ℕ) : ℝ) / dep.rate - dep.speakerLead r
        ≤ ((a₂ * Bs : ℕ) : ℝ) / dep.rate - dep.speakerLead r := by
      have hm12 : ((a₁ * Bs : ℕ) : ℝ) ≤ ((a₂ * Bs : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right Bs h12
      linarith [div_le_div_of_nonneg_right hm12 dep.rate_pos.le]
    have hsub := (devTimeOf_sub_le_ge θ ω hreg dep (some (dep.device r))
      (PathSample.devStartTime ω (dep.device r)) hle).1
    change Real.exp (-maxClockLogRate) * _
      ≤ PathSample.requestAt θ ω dep r a₂ - PathSample.requestAt θ ω dep r a₁ at hsub
    nlinarith [Real.exp_pos (-maxClockLogRate)]
  have hcap_gt : ∀ k : ℕ, 20 * m ≤ k →
      PathSample.captureAt θ ω dep ((3400 + 1) * Bc - 1) + zToR dCapZ
        < PathSample.requestAt θ ω dep r k := by
    intro k hk
    have hcap_hi : PathSample.captureAt θ ω dep (3401 * Bc - 1) ≤ 12 := by
      have h0 := unifiedWorld_capture_zero dep p
      have hsub := (unifiedWorld_capture_sub_bounds dep p (m := 0)
        (n := 3401 * Bc - 1) (Nat.zero_le _)).2
      rw [h0, sub_zero, Nat.cast_zero, sub_zero] at hsub
      change PathSample.captureAt θ ω dep (3401 * Bc - 1) ≤ _ at hsub
      have h1 : (((3401 * Bc - 1 : ℕ) : ℝ) / dep.rate) ≤ 3401 * (7 / 2000 : ℝ) := by
        have hle : ((3401 * Bc - 1 : ℕ) : ℝ) ≤ (3401 : ℝ) * (Bc : ℝ) := by
          exact_mod_cast Nat.sub_le (3401 * Bc) 1
        calc (((3401 * Bc - 1 : ℕ) : ℝ) / dep.rate)
            ≤ (3401 : ℝ) * ((Bc : ℝ) / dep.rate) := by
                rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hle dep.rate_pos.le
          _ ≤ 3401 * (7 / 2000) := mul_le_mul_of_nonneg_left hC.hcapDur_hi (by norm_num)
      have hek' : Real.exp maxClockLogRate ≤ 100050039 / 100000000 := by
        simpa [zToR, zScale, certChecks.2.2.2.1] using hek
      nlinarith [Real.exp_pos maxClockLogRate]
    have hreq_lo : 13 ≤ PathSample.requestAt θ ω dep r k := by
      have h0 := unifiedWorld_out_zero dep p r
      have harg : (0 : ℝ) ≤ ((k * Bs : ℕ) : ℝ) / dep.rate - dep.speakerLead r := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by unfold mStart at hm; omega)
        have hd : 33 / 10000 ≤ (Bs : ℝ) / dep.rate := hC.houtDur_lo r
        have hl : dep.speakerLead r ≤ 1 / 400 := hC.hlead_hi r
        have hmul : ((k * Bs : ℕ) : ℝ) / dep.rate = (k : ℝ) * ((Bs : ℝ) / dep.rate) := by
          rw [Nat.cast_mul, mul_div_assoc']
        rw [hmul]; nlinarith
      have hsub := (devTimeOf_sub_le_ge θ ω hreg dep (some (dep.device r))
        (PathSample.devStartTime ω (dep.device r)) harg).1
      change Real.exp (-maxClockLogRate) * (((k * Bs : ℕ) : ℝ) / dep.rate - dep.speakerLead r - 0)
        ≤ PathSample.requestAt θ ω dep r k
          - PathSample.devTimeOf θ ω dep (some (dep.device r))
              (PathSample.devStartTime ω (dep.device r)) 0 at hsub
      have hdt0 : PathSample.devTimeOf θ ω dep (some (dep.device r))
          (PathSample.devStartTime ω (dep.device r)) 0
          = PathSample.devStartTime ω (dep.device r) := by
        have h0' : PathSample.outAt θ ω dep r 0 = PathSample.devStartTime ω (dep.device r) := h0
        simpa [PathSample.outAt] using h0'
      rw [hdt0, sub_zero] at hsub
      have hkR : (4600 : ℝ)
          + 320 * max 0 (-PathSample.devStartTime ω (dep.device r)) ≤ (k : ℝ) := by
        have h1 : (230 + Nat.ceil (16 * max 0 (-PathSample.devStartTime ω (dep.device r))) : ℕ)
            ≤ m := hm
        have h2 : 20 * (230 + Nat.ceil (16 * max 0 (-PathSample.devStartTime ω (dep.device r))))
            ≤ k := by omega
        have h3 : (20 : ℝ) * (230 + (Nat.ceil (16 * max 0
            (-PathSample.devStartTime ω (dep.device r))) : ℝ)) ≤ (k : ℝ) := by exact_mod_cast h2
        linarith [Nat.le_ceil (16 * max 0 (-PathSample.devStartTime ω (dep.device r)))]
      have hemk' : 9994 / 10000 ≤ Real.exp (-maxClockLogRate) := by
        have h := exp_emk_bounds.1
        have heq : emkZ = 99949986 := by decide +kernel
        rw [heq] at h; unfold zToR zScale at h; norm_num at h; linarith
      have hd := hC.houtDur_lo r; have hl := hC.hlead_hi r
      have hmul : (4600 + 320 * max 0 (-PathSample.devStartTime ω (dep.device r))) * (33 / 10000)
          ≤ ((k * Bs : ℕ) : ℝ) / dep.rate := by
        have h1 : ((k * Bs : ℕ) : ℝ) / dep.rate = (k : ℝ) * ((Bs : ℝ) / dep.rate) := by
          rw [Nat.cast_mul, mul_div_assoc']
        rw [h1]; exact mul_le_mul hkR hd (by norm_num) (by positivity)
      have hmax := le_max_right (0 : ℝ) (-PathSample.devStartTime ω (dep.device r))
      have hmax0 := le_max_left (0 : ℝ) (-PathSample.devStartTime ω (dep.device r))
      nlinarith
    have hdc : zToR dCapZ = 2 / 1000 := by unfold zToR dCapZ zScale; norm_num
    linarith
  have hfind0_ge : ∀ k, 20 * m ≤ k → 3401 ≤ Nat.find (exists_cap_ge dep p
      (PathSample.requestAt θ ω dep r k - zToR dCapZ)) := fun k hk => by
    by_contra hlt; push Not at hlt
    set f := Nat.find (exists_cap_ge dep p (PathSample.requestAt θ ω dep r k - zToR dCapZ))
    have hf := Nat.find_spec (exists_cap_ge dep p (PathSample.requestAt θ ω dep r k - zToR dCapZ))
    have hcm : PathSample.captureAt θ ω dep ((f + 1) * Bc - 1)
        ≤ PathSample.captureAt θ ω dep (3401 * Bc - 1) :=
      (PathSample.captureAt_strictMono θ ω hreg dep).monotone
        (Nat.sub_le_sub_right (Nat.mul_le_mul_right Bc (by omega)) 1)
    linarith [hcap_gt k hk]
  have hf0_m := hfind0_ge (20 * m) le_rfl; have hf0_b := hfind0_ge b hb1
  have hc0_lo : 3400 ≤ capIdx0 dep r p (20 * m) := by unfold capIdx0; omega
  have hc0_mono : capIdx0 dep r p (20 * m) ≤ capIdx0 dep r p b := by
    unfold capIdx0
    have hle : Nat.find (exists_cap_ge dep p (PathSample.requestAt θ ω dep r (20 * m) - zToR dCapZ))
        ≤ Nat.find (exists_cap_ge dep p (PathSample.requestAt θ ω dep r b - zToR dCapZ)) := by
      refine Nat.find_min' _ ?_
      have hspec :=
        Nat.find_spec (exists_cap_ge dep p (PathSample.requestAt θ ω dep r b - zToR dCapZ))
      linarith [hreq_mono hb1]
    omega
  have hc0_lt : PathSample.captureAt θ ω dep ((capIdx0 dep r p b + 1) * Bc - 1) + zToR dCapZ
      < PathSample.requestAt θ ω dep r b := by
    have hlt := Nat.find_min (exists_cap_ge dep p (PathSample.requestAt θ ω dep r b - zToR dCapZ))
      (show capIdx0 dep r p b < _ by unfold capIdx0; omega)
    push Not at hlt; linarith
  have hc0_ge : PathSample.requestAt θ ω dep r b
      ≤ PathSample.captureAt θ ω dep ((capIdx0 dep r p b + 2) * Bc - 1) + zToR dCapZ := by
    have hspec :=
      Nat.find_spec (exists_cap_ge dep p (PathSample.requestAt θ ω dep r b - zToR dCapZ))
    have heq : Nat.find (exists_cap_ge dep p (PathSample.requestAt θ ω dep r b - zToR dCapZ)) + 1
        = capIdx0 dep r p b + 2 := by unfold capIdx0; omega
    rw [heq] at hspec; linarith
  have hreq_lt_out : ∀ k, PathSample.requestAt θ ω dep r k
      < PathSample.outAt θ ω dep r ((k + 1) * Bs) := fun k => by
    have hlt : ((k * Bs : ℕ) : ℝ) / dep.rate - dep.speakerLead r
        < (((k + 1) * Bs : ℕ) : ℝ) / dep.rate := by
      have : ((k * Bs : ℕ) : ℝ) ≤ (((k + 1) * Bs : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right Bs (Nat.le_succ k)
      have := div_le_div_of_nonneg_right this dep.rate_pos.le
      linarith [dep.speakerLead_pos r]
    have hsub := (devTimeOf_sub_le_ge θ ω hreg dep (some (dep.device r))
      (PathSample.devStartTime ω (dep.device r)) hlt.le).1
    change Real.exp (-maxClockLogRate) * _
      ≤ PathSample.outAt θ ω dep r ((k + 1) * Bs) - PathSample.requestAt θ ω dep r k at hsub
    have hpos : 0 < Real.exp (-maxClockLogRate)
        * ((((k + 1) * Bs : ℕ) : ℝ) / dep.rate
          - (((k * Bs : ℕ) : ℝ) / dep.rate - dep.speakerLead r)) :=
      mul_pos (Real.exp_pos _) (sub_pos.mpr hlt)
    linarith
  have hc01 : capIdx0 dep r p b ≤ capIdx1 dep r p b := by
    unfold capIdx0 capIdx1
    have hle : Nat.find (exists_cap_ge dep p (PathSample.requestAt θ ω dep r b - zToR dCapZ))
        ≤ Nat.find (exists_cap_ge dep p (PathSample.outAt θ ω dep r ((b + 1) * Bs))) := by
      refine Nat.find_min' _ ?_
      have hspec := Nat.find_spec (exists_cap_ge dep p (PathSample.outAt θ ω dep r ((b + 1) * Bs)))
      have hdc : (0 : ℝ) ≤ zToR dCapZ := by unfold zToR dCapZ zScale; norm_num
      linarith [hreq_lt_out b]
    omega
  have hc1_mono : capIdx1 dep r p b ≤ capIdx1 dep r p (20 * m + 19) := by
    unfold capIdx1
    have hle : Nat.find (exists_cap_ge dep p (PathSample.outAt θ ω dep r ((b + 1) * Bs)))
        ≤ Nat.find (exists_cap_ge dep p
            (PathSample.outAt θ ω dep r ((20 * m + 19 + 1) * Bs))) := by
      refine Nat.find_min' _ ?_
      have hspec := Nat.find_spec (exists_cap_ge dep p
        (PathSample.outAt θ ω dep r ((20 * m + 19 + 1) * Bs)))
      have hout := (PathSample.outAt_strictMono θ ω hreg dep r).monotone
        (Nat.mul_le_mul_right Bs (by omega : b + 1 ≤ 20 * m + 19 + 1))
      linarith
    omega
  have hc1_ub : ∀ c, PathSample.captureAt θ ω dep ((c + 1) * Bc - 1)
      < PathSample.outAt θ ω dep r ((b + 1) * Bs) → c ≤ capIdx1 dep r p b := fun c hc => by
    have hlt : c < Nat.find (exists_cap_ge dep p (PathSample.outAt θ ω dep r ((b + 1) * Bs))) := by
      by_contra hge; push Not at hge
      have hspec := Nat.find_spec (exists_cap_ge dep p (PathSample.outAt θ ω dep r ((b + 1) * Bs)))
      have hcm := (PathSample.captureAt_strictMono θ ω hreg dep).monotone
        (Nat.sub_le_sub_right (Nat.mul_le_mul_right Bc (Nat.add_le_add_right hge 1)) 1)
      linarith
    unfold capIdx1; omega
  have hspan : capIdx1 dep r p (20 * m + 19) ≤ capIdx0 dep r p (20 * m) + 23 := by
    by_contra hgt; push Not at hgt
    have hf1_pos : 0 < Nat.find (exists_cap_ge dep p
        (PathSample.outAt θ ω dep r ((20 * m + 19 + 1) * Bs))) := by
      unfold capIdx1 at hgt; omega
    have hc1_lt := Nat.find_min (exists_cap_ge dep p
      (PathSample.outAt θ ω dep r ((20 * m + 19 + 1) * Bs)))
      (show capIdx1 dep r p (20 * m + 19) < _ by unfold capIdx1; omega)
    push Not at hc1_lt
    have hc0_m_ge : PathSample.requestAt θ ω dep r (20 * m)
        ≤ PathSample.captureAt θ ω dep ((capIdx0 dep r p (20 * m) + 2) * Bc - 1) + zToR dCapZ := by
      have hspec := Nat.find_spec (exists_cap_ge dep p
        (PathSample.requestAt θ ω dep r (20 * m) - zToR dCapZ))
      have heq : Nat.find (exists_cap_ge dep p
          (PathSample.requestAt θ ω dep r (20 * m) - zToR dCapZ)) + 1
          = capIdx0 dep r p (20 * m) + 2 := by unfold capIdx0; omega
      rw [heq] at hspec; linarith
    have hout_sub : PathSample.outAt θ ω dep r ((20 * m + 19 + 1) * Bs)
        - PathSample.requestAt θ ω dep r (20 * m) ≤ Real.exp maxClockLogRate * (20 * (7 / 2000)
          + 1 / 400) := by
      have hle : ((20 * m * Bs : ℕ) : ℝ) / dep.rate - dep.speakerLead r
          ≤ (((20 * m + 19 + 1) * Bs : ℕ) : ℝ) / dep.rate := by
        have : ((20 * m * Bs : ℕ) : ℝ) ≤ (((20 * m + 19 + 1) * Bs : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_right Bs (by omega)
        linarith [div_le_div_of_nonneg_right this dep.rate_pos.le, dep.speakerLead_pos r]
      have hsub := (devTimeOf_sub_le_ge θ ω hreg dep (some (dep.device r))
        (PathSample.devStartTime ω (dep.device r)) hle).2
      have harg : (((20 * m + 19 + 1) * Bs : ℕ) : ℝ) / dep.rate
          - (((20 * m * Bs : ℕ) : ℝ) / dep.rate - dep.speakerLead r)
          ≤ 20 * (7 / 2000) + 1 / 400 := by
        have heq : (((20 * m + 19 + 1) * Bs : ℕ) : ℝ) / dep.rate
            - ((20 * m * Bs : ℕ) : ℝ) / dep.rate = 20 * ((Bs : ℝ) / dep.rate) := by
          push_cast; ring
        linarith [hC.houtDur_hi r, hC.hlead_hi r]
      exact hsub.trans (mul_le_mul_of_nonneg_left harg (Real.exp_pos _).le)
    have hstep := dMin_le_cap_step hC p (c₁ := capIdx0 dep r p (20 * m) + 1)
      (c₂ := capIdx1 dep r p (20 * m + 19)) (by omega)
    have h23 : (23 : ℝ) ≤ ((capIdx1 dep r p (20 * m + 19)
        - (capIdx0 dep r p (20 * m) + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 23 ≤ _)
    have hdMin : zToR dMinZ = 329834 / 100000000 := by
      rw [certChecks.2.2.2.2.2.1]; unfold zToR zScale; norm_num
    have hek' : Real.exp maxClockLogRate ≤ 100050039 / 100000000 := by
      simpa [zToR, zScale, certChecks.2.2.2.1] using hek
    have hdc : zToR dCapZ = 2 / 1000 := by unfold zToR dCapZ zScale; norm_num
    nlinarith [Real.exp_pos maxClockLogRate]
  refine ⟨by unfold mStart at hm; omega, hc0_lo, hc0_mono, hc01, hc1_mono, hspan,
    hc0_lt, hc0_ge, hc1_ub⟩

def accBlocksOf (D : ℝ) (tcb : ℕ → ℝ) (b : ℕ) : List ℕ :=
  let ring := deviceRing 262 tcb (fun _ => 0) b
  ((ring.drop (ring.length - 131)).map Prod.fst).filter
    (pauseGateAccepts 131 (gateTol physRateBound 131 D) D (ringValue D Prod.fst ring))

private theorem accBlocksOf_eq_any_rep (D : ℝ) (tcb rep : ℕ → ℝ) (b : ℕ) :
    let ring := deviceRing 262 tcb rep b
    ((ring.drop (ring.length - 131)).map Prod.fst).filter
      (pauseGateAccepts 131 (gateTol physRateBound 131 D) D (ringValue D Prod.fst ring))
      = accBlocksOf D tcb b := by
  intro ring; unfold accBlocksOf
  have hfst : (ring.drop (ring.length - 131)).map Prod.fst
      = ((deviceRing 262 tcb (fun _ => 0) b).drop
          ((deviceRing 262 tcb (fun _ => 0) b).length - 131)).map Prod.fst := by
    simp [ring, deviceRing, ← List.map_drop, List.map_map, Function.comp_def]
  have hrv : ringValue D Prod.fst ring
      = ringValue D Prod.fst (deviceRing 262 tcb (fun _ => 0) b) := by
    funext j; unfold ringValue ring deviceRing
    rw [List.find?_map, List.find?_map]
    have hcomp : (fun e : ℕ × ℝ × ℝ => decide (e.1 = j)) ∘ (fun i => (i, tcb i, rep i))
        = (fun i => decide (i = j)) := rfl
    have hcomp0 : (fun e : ℕ × ℝ × ℝ => decide (e.1 = j)) ∘ (fun i => (i, tcb i, 0))
        = (fun i => decide (i = j)) := rfl
    rw [hcomp, hcomp0]
    cases (lastBlocks 262 b).find? (fun i => decide (i = j)) with
    | some a => simp
    | none =>
        simp only [Option.map_none, List.head?_map]
        cases (lastBlocks 262 b).head? <;> rfl
  rw [hfst, hrv]

def hNAt (dep : Deployment H R) (r : Fin R) (p : UnifiedSpace H R) (b : ℕ) : ℕ :=
  Nat.find (exists_handed_gt dep r p b)

def bRefAt (dep : Deployment H R) (r : Fin R) (p : UnifiedSpace H R) (b : ℕ) : ℕ :=
  ((List.range (hNAt dep r p b)).filter fun c => (unifiedWorld dep p).source.kept c).getLast?.getD 0

def NoXrun (dep : Deployment H R) (r : Fin R) (p : UnifiedSpace H R) (b : ℕ) : Prop :=
  spkFifo dep r p b ≤ zToR dCbSpkZ ∧ spkBl dep r p b = 0

def CapFrontier (dep : Deployment H R) (r : Fin R) (p : UnifiedSpace H R) (b : ℕ) : Prop :=
  capFifo dep p (capIdx0 dep r p b) ≤ zToR dCapZ ∧ capBl dep p (capIdx0 dep r p b) = 0

def CapWinIntact (dep : Deployment H R) (r : Fin R) (p : UnifiedSpace H R) (m : ℕ) : Prop :=
  ∀ c ∈ Finset.Icc (capIdx0 dep r p (20 * m) - 3400) (capIdx0 dep r p (20 * m) + 23),
    (unifiedWorld dep p).source.kept c = true

def SpkWinOk (dep : Deployment H R) (r : Fin R) (p : UnifiedSpace H R) (m : ℕ) : Prop :=
  ((Finset.Icc (20 * m - 130) (20 * m + 19)).filter fun j =>
      zToR d1Z < spkFifo dep r p j ∨ 0 < spkBl dep r p j).card < 95
    ∧ ((Finset.Icc (20 * m - 261) (20 * m + 19)).filter fun i =>
        zToR d2Z < spkFifo dep r p i ∨ 0 < spkBl dep r p i).card < 132

def CapWinOk (dep : Deployment H R) (r : Fin R) (p : UnifiedSpace H R) (m : ℕ) : Prop :=
  let c0 := capIdx0 dep r p (20 * m)
  ((Finset.Icc (c0 - 133) (c0 + 23)).filter fun j =>
      zToR d1Z < capFifo dep p j ∨ 0 < capBl dep p j).card < 95
    ∧ ((Finset.Icc (c0 - 264) (c0 + 23)).filter fun i =>
        zToR d2Z < capFifo dep p i ∨ 0 < capBl dep p i).card < 132

def PbOk (dep : Deployment H R) (r : Fin R) (p : UnifiedSpace H R) (m : ℕ) : Prop :=
  let θ := extractHyper p.1; let ω := extractDyn p.2
  let c0 := capIdx0 dep r p (20 * m)
  (∀ j ∈ Finset.Icc (20 * m - 130) (20 * m + 19),
      let t0 := PathSample.outAt θ ω dep r (j * dep.devBlockSize (some (dep.device r)))
      let rm := PathSample.hostRegime θ dep.sender t0
      (3 / 5) * PathSample.xiOs θ dep.sender
        + (2 / 5) * θ (.devRegimeParam (some (dep.device r)) 6 rm) ≤ 231 / 100
      ∧ GenerativeWorld.backlog (PathSample.devBiasEp θ ω dep (some (dep.device r))) t0 = 0)
    ∧ (∀ j ∈ Finset.Icc (c0 - 133) (c0 + 23),
        let t0 := PathSample.captureAt θ ω dep (j * dep.devBlockSize none)
        let rm := PathSample.hostRegime θ dep.sender t0
        (3 / 5) * PathSample.xiOs θ dep.sender
          + (2 / 5) * θ (.devRegimeParam none 6 rm) ≤ 231 / 100
        ∧ GenerativeWorld.backlog (PathSample.devBiasEp θ ω dep none) t0 = 0)

def TgtOk (dep : Deployment H R) (r : Fin R) (p : UnifiedSpace H R) (m : ℕ) : Prop :=
  let θ := extractHyper p.1; let ω := extractDyn p.2
  let c0 := capIdx0 dep r p (20 * m)
  let qCap := PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (θ (.devQuantStepG none))
  let qSpk := PathSample.logNorm (Real.log (1 / 2000)) (1 / 2)
    (θ (.devQuantStepG (some (dep.device r))))
  max (θ (.devQuantStepG none)) (θ (.devQuantStepG (some (dep.device r)))) ≤ 4
    ∧ ∀ c ∈ Finset.Icc (c0 - 3) (c0 + 23),
        let tc := PathSample.captureAt θ ω dep (c * dep.devBlockSize none)
        zToR lBaseZ + (qCap + qSpk) / 2 ≤ PathSample.targetLatencyAt θ tc
          ∧ PathSample.targetLatencyAt θ tc ≤ 475 / 1000

def SpkSwOk (dep : Deployment H R) (r : Fin R) (p : UnifiedSpace H R) (m : ℕ) : Prop :=
  spkFifo dep r p (20 * m + 19) ≤ zToR (dMinZ + dCbSpkZ) ∧ spkBl dep r p (20 * m + 19) = 0

def SuperSafe (dep : Deployment H R) (r : Fin R) (p : UnifiedSpace H R) (m : ℕ) : Prop :=
  SpkWinOk dep r p m ∧ CapWinOk dep r p m ∧ PbOk dep r p m ∧ TgtOk dep r p m ∧ SpkSwOk dep r p m

def devGpErrAt (θ : HyperPaths H R) (ω : DynPaths H R) (dep : Deployment H R)
    (x : Option (Fin R)) (t : Time) : ℝ :=
  let h := PathSample.devHost dep x; let m := PathSample.hostRegime θ h t
  let repStd := PathSample.logNorm (Real.log (1 / 10000)) (2 / 5) (θ (.devRegimeParam x 2 m))
  let repVol := sigmoid (-1 / 2 + (1 / 2) * θ (.devRegimeParam x 3 m))
  let repTime := PathSample.logNorm (Real.log 2) (3 / 5) (θ (.devReportTimeG x))
  repStd * Real.exp (repVol * Real.tanh (PathSample.devGP θ x 1 t))
    * ω (.devReportGP x) (t / repTime)

def devOutProbAt (θ : HyperPaths H R) (dep : Deployment H R) (x : Option (Fin R))
    (t : Time) : ℝ :=
  let h := PathSample.devHost dep x
  let m := PathSample.hostRegime θ h t
  (1 / 2) * sigmoid ((-5 + (2 / 5) * PathSample.xiOs θ h
    + (3 / 10) * θ (.devRegimeParam x 4 m))
    + (1 / 2) * Real.tanh (PathSample.devGP θ x 2 t))

def DevBlockOk (dep : Deployment H R) (p : UnifiedSpace H R) (x : Option (Fin R))
    (gpLo gpHi : ℝ) (tNom : ℕ → Time) (acc : List ℕ) : Prop :=
  36 ≤ acc.length →
    let θ := extractHyper p.1; let ω := extractDyn p.2
    36 * (acc.filter fun j => decide (ω (.devOutU x j) < devOutProbAt θ dep x (tNom j))).length
        < 14 * acc.length
      ∧ 9 * (acc.filter fun j => decide (devGpErrAt θ ω dep x (tNom j) < -gpLo
          ∨ gpHi < devGpErrAt θ ω dep x (tNom j))).length < acc.length

def BlockSafe (dep : Deployment H R) (r : Fin R) (p : UnifiedSpace H R) (b : ℕ) : Prop :=
  let w := unifiedWorld dep p; let θ := extractHyper p.1; let ω := extractDyn p.2
  let Ds := (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
  let Dc := (dep.devBlockSize none : ℝ) / dep.rate
  DevBlockOk dep p (some (dep.device r)) (9 / 1000) (zToR epsGpZ)
      (fun j => PathSample.outAt θ ω dep r (j * dep.devBlockSize (some (dep.device r))))
      (accBlocksOf Ds (fun j => (w.clock dep.sender).read ((w.speaker r).asked j)) b)
    ∧ (bRefAt dep r p b ∈ Finset.Icc (capIdx0 dep r p (20 * (b / 20)) - 3)
          (capIdx0 dep r p (20 * (b / 20)) + 23) →
        DevBlockOk dep p none (zToR epsGpZ) (9 / 1000)
          (fun j => PathSample.captureAt θ ω dep (j * dep.devBlockSize none))
          (accBlocksOf Dc (fun j => (w.clock dep.sender).read (w.source.handed j))
            (bRefAt dep r p b)))

def SafeTarget (dep : Deployment H R) (r : Fin R) (p : UnifiedSpace H R) (b : ℕ) : Prop :=
  SuperSafe dep r p (b / 20) ∧ BlockSafe dep r p b

def GoodBlock (dep : Deployment H R) (r : Fin R) (p : UnifiedSpace H R) (b : ℕ) : Prop :=
  NoXrun dep r p b ∧ CapFrontier dep r p b ∧ CapWinIntact dep r p (b / 20) ∧ SafeTarget dep r p b

omit [DecidableEq H] in
private theorem devBlockOk_filter_good {dep : Deployment H R} {lookahead : ℕ+} {u : ℝ}
    (hC : LocalPlayContract dep lookahead u) (r : Fin R) (p : UnifiedSpace H R)
    (x : Option (Fin R)) (tStart shift : Time) {b wLo wHi : ℕ} {D : ℝ}
    (hD : D = (dep.devBlockSize x : ℝ) / dep.rate)
    (hDlo : 33 / 10000 ≤ D) (hDhi : D ≤ 7 / 2000) (hb261 : 261 ≤ b)
    (hClk : ClkOk dep r p) (hx : x = some (dep.device r) ∨ x = none)
    (hwLo : wLo ≤ b - 130) (hwHi : b ≤ wHi)
    (tcb rep : ℕ → ℝ) (fifo bl : ℕ → ℝ) (hfifo0 : ∀ i, 0 ≤ fifo i) (hbl0 : ∀ i, 0 ≤ bl i)
    (hwin1 : ((Finset.Icc wLo wHi).filter fun j => zToR d1Z < fifo j ∨ 0 < bl j).card < 95)
    (hwin2 : ((Finset.Icc (wLo - 131) wHi).filter
      fun i => zToR d2Z < fifo i ∨ 0 < bl i).card < 132)
    (hPb : ∀ j ∈ Finset.Icc wLo wHi,
      let t0 := PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x tStart
        ((j : ℝ) * D)
      (3 / 5) * PathSample.xiOs (extractHyper p.1) dep.sender
        + (2 / 5) * (extractHyper p.1) (.devRegimeParam x 6
            (PathSample.hostRegime (extractHyper p.1) dep.sender t0)) ≤ 231 / 100
      ∧ GenerativeWorld.backlog
          (PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x) t0 = 0)
    (htcb : ∀ i, tcb i = PathSample.hostReading (extractHyper p.1) (extractDyn p.2) dep.sender
      (PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x tStart
        ((i : ℝ) * D + shift) + fifo i + bl i))
    (hbl_def : ∀ i, bl i = GenerativeWorld.backlog
      (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) dep.sender)
      (PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x tStart
        ((i : ℝ) * D + shift) + fifo i))
    (hrep : ∀ j, rep j = PathSample.hostReading (extractHyper p.1) (extractDyn p.2) dep.sender
      (PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x tStart ((j : ℝ) * D))
      + PathSample.devTotalReportErr (extractHyper p.1) (extractDyn p.2) dep x j
          (PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x tStart ((j : ℝ) * D))
          (PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x tStart
            ((j : ℝ) * D + shift) + fifo j))
    (gpLo gpHi refOff : ℝ)
    (hshift_le : |shift| ≤ 7 / 2000)
    (hshift_ref : |shift + refOff| ≤ 1 / 44100)
    (hgpLo : 15 / 10000 ≤ gpLo ∧ gpLo ≤ 9 / 1000)
    (hgpHi : 15 / 10000 ≤ gpHi ∧ gpHi ≤ 9 / 1000)
    (hDevOk : DevBlockOk dep p x gpLo gpHi (fun j => PathSample.devTimeOf (extractHyper p.1)
      (extractDyn p.2) dep x tStart ((j : ℝ) * D)) (accBlocksOf D tcb b)) :
    let qS := PathSample.logNorm (Real.log (1 / 2000)) (1 / 2)
      ((extractHyper p.1) (.devQuantStepG x))
    let ε_lo := gpLo + qS / 2 + zToR epsPbZ
    let ε_hi := gpHi + qS / 2 + zToR epsPbZ
    let safeRep : ℕ → ℝ := fun j => devSafeReport (devBiasTol D refOff) refOff (tcb j) (rep j)
    let ring := deviceRing 262 tcb safeRep b
    let tol := gateTol physRateBound 131 D
    ∀ (stride : ℕ) (slow : List (ℕ × ℝ)) (idx : ℕ),
      b * dep.devBlockSize x ≤ idx → idx ≤ (b + 1) * dep.devBlockSize x →
      ∃ e, (deviceFilterWithSlow 131 stride tol D ring slow).1 = some e
        ∧ PathSample.hostReading (extractHyper p.1) (extractDyn p.2) dep.sender
              (PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x tStart
                ((idx : ℝ) / dep.rate)) - (ε_lo + zToR epsLinZ) ≤ e.readAt dep.rate D idx
        ∧ e.readAt dep.rate D idx
            ≤ PathSample.hostReading (extractHyper p.1) (extractDyn p.2) dep.sender
              (PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x tStart
                ((idx : ℝ) / dep.rate)) + (ε_hi + zToR epsLinZ) := by
  intro qS ε_lo ε_hi safeRep ring tol stride slow idx hidx1 hidx2
  set θ := extractHyper p.1; set ω := extractDyn p.2; have hreg := extractRegular p.1 p.2
  have hdevH : PathSample.devHost dep x = dep.sender := local_host_eq_sender hC _
  have hclk_h : ∀ t, |PathSample.hostLogRateAt θ ω (PathSample.devHost dep x) t| ≤ 165 / 1000000 :=
    fun t => by rw [hdevH]; exact (hClk t).1
  have hclk_d : ∀ t, |PathSample.devLogRateAt θ ω dep x t| ≤ 165 / 1000000 := fun t => by
    rcases hx with rfl | rfl; exact (hClk t).2.2; exact (hClk t).2.1
  set acc := ((ring.drop (ring.length - 131)).map Prod.fst).filter
    (pauseGateAccepts 131 tol D (ringValue D Prod.fst ring))
  have hdrop : (ring.drop (ring.length - 131)).map Prod.fst = List.range' (b - 130) 131 := by
    have hlen : ring.length = 262 := by
      dsimp only [ring]; unfold deviceRing lastBlocks
      rw [List.length_map, List.length_range']; omega
    rw [hlen]; dsimp only [ring]; unfold deviceRing lastBlocks
    rw [← List.map_drop, List.drop_range', List.map_map]
    simp only [Function.comp_def, List.map_id']
    rw [show b + 1 - 262 + (262 - 131) = b - 130 by omega,
      show b + 1 - (b + 1 - 262) - (262 - 131) = 131 by omega]
  have htcb_f : tcb = fun (i : ℕ) => PathSample.hostReading θ ω (PathSample.devHost dep x)
      (PathSample.devTimeOf θ ω dep x tStart ((i : ℝ) * D + shift) + fifo i + bl i) :=
    funext fun i => by rw [hdevH]; exact htcb i
  have hacc36 : 36 ≤ acc.length := by
    have hbad_lt : ((Finset.Icc (b - 130) b).filter
        fun j => zToR d1Z < fifo j ∨ 0 < bl j).card < 95 :=
      lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.Icc_subset_Icc hwLo hwHi))) hwin1
    have hcard_ok : 36 ≤ ((Finset.Icc (b - 130) b).filter
        fun j => ¬ (zToR d1Z < fifo j ∨ 0 < bl j)).card := by
      have htot : (Finset.Icc (b - 130) b).card = 131 := by rw [Nat.card_Icc]; omega
      have hpart := Finset.card_filter_add_card_filter_not
        (s := Finset.Icc (b - 130) b) (p := fun j => zToR d1Z < fifo j ∨ 0 < bl j)
      omega
    have hsub : ((Finset.Icc (b - 130) b).filter fun j => ¬ (zToR d1Z < fifo j ∨ 0 < bl j))
        ⊆ acc.toFinset := by
      intro j hj; simp only [Finset.mem_filter, Finset.mem_Icc] at hj; push Not at hj
      dsimp only [acc]; rw [hdrop]
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range'_1]
      refine ⟨⟨hj.1.1, by omega⟩, ?_⟩
      rw [show ring = deviceRing 262 tcb safeRep b from rfl, htcb_f]
      exact pauseGateAccepts_of_clean θ ω hreg dep x tStart shift hDlo hb261 hj.1 hclk_h hclk_d
        fifo bl hfifo0 hbl0 hj.2.1 (le_antisymm hj.2.2 (hbl0 j)) safeRep
    exact hcard_ok.trans ((Finset.card_le_card hsub).trans (List.toFinset_card_le _))
  have hacc_eq : acc = accBlocksOf D tcb b := accBlocksOf_eq_any_rep D tcb safeRep b
  have hfbl_acc : ∀ j ∈ acc, fifo j + bl j ≤ 8841 / 1000000 := fun j hj => by
    have hj_b : b - 130 ≤ j ∧ j ≤ b := by
      have := (List.mem_filter.mp hj).1; rw [hdrop, List.mem_range'_1] at this; omega
    have hpg := (List.mem_filter.mp hj).2
    have hanc : ∃ i₀ ∈ Finset.Icc (j - 131) j, ¬ (zToR d2Z < fifo i₀ ∨ 0 < bl i₀) := by
      by_contra hall; push Not at hall
      have hsub : Finset.Icc (j - 131) j ⊆ (Finset.Icc (wLo - 131) wHi).filter
          (fun i => zToR d2Z < fifo i ∨ 0 < bl i) := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.Icc_subset_Icc (by omega) (by omega) hi, hall i hi⟩
      have hlt := lt_of_le_of_lt (Finset.card_le_card hsub) hwin2
      rw [Nat.card_Icc] at hlt; omega
    obtain ⟨i₀, hi₀, hi₀_ok⟩ := hanc; push Not at hi₀_ok
    rw [show ring = deviceRing 262 tcb safeRep b from rfl, htcb_f] at hpg
    exact backlog_le_of_pauseGateAccepts θ ω hreg dep x tStart shift (by linarith) hDhi hb261
      hj_b (Finset.mem_Icc.mp hi₀) hclk_h hclk_d fifo bl hfifo0 hbl0 hi₀_ok.1
      (le_antisymm hi₀_ok.2 (hbl0 i₀)) safeRep hpg
  set tNom : ℕ → Time := fun j => PathSample.devTimeOf θ ω dep x tStart ((j : ℝ) * D)
  let good (j : ℕ) : Bool := decide (
    PathSample.hostReading θ ω (PathSample.devHost dep x) (tNom j) - ε_lo ≤ safeRep j
    ∧ safeRep j ≤ PathSample.hostReading θ ω (PathSample.devHost dep x) (tNom j) + ε_hi)
  have hmaj : acc.length / 2 < (acc.filter good).length := by
    rw [hacc_eq]
    set pO : ℕ → Bool := fun j => decide (extractDyn p.2 (.devOutU x j)
      < devOutProbAt (extractHyper p.1) dep x (tNom j))
    set pG : ℕ → Bool := fun j => decide (devGpErrAt (extractHyper p.1) (extractDyn p.2) dep x
      (tNom j) < -gpLo ∨ gpHi < devGpErrAt (extractHyper p.1) (extractDyn p.2) dep x (tNom j))
    have hsplit : ∀ l : List ℕ, (∀ j ∈ l, pO j = false → pG j = false → good j = true) →
        l.length ≤ (l.filter good).length + (l.filter pO).length + (l.filter pG).length := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a xs ih =>
          intro h; have hih := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
          simp only [List.length_cons, List.filter_cons]
          cases ho : pO a <;> cases hg : pG a
          · rw [h a List.mem_cons_self ho hg]; simp; omega
          · cases good a <;> simp <;> omega
          · cases good a <;> simp <;> omega
          · cases good a <;> simp <;> omega
    have hgood_of : ∀ j ∈ accBlocksOf D tcb b, pO j = false → pG j = false → good j = true := by
      intro j hj hnoO hnoG
      have hj_acc : j ∈ acc := by rw [hacc_eq]; exact hj
      have hj_b : b - 130 ≤ j ∧ j ≤ b := by
        have := (List.mem_filter.mp hj_acc).1; rw [hdrop, List.mem_range'_1] at this; omega
      have hfbl_j := hfbl_acc j hj_acc
      have hbl_j : bl j ≤ 8841 / 1000000 := by linarith [hfifo0 j]
      have hnoO' : ¬ (ω (.devOutU x j) < devOutProbAt θ dep x (tNom j)) := by simpa [pO] using hnoO
      have hnoG' : -gpLo ≤ devGpErrAt θ ω dep x (tNom j)
          ∧ devGpErrAt θ ω dep x (tNom j) ≤ gpHi := by
        have := decide_eq_false_iff_not.mp hnoG; push Not at this; exact this
      have hpb_j : |PathSample.logNorm (Real.log (1 / 200) + (3 / 5) * PathSample.xiOs θ dep.sender)
            (2 / 5) (θ (.devRegimeParam x 6 (PathSample.hostRegime θ dep.sender (tNom j))))
            * Real.tanh (θ (.devRegimeParam x 7 (PathSample.hostRegime θ dep.sender (tNom j))))
            * bl j| ≤ zToR epsPbZ := by
        have hln : PathSample.logNorm (Real.log (1 / 200) + (3 / 5) * PathSample.xiOs θ dep.sender)
            (2 / 5) (θ (.devRegimeParam x 6 (PathSample.hostRegime θ dep.sender (tNom j))))
            ≤ (1 / 200) * Real.exp (231 / 100) := by
          unfold PathSample.logNorm
          rw [show Real.log (1 / 200) + (3 / 5) * PathSample.xiOs θ dep.sender
            + (2 / 5) * θ (.devRegimeParam x 6 (PathSample.hostRegime θ dep.sender (tNom j)))
            = Real.log (1 / 200) + ((3 / 5) * PathSample.xiOs θ dep.sender
              + (2 / 5) * θ (.devRegimeParam x 6 (PathSample.hostRegime θ dep.sender (tNom j))))
            by ring, Real.exp_add, Real.exp_log (by norm_num)]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (hPb j (Finset.mem_Icc.mpr ⟨hwLo.trans hj_b.1, hj_b.2.trans hwHi⟩)).1) (by norm_num)
        have he231 : Real.exp (231 / 100 : ℝ) ≤ 1015 / 100 := by
          have h1 := zExpHi_ge (x := 231 * (zScale / 100)) (by unfold zScale; decide)
          have h2 : zExpHi (231 * (zScale / 100)) ≤ 1015000000 := by decide +kernel
          rw [show zToR (231 * (zScale / 100)) = 231 / 100 by unfold zToR zScale; norm_num] at h1
          have h3 : zToR (zExpHi (231 * (zScale / 100))) ≤ 1015 / 100 := by
            unfold zToR zScale; have : (zExpHi (231 * (100000000 / 100)) : ℝ) ≤ 1015000000 := by
              exact_mod_cast h2
            linarith
          linarith
        have hth : |Real.tanh (θ (.devRegimeParam x 7
            (PathSample.hostRegime θ dep.sender (tNom j))))| ≤ 1 := by
          rw [abs_le]; exact ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩
        have hln0 := PathSample.logNorm_pos
          (Real.log (1 / 200) + (3 / 5) * PathSample.xiOs θ dep.sender) (2 / 5)
          (θ (.devRegimeParam x 6 (PathSample.hostRegime θ dep.sender (tNom j))))
        rw [abs_mul, abs_mul, abs_of_nonneg hln0.le, abs_of_nonneg (hbl0 j)]
        have hln_hi : PathSample.logNorm
            (Real.log (1 / 200) + (3 / 5) * PathSample.xiOs θ dep.sender)
            (2 / 5) (θ (.devRegimeParam x 6 (PathSample.hostRegime θ dep.sender (tNom j))))
            ≤ (1 / 200) * (1015 / 100) :=
          hln.trans (mul_le_mul_of_nonneg_left he231 (by norm_num))
        have h1 : PathSample.logNorm
            (Real.log (1 / 200) + (3 / 5) * PathSample.xiOs θ dep.sender)
            (2 / 5) (θ (.devRegimeParam x 6 (PathSample.hostRegime θ dep.sender (tNom j))))
            * |Real.tanh (θ (.devRegimeParam x 7 (PathSample.hostRegime θ dep.sender (tNom j))))|
            * bl j ≤ ((1 / 200) * (1015 / 100 : ℝ)) * 1 * (8841 / 1000000) :=
          mul_le_mul (mul_le_mul hln_hi hth (abs_nonneg _) (by norm_num))
            hbl_j (hbl0 j) (by norm_num)
        have hep : zToR epsPbZ = 45 / 100000 := by unfold zToR epsPbZ zScale; norm_num
        linarith
      have hq_j : |qS * (Int.fract (tNom j / qS + ω (.devQuantU x 0)) - 1 / 2)| ≤ qS / 2 := by
        rw [abs_mul, abs_of_nonneg (PathSample.logNorm_pos _ _ _).le,
          show qS / 2 = qS * (1 / 2) by ring]
        have h1 : |Int.fract (tNom j / qS + ω (.devQuantU x 0)) - 1 / 2| ≤ 1 / 2 :=
          abs_le.mpr ⟨by linarith [Int.fract_nonneg (tNom j / qS + ω (.devQuantU x 0))],
            by linarith [Int.fract_lt_one (tNom j / qS + ω (.devQuantU x 0))]⟩
        exact mul_le_mul_of_nonneg_left h1 (PathSample.logNorm_pos _ _ _).le
      have hrep_raw : PathSample.hostReading θ ω dep.sender (tNom j) - ε_lo ≤ rep j
          ∧ rep j ≤ PathSample.hostReading θ ω dep.sender (tNom j) + ε_hi := by
        rw [hrep j]
        have herr_eq : PathSample.devTotalReportErr θ ω dep x j (tNom j)
              (PathSample.devTimeOf θ ω dep x tStart ((j : ℝ) * D + shift) + fifo j)
            = devGpErrAt θ ω dep x (tNom j)
              + qS * (Int.fract (tNom j / qS + ω (.devQuantU x 0)) - 1 / 2)
              + PathSample.logNorm (Real.log (1 / 200) + (3 / 5) * PathSample.xiOs θ dep.sender)
                  (2 / 5) (θ (.devRegimeParam x 6 (PathSample.hostRegime θ dep.sender (tNom j))))
                  * Real.tanh (θ (.devRegimeParam x 7
                      (PathSample.hostRegime θ dep.sender (tNom j))))
                  * bl j := by
          unfold PathSample.devTotalReportErr; dsimp only [devGpErrAt, qS]
          have hout0 : (if ω (.devOutU x j) < (1 / 2) * sigmoid ((-5 + (2 / 5)
                * PathSample.xiOs θ (PathSample.devHost dep x)
                + (3 / 10) * θ (.devRegimeParam
                x 4 (PathSample.hostRegime θ (PathSample.devHost dep x) (tNom j))))
                + (1 / 2) * Real.tanh (PathSample.devGP θ x 2 (tNom j)))
              then PathSample.logNorm (Real.log 1) (3 / 5) (θ (.devRegimeParam x 5
                (PathSample.hostRegime θ (PathSample.devHost dep x) (tNom j))))
                * ω (.devOutJumpG x j) else 0) = 0 := ite_eq_right (fun h => absurd h hnoO')
          have hbias0 : PathSample.devBiasStep θ ω dep x (tNom j) = 0 := by
            have h0 : GenerativeWorld.backlog (PathSample.devBiasEp θ ω dep x) (tNom j) = 0 :=
              (hPb j (Finset.mem_Icc.mpr ⟨hwLo.trans hj_b.1, hj_b.2.trans hwHi⟩)).2
            unfold PathSample.devBiasStep
            exact ite_eq_right (by rw [h0]; exact lt_irrefl 0)
          rw [hout0, add_zero, hbias0, add_zero, hdevH, hbl_def j]
        rw [herr_eq]
        have hq1 := abs_le.mp hq_j; have hp1 := abs_le.mp hpb_j
        exact ⟨by dsimp only [ε_lo]; linarith, by dsimp only [ε_hi]; linarith⟩
      have hanc_bds :
          PathSample.hostReading θ ω dep.sender (tNom j) - 1 / 10000 ≤ tcb j + refOff
          ∧ tcb j + refOff ≤ PathSample.hostReading θ ω dep.sender (tNom j) + 89 / 10000 := by
        set t1 := PathSample.devTimeOf θ ω dep x tStart ((j : ℝ) * D + shift)
        have hch := PathSample.continuous_hostLogRateAt θ ω hreg dep.sender
        have hbh := PathSample.abs_hostLogRateAt_le θ ω dep.sender
        have hfbl_nn : 0 ≤ fifo j + bl j := add_nonneg (hfifo0 j) (hbl0 j)
        have hca := StreamingWorld.clockAdvance_sub_bounds hch hbh
          (show t1 ≤ t1 + fifo j + bl j by linarith)
        have htcb_lo : PathSample.hostReading θ ω dep.sender t1 ≤ tcb j := by
          rw [htcb j]; unfold PathSample.hostReading
          have : 0 ≤ Real.exp (-maxClockLogRate) * (fifo j + bl j) :=
            mul_nonneg (Real.exp_pos _).le hfbl_nn
          linarith [hca.1]
        have htcb_hi : tcb j ≤ PathSample.hostReading θ ω dep.sender t1
            + Real.exp maxClockLogRate * (8841 / 1000000) := by
          rw [htcb j]; unfold PathSample.hostReading
          have : Real.exp maxClockLogRate * (fifo j + bl j)
              ≤ Real.exp maxClockLogRate * (8841 / 1000000) :=
            mul_le_mul_of_nonneg_left hfbl_j (Real.exp_pos _).le
          linarith [hca.2]
        have hclk := abs_hostReading_devTime_sub_le θ ω hreg dep x tStart hclk_h hclk_d
          ((j : ℝ) * D) ((j : ℝ) * D + shift)
        rw [hdevH, show (j : ℝ) * D + shift - (j : ℝ) * D = shift by ring,
          show 2 * (165 / 1000000 : ℝ) = 330 / 1000000 by norm_num] at hclk
        obtain ⟨hek, he330⟩ := exp_kappa_and_330_le
        have hek_r : Real.exp maxClockLogRate ≤ 1000501 / 1000000 := by
          dsimp only [zToR, zScale] at hek; norm_num at hek ⊢; linarith
        have he330_r : Real.exp (330 / 1000000 : ℝ) ≤ 1000331 / 1000000 := by
          dsimp only [zToR, zScale] at he330; norm_num at he330 ⊢; linarith
        have hclk_bd : |(PathSample.hostReading θ ω dep.sender t1
              - PathSample.hostReading θ ω dep.sender (tNom j)) - shift| ≤ 2 / 1000000 := by
          have h1 : (Real.exp (330 / 1000000 : ℝ) - 1) * |shift|
              ≤ (331 / 1000000) * (7 / 2000) :=
            mul_le_mul (by linarith) hshift_le (abs_nonneg _) (by norm_num)
          exact hclk.trans (by linarith)
        have hcb := abs_le.mp hclk_bd
        have hsr := abs_le.mp hshift_ref
        exact ⟨by linarith, by linarith⟩
      simp only [good, decide_eq_true_eq, hdevH]
      dsimp only [safeRep]; unfold devSafeReport
      dsimp only
      split_ifs with hsafe
      · exact hrep_raw
      · have hbt : (1 / 100 : ℝ) ≤ devBiasTol D refOff := le_max_left _ _
        have hlt : (1 / 32 : ℝ) ≤ max (1 / 32) (devBiasTol D refOff) := le_max_left _ _
        have hqpos := PathSample.logNorm_pos (Real.log (1 / 2000)) (1 / 2)
          (θ (.devQuantStepG x))
        have hep : zToR epsPbZ = 45 / 100000 := by unfold zToR epsPbZ zScale; norm_num
        refine ⟨by dsimp only [ε_lo]; linarith [hanc_bds.1, hgpLo.1, hqpos], ?_⟩
        rw [not_and_or, not_le, not_le] at hsafe
        rcases hsafe with hlt_r | hgt_r
        · dsimp only [ε_lo, ε_hi] at hrep_raw ⊢
          linarith [hrep_raw.1, hanc_bds.2, hlt, hgpLo.2, hgpHi.1]
        · dsimp only [ε_hi] at hrep_raw ⊢
          linarith [hrep_raw.2, hanc_bds.1, hanc_bds.2, hbt]
    have hsum := hsplit (accBlocksOf D tcb b) hgood_of
    have hDevOk' := hDevOk (by rw [← hacc_eq]; omega)
    have h1 : 36 * ((accBlocksOf D tcb b).filter pO).length < 14 * (accBlocksOf D tcb b).length :=
      hDevOk'.1
    have h2 : 9 * ((accBlocksOf D tcb b).filter pG).length < (accBlocksOf D tcb b).length :=
      hDevOk'.2
    omega
  have hres := deviceFilterWithSlow_readAt_bounds_of_acc θ ω hreg dep x tStart (stride := stride)
    hD hb261 hidx1 hidx2 hclk_h hclk_d tcb safeRep hDhi ring slow rfl
    (by intro h; change acc = [] at h; rw [h] at hacc36; simp at hacc36) hmaj
  rw [hdevH] at hres; exact hres

theorem local_exists_asked_step {dep : Deployment H R} {lookahead : ℕ+} {c : Weights}
    {u adaptTime : ℝ} {ermWindow : ℕ} (hC : LocalPlayContract dep lookahead u)
    (ha : 0 < adaptTime) (p : UnifiedSpace H R) (r : Fin R) (b : ℕ) :
    let w := unifiedWorld dep p; let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
    ∃ n, (σ.states w lookahead n).askedNext r = b
      ∧ earliest ((σ.states w lookahead n).toState.key w) ((σ.states w lookahead n).toState.due)
          = some (.asked r b) := by
  let _ : Fintype H := ⟨{dep.sender}, fun h => Finset.mem_singleton.mpr (local_host_eq_sender hC h)⟩
  refine exists_asked_step_of_nonZeno _ _ _ (fun T => ?_) r b
  obtain ⟨m, hm⟩ := unifiedSolution_nonZeno dep lookahead c u ha ermWindow p lookahead T
  exact ⟨m, hm.le⟩

private theorem handedNext_eq_hNAt {dep : Deployment H R} {lookahead : ℕ+} {c : Weights}
    {u adaptTime : ℝ} {ermWindow : ℕ} (p : UnifiedSpace H R) {r : Fin R} {b n : ℕ}
    (hb : (localS dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).askedNext r = b)
    (he : earliest
      ((localS dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).toState.key
        (unifiedWorld dep p))
      ((localS dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).toState.due)
      = some (.asked r b)) :
    (localS dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).handedNext
      = hNAt dep r p b := by
  set w := unifiedWorld dep p; set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  set hN := (σ.states w lookahead n).handedNext
  have hgt : (w.speaker r).asked b < w.source.handed hN := by
    obtain ⟨l₁, l₂, hdue, hlt₁⟩ := earliest_spec_first _ _ _ he
    have hhd : Due.handed hN ∈ l₁ := by
      have hhead : ((σ.states w lookahead n).toState.due).head? = some (Due.handed hN) := rfl
      cases l₁ with
      | nil => rw [hdue] at hhead; simp at hhead
      | cons a xs => rw [hdue] at hhead; simp at hhead; subst hhead; exact List.mem_cons_self
    have h1 := hlt₁ (.handed hN) hhd; simp only [State.key] at h1
    rcases h1 with h1 | ⟨_, h2⟩; exact h1; omega
  have hle_c : ∀ c < hN, w.source.handed c ≤ (w.speaker r).asked b := by
    intro c hc
    have hex : ∃ m', c < (σ.states w lookahead m').handedNext := ⟨n, hc⟩
    set m0 := Nat.find hex
    have hm0_le : m0 ≤ n := Nat.find_min' hex hc
    have hm0_gt : c < (σ.states w lookahead m0).handedNext := Nat.find_spec hex
    have hm0_pos : 0 < m0 := by
      by_contra h0; have : m0 = 0 := by omega
      rw [this] at hm0_gt; simp [CodedSolution.states, CodedState.start, State.start] at hm0_gt
    set j := m0 - 1
    have hj_prev : (σ.states w lookahead j).handedNext ≤ c :=
      not_lt.mp (Nat.find_min hex (by omega))
    have hev_j : earliest ((σ.states w lookahead j).toState.key w)
        ((σ.states w lookahead j).toState.due) = some (.handed c) := by
      have hm0_eq : m0 = j + 1 := by omega
      obtain ⟨ev, hev⟩ := earliest_exists ((σ.states w lookahead j).toState.key w)
        (σ.states w lookahead j).toState.due_ne_nil
      have hs : (σ.states w lookahead (j + 1)).handedNext
          = ((σ.states w lookahead j).step σ w lookahead).handedNext := rfl
      rw [hm0_eq, hs] at hm0_gt; unfold CodedState.step at hm0_gt; rw [hev] at hm0_gt
      rcases (σ.states w lookahead j).toState.mem_due (earliest_spec _ _ _ hev).1 with
        rfl | ⟨r', rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · have hcj : (σ.states w lookahead j).handedNext = c := by dsimp only at hm0_gt; omega
        rwa [hcj] at hev
      · dsimp only at hm0_gt; rw [(handle_counts ..).1] at hm0_gt; omega
      · dsimp only at hm0_gt; rw [List.getElem?_eq_getElem hq] at hm0_gt; dsimp only at hm0_gt
        rw [(handle_counts ..).1] at hm0_gt; dsimp only at hm0_gt; omega
      · dsimp only at hm0_gt; rw [List.getElem?_eq_getElem hq] at hm0_gt; dsimp only at hm0_gt
        rw [(handle_counts ..).1] at hm0_gt; dsimp only at hm0_gt; omega
    have ha_le : (σ.states w lookahead j).askedNext r ≤ b := by
      rw [← hb]; exact askedNext_monotone σ w lookahead r (by omega)
    have hmem_a : Due.asked r ((σ.states w lookahead j).askedNext r)
        ∈ (σ.states w lookahead j).toState.due := by
      unfold State.due; simp
    have hkey := (earliest_spec _ _ _ hev_j).2 _ hmem_a
    simp only [State.key] at hkey
    exact hkey.trans ((w.speaker r).asked_mono ha_le)
  unfold hNAt; apply le_antisymm
  · by_contra hlt; push Not at hlt
    exact absurd (Nat.find_spec (exists_handed_gt dep r p b)) (not_lt.mpr (hle_c _ hlt))
  · exact Nat.find_min' (exists_handed_gt dep r p b) hgt

private theorem bRef_eq_bRefAt {dep : Deployment H R} {lookahead : ℕ+} {c : Weights}
    {u adaptTime : ℝ} {ermWindow : ℕ}
    (p : UnifiedSpace H R) {r : Fin R} {b n b_ref : ℕ}
    (hb : (localS dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).askedNext r = b)
    (he : earliest
      ((localS dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).toState.key
        (unifiedWorld dep p))
      ((localS dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).toState.due)
      = some (.asked r b))
    (hblt : b_ref < (localS dep lookahead c u adaptTime ermWindow
      (unifiedWorld dep p) n).handedNext)
    (hkref : (unifiedWorld dep p).source.kept b_ref = true)
    (hnone_gt : ∀ j, b_ref < j → j < (localS dep lookahead c u adaptTime ermWindow
        (unifiedWorld dep p) n).handedNext → (unifiedWorld dep p).source.kept j = false) :
    b_ref = bRefAt dep r p b := by
  have hhN := handedNext_eq_hNAt p hb he
  rw [hhN] at hblt hnone_gt; unfold bRefAt
  set l := (List.range (hNAt dep r p b)).filter fun j => (unifiedWorld dep p).source.kept j
  have hmem : b_ref ∈ l := List.mem_filter.mpr ⟨List.mem_range.mpr hblt, hkref⟩
  have hne : l ≠ [] := List.ne_nil_of_mem hmem
  have hpw : l.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
  have hgl : l.getLast? = some (l.getLast hne) := List.getLast?_eq_some_getLast hne
  rw [hgl]; dsimp only [Option.getD]
  have hgl_mem : l.getLast hne ∈ l := List.getLast_mem hne
  have hgl_lt : l.getLast hne < hNAt dep r p b :=
    List.mem_range.mp (List.mem_filter.mp hgl_mem).1
  have hgl_kept : (unifiedWorld dep p).source.kept (l.getLast hne) = true :=
    (List.mem_filter.mp hgl_mem).2
  have hle1 : l.getLast hne ≤ b_ref := by
    by_contra hgt; push Not at hgt
    have := hnone_gt (l.getLast hne) hgt hgl_lt; simp [hgl_kept] at this
  have hle2 : b_ref ≤ l.getLast hne := by
    obtain ⟨i, hi, heqi⟩ := List.getElem_of_mem hmem
    rcases Nat.lt_or_eq_of_le (show i ≤ l.length - 1 by omega) with hlt | heq
    · have := List.pairwise_iff_getElem.mp hpw i (l.length - 1) hi (by omega) hlt
      rw [heqi, ← List.getLast_eq_getElem hne] at this; omega
    · subst heq; rw [← heqi, List.getLast_eq_getElem hne]
  omega

private theorem local_plays_eq_ite {dep : Deployment H R} {lookahead : ℕ+} {c : Weights}
    {u adaptTime : ℝ} {ermWindow : ℕ} (hC : LocalPlayContract dep lookahead u)
    (p : UnifiedSpace H R) {r : Fin R} {b n k : ℕ}
    (hk : k ∈ ((unifiedWorld dep p).speaker r).block b)
    (hb : (localS dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).askedNext r = b)
    (he : earliest
      ((localS dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).toState.key
        (unifiedWorld dep p))
      ((localS dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).toState.due)
      = some (.asked r b)) :
    let w := unifiedWorld dep p; let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
    let up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
    let st := localSt dep lookahead c u adaptTime ermWindow w n
    let now := (w.clock dep.sender).read ((w.speaker r).asked b)
    let guard := unifiedAskedGuard dep lookahead c u adaptTime ermWindow dep.sender st now
    let tgt := unifiedAskedTarget dep lookahead c u adaptTime ermWindow dep.sender st now r
      ((w.speaker r).block b) ((w.speaker r).reported b)
    let pre := playBlockPreState up.base guard tgt (st.lastPlayed r) (st.lqr r)
      ((w.speaker r).first b) k
    let cand := (playSampleCand up.base (tgt k) k pre).1
    σ.plays w lookahead r k = if (w.speaker r).asked b < (w.speaker r).out k ∧ guard cand = true
      then some cand else none := by
  intro w σ up st now guard tgt pre cand
  have hwH : w.host r = dep.sender := local_host_eq_sender hC (w.host r)
  rw [plays_eq_at_asked_step σ w lookahead hk hb he]
  have hact : (σ (w.host r) ((σ.states w lookahead n).views (w.host r)
      ++ [⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
        .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩])).plays k
      = if guard cand = true then some cand else none := by
    rw [hwH]
    change playAt ((runUnifiedHostStep Nat.floor Int.floor (UnifiedConfig.ofDeployment dep) up
      dep.sender (((σ.states w lookahead n).views dep.sender ++
        [Event.mk now (.asked r ((w.speaker r).block b) ((w.speaker r).reported b))]).map
        toHostEvent)).2.plays) k = _
    rw [List.map_append, List.map_singleton, congrArg Prod.snd (runUnifiedHostStep_concat ..)]
    have hstep : (unifiedStepHost Nat.floor Int.floor (UnifiedConfig.ofDeployment dep) up
        dep.sender st ⟨now, .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩).2.plays
        = (playBlock up.base guard tgt (st.lastPlayed r) (st.lqr r)
            ((w.speaker r).block b)).2.2 := by
      unfold unifiedStepHost; dsimp only
      have hfg : (fun x => (decide (dep.sender = (UnifiedConfig.ofDeployment dep).sender)
            || st.ready) && candPlayable Nat.floor up.base.lookahead st.held x
            && ageBounded (UnifiedConfig.ofDeployment dep).rate
                (UnifiedConfig.ofDeployment dep).capBlock up.base.lookahead up.base.maxLat
                st.capRef x
            && decide (now - st.capRefRx ≤ (up.base.maxLat + 1) * physRateBound)) = guard := rfl
      cases st.ticking <;>
        · simp only [Bool.false_eq_true, ↓reduceIte, unifiedStepAsked, hfg]
          apply congrArg (fun x : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ) => x.2.2)
          congr 1
    dsimp only [toHostEvent, toObs]
    change playAt (unifiedStepHost Nat.floor Int.floor (UnifiedConfig.ofDeployment dep) up
      dep.sender st ⟨now, .asked r ((w.speaker r).block b)
        ((w.speaker r).reported b)⟩).2.plays k = _
    rw [hstep]
    have hmem := (mem_block_iff (w.speaker r) b k).mp hk
    have hlt := (w.speaker r).first_strictMono (Nat.lt_succ_self b)
    exact playBlock_playAt_eq_of_guard up.base guard tgt (st.lastPlayed r) (st.lqr r)
      (s := (w.speaker r).first b) (m := (w.speaker r).first (b + 1) - (w.speaker r).first b)
      hmem.1 (by omega)
  rw [hact]
  by_cases hlt : (w.speaker r).asked b < (w.speaker r).out k
  · simp only [hlt, true_and, ↓reduceIte]
    by_cases hg : guard cand = true
    · simp only [hg, ↓reduceIte]; unfold playable
      have hcp : candPlayable Nat.floor lookahead st.held cand = true := by
        dsimp only [guard, unifiedAskedGuard] at hg
        simp only [Bool.and_eq_true] at hg; exact hg.1.1.2
      obtain ⟨hc0, hcr⟩ := (candPlayable_eq_true_iff lookahead st.held cand).mp hcp
      have hsub :=
        (localRunInv_all (c := c) (adaptTime := adaptTime) (ermWindow := ermWindow) hC p n).hheldSub
      rw [hwH]; exact ite_eq_left ⟨hc0, fun j hj => hsub j (hcr j hj)⟩
    · simp [hg, playable]
  · simp [hlt]

private theorem out_sub_req_bounds {dep : Deployment H R} {lookahead : ℕ+} {u : ℝ}
    (hC : LocalPlayContract dep lookahead u) (r : Fin R) (p : UnifiedSpace H R) {b k : ℕ}
    (hk : k ∈ ((unifiedWorld dep p).speaker r).block b) :
    let θ := extractHyper p.1; let ω := extractDyn p.2
    let Bs := dep.devBlockSize (some (dep.device r))
    Real.exp (-maxClockLogRate) * dep.speakerLead r
        ≤ PathSample.outAt θ ω dep r (b * Bs) - PathSample.requestAt θ ω dep r b
      ∧ PathSample.outAt θ ω dep r k - PathSample.requestAt θ ω dep r b
          ≤ Real.exp maxClockLogRate * (dep.speakerLead r + (Bs : ℝ) / dep.rate) := by
  intro θ ω Bs
  have hreg := extractRegular p.1 p.2; have hrate := dep.rate_pos
  have hk_m := (mem_block_iff ((unifiedWorld dep p).speaker r) b k).mp hk
  have hle1 : (((b * Bs : ℕ) : ℝ) / dep.rate - dep.speakerLead r)
      ≤ ((b * Bs : ℕ) : ℝ) / dep.rate := by linarith [hC.hlead_lo r]
  have h1 := (devTimeOf_sub_le_ge θ ω hreg dep (some (dep.device r))
    (PathSample.devStartTime ω (dep.device r)) hle1).1
  have hle2 : (((b * Bs : ℕ) : ℝ) / dep.rate - dep.speakerLead r) ≤ (k : ℝ) / dep.rate := by
    have : ((b * Bs : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_m.1
    have := div_le_div_of_nonneg_right this hrate.le; linarith [hC.hlead_lo r]
  have h2 := (devTimeOf_sub_le_ge θ ω hreg dep (some (dep.device r))
    (PathSample.devStartTime ω (dep.device r)) hle2).2
  have hdiff : (k : ℝ) / dep.rate - (((b * Bs : ℕ) : ℝ) / dep.rate - dep.speakerLead r)
      ≤ dep.speakerLead r + (Bs : ℝ) / dep.rate := by
    have hku : (k : ℝ) ≤ (((b + 1) * Bs : ℕ) : ℝ) := by exact_mod_cast hk_m.2.le
    have hdiv := div_le_div_of_nonneg_right hku hrate.le
    push_cast at hdiv ⊢; rw [add_mul, one_mul, add_div] at hdiv; linarith
  refine ⟨by unfold PathSample.outAt PathSample.requestAt; linarith, ?_⟩
  unfold PathSample.outAt PathSample.requestAt
  exact h2.trans (mul_le_mul_of_nonneg_left hdiff (Real.exp_pos _).le)

private theorem asked_eq_req_add {dep : Deployment H R} {lookahead : ℕ+} {u : ℝ}
    (hC : LocalPlayContract dep lookahead u) (r : Fin R) (p : UnifiedSpace H R) (b : ℕ) :
    ((unifiedWorld dep p).speaker r).asked b
      = PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b
        + spkFifo dep r p b + spkBl dep r p b := by
  change GenerativeWorld.handledAt _ _ = _
  unfold GenerativeWorld.handledAt spkFifo spkBl; rw [local_host_eq_sender hC (dep.host r)]; ring

private theorem handed_eq_cap_add (dep : Deployment H R) (p : UnifiedSpace H R) (c : ℕ) :
    (unifiedWorld dep p).source.handed c
      = PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
          ((c + 1) * dep.devBlockSize none - 1)
        + capFifo dep p c + capBl dep p c := by
  change GenerativeWorld.handledAt _ _ = _
  unfold GenerativeWorld.handledAt capFifo capBl; ring

private theorem spkSw_asked_lt_out {dep : Deployment H R} {lookahead : ℕ+} {u : ℝ}
    (hC : LocalPlayContract dep lookahead u) (r : Fin R) (p : UnifiedSpace H R) {m : ℕ}
    (hSw : SpkSwOk dep r p m) :
    let Bs := dep.devBlockSize (some (dep.device r))
    ((unifiedWorld dep p).speaker r).asked (20 * m + 19)
      < PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r ((20 * m + 20) * Bs) := by
  intro Bs; set θ := extractHyper p.1; set ω := extractDyn p.2
  have hBs : 0 < Bs := dep.devBlockSize_pos (some (dep.device r))
  have hk0 : (20 * m + 19) * Bs ∈ ((unifiedWorld dep p).speaker r).block (20 * m + 19) := by
    rw [mem_block_iff]; change (20 * m + 19) * Bs ≤ _ ∧ _ < (20 * m + 19 + 1) * Bs
    exact ⟨le_rfl, by nlinarith⟩
  have hreq := (out_sub_req_bounds hC r p hk0).1
  have hsub := (unifiedWorld_out_sub_bounds dep p (r := r)
    (j := (20 * m + 19) * Bs) (k := (20 * m + 20) * Bs) (Nat.mul_le_mul_right Bs (by omega))).1
  have hdiff : ((((20 * m + 20) * Bs : ℕ) : ℝ) - (((20 * m + 19) * Bs : ℕ) : ℝ)) / dep.rate
      = (Bs : ℝ) / dep.rate := by push_cast; ring
  rw [hdiff] at hsub
  have he1 : (1999 / 2000 : ℝ) ≤ Real.exp (-maxClockLogRate) := by
    have := Real.add_one_le_exp (-maxClockLogRate); unfold maxClockLogRate at *; linarith
  have hdm : zToR (dMinZ + dCbSpkZ) < (1999 / 2000 : ℝ) * (33 / 10000 + 9 / 4000) := by
    have hc : dMinZ + dCbSpkZ ≤ 554722 := by decide +kernel
    have hcr : ((dMinZ + dCbSpkZ : ℤ) : ℝ) ≤ 554722 := by exact_mod_cast hc
    unfold zToR zScale; linarith
  have hsp := asked_eq_req_add hC r p (20 * m + 19)
  have h3 : (1999 / 2000 : ℝ) * (33 / 10000 + 9 / 4000)
      ≤ Real.exp (-maxClockLogRate) * ((Bs : ℝ) / dep.rate + dep.speakerLead r) :=
    mul_le_mul he1 (by linarith [hC.houtDur_lo r, hC.hlead_lo r])
      (by norm_num) (Real.exp_pos _).le
  change _ ≤ PathSample.outAt θ ω dep r ((20 * m + 20) * Bs)
    - PathSample.outAt θ ω dep r ((20 * m + 19) * Bs) at hsub
  linarith [hSw.1, hSw.2]

private theorem cap_le_handed_le_asked {dep : Deployment H R} (r : Fin R)
    (p : UnifiedSpace H R) {b c : ℕ} (hc : c < hNAt dep r p b) :
    PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
        ((c + 1) * dep.devBlockSize none - 1)
      ≤ (unifiedWorld dep p).source.handed c
      ∧ (unifiedWorld dep p).source.handed c ≤ ((unifiedWorld dep p).speaker r).asked b := by
  refine ⟨?_, not_lt.mp (Nat.find_min (exists_handed_gt dep r p b) hc)⟩
  have h1 := capFifo_nonneg dep p c
  have h2 := StreamingWorld.backlog_nonneg
    (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) dep.sender)
    (PathSample.capturePrePause (extractHyper p.1) (extractDyn p.2) dep c)
  rw [handed_eq_cap_add]; unfold capBl; linarith

omit [DecidableEq H] in
private theorem hostReading_sub_err_le (θ : HyperPaths H R) (ω : DynPaths H R)
    (hreg : PathsRegular θ ω) (h : H) (t₁ t₂ : Time) :
    |PathSample.hostReading θ ω h t₂ - PathSample.hostReading θ ω h t₁ - (t₂ - t₁)|
      ≤ (Real.exp maxClockLogRate - 1) * |t₂ - t₁| := by
  have hch := PathSample.continuous_hostLogRateAt θ ω hreg h
  have hbh := PathSample.abs_hostLogRateAt_le θ ω h
  have he1 : 1 - Real.exp (-maxClockLogRate) ≤ Real.exp maxClockLogRate - 1 := by
    have hpos := Real.exp_pos maxClockLogRate
    have hsq : 0 ≤ (Real.exp maxClockLogRate - 1) ^ 2 := sq_nonneg _
    have hinv : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hm : Real.exp maxClockLogRate
        * (Real.exp maxClockLogRate - 1 - (1 - Real.exp (-maxClockLogRate)))
        = (Real.exp maxClockLogRate - 1) ^ 2 := by nlinarith
    nlinarith
  by_cases hle : t₁ ≤ t₂
  · have hb := StreamingWorld.clockAdvance_sub_bounds hch hbh hle
    have h1 : Real.exp (-maxClockLogRate) * (t₂ - t₁)
        ≤ PathSample.hostReading θ ω h t₂ - PathSample.hostReading θ ω h t₁ := by
      unfold PathSample.hostReading; linarith [hb.1]
    have h2 : PathSample.hostReading θ ω h t₂ - PathSample.hostReading θ ω h t₁
        ≤ Real.exp maxClockLogRate * (t₂ - t₁) := by
      unfold PathSample.hostReading; linarith [hb.2]
    rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_le]; exact ⟨by nlinarith, by nlinarith⟩
  · have hlt : t₂ ≤ t₁ := le_of_not_ge hle
    have hb := StreamingWorld.clockAdvance_sub_bounds hch hbh hlt
    have h1 : Real.exp (-maxClockLogRate) * (t₁ - t₂)
        ≤ PathSample.hostReading θ ω h t₁ - PathSample.hostReading θ ω h t₂ := by
      unfold PathSample.hostReading; linarith [hb.1]
    have h2 : PathSample.hostReading θ ω h t₁ - PathSample.hostReading θ ω h t₂
        ≤ Real.exp maxClockLogRate * (t₁ - t₂) := by
      unfold PathSample.hostReading; linarith [hb.2]
    rw [abs_of_nonpos (sub_nonpos.mpr hlt), abs_le]; exact ⟨by nlinarith, by nlinarith⟩

omit [DecidableEq H] in
private theorem spk_deltaHi_le {dep : Deployment H R} {lookahead : ℕ+} {u : ℝ}
    (hC : LocalPlayContract dep lookahead u) (r : Fin R) :
    Real.exp maxClockLogRate * (dep.speakerLead r
        + (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
        + (dep.devBlockSize none : ℝ) / dep.rate) + zToR dCapZ ≤ zToR deltaHiZ := by
  have hld : dep.speakerLead r + (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
      + (dep.devBlockSize none : ℝ) / dep.rate ≤ zToR (ldHiZ + 2 * dHiZ) := by
    rw [show zToR (ldHiZ + 2 * dHiZ) = 1 / 400 + 2 * (7 / 2000) by
      unfold zToR ldHiZ dHiZ zScale; norm_num]
    linarith [hC.hlead_hi r, hC.houtDur_hi r, hC.hcapDur_hi]
  have hze : 0 ≤ zToR ekZ := div_nonneg (by exact_mod_cast (by decide +kernel : (0 : ℤ) ≤ ekZ))
    zScale_pos_real.le
  have hmul := (mul_le_mul exp_emk_bounds.2.1 hld
    (by linarith [hC.hlead_lo r, hC.houtDur_lo r, hC.hcapDur_lo]) hze).trans
    (zMulHi_ge ekZ (ldHiZ + 2 * dHiZ))
  rw [show zToR deltaHiZ = zToR (zMulHi ekZ (ldHiZ + 2 * dHiZ)) + zToR dCapZ by
    unfold deltaHiZ zToR; push_cast; ring]; linarith

private theorem deviceFilterWithSlow_devSlope_bounds {win stride : ℕ} {tol D : ℝ}
    {ring : List (ℕ × ℝ × ℝ)} {slow : List (ℕ × ℝ)} {e : DevEst ℝ}
    (he : (deviceFilterWithSlow win stride tol D ring slow).1 = some e) :
    -(1 / 1000 : ℝ) ≤ e.devSlope ∧ e.devSlope ≤ 1 / 1000 := by
  unfold deviceFilterWithSlow at he
  dsimp only at he
  split at he
  · cases he
  · injection he with heq; subst heq
    dsimp only
    exact abs_le.mp (abs_slope_of_halfWindowSlopes_le D _)

private theorem local_read_diff_bounds {dep : Deployment H R} {lookahead : ℕ+} {c : Weights}
    {u adaptTime : ℝ} {ermWindow : ℕ} (hC : LocalPlayContract dep lookahead u)
    (p : UnifiedSpace H R) {r : Fin R} {b n b_ref k : ℕ}
    (hk : k ∈ ((unifiedWorld dep p).speaker r).block b)
    (hb : (localS dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).askedNext r = b)
    (hClk : ClkOk dep r p) (hm : mStart dep r p ≤ b / 20) (hST : SafeTarget dep r p b)
    (hbref_eq : b_ref = bRefAt dep r p b) (hbref_lt : b_ref < hNAt dep r p b)
    (hbref_lo : capIdx0 dep r p (20 * (b / 20)) - 3 ≤ b_ref)
    (hbref_hi : b_ref ≤ capIdx0 dep r p (20 * (b / 20)) + 23)
    (hbref_lo2 : capIdx0 dep r p b - 3 ≤ b_ref)
    (hinv_ref : ∃ capRead,
      (localSt dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).capRef
        = some (b_ref * dep.devBlockSize none, capRead,
            (unifiedWorld dep p).target (b_ref * dep.devBlockSize none))
      ∧ (localSt dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).capRefRx
          = ((unifiedWorld dep p).clock dep.sender).read ((unifiedWorld dep p).source.handed b_ref)
      ∧ let Dc := (dep.devBlockSize none : ℝ) / dep.rate
        ∃ slow : List (ℕ × ℝ),
        ∀ e, (deviceFilterWithSlow 131
            (paramsOfDeployment dep lookahead c u adaptTime ermWindow).capSlowStride
            (gateTol physRateBound 131 Dc) Dc
            (deviceRing 262
              (fun j => ((unifiedWorld dep p).clock dep.sender).read
                ((unifiedWorld dep p).source.handed j))
              (localCapSafeRep dep (unifiedWorld dep p)) b_ref) slow).1 = some e →
          capRead = max
            ((localSt dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).capRefRx
              - 2 * (UnifiedConfig.ofDeployment dep).capBufDur)
            (min (localSt dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).capRefRx
              (e.readAt dep.rate Dc (b_ref * dep.devBlockSize none)))) :
    let w := unifiedWorld dep p; let θ := extractHyper p.1; let ω := extractDyn p.2
    let st := localSt dep lookahead c u adaptTime ermWindow w n
    let now := (w.clock dep.sender).read ((w.speaker r).asked b)
    let tgt := unifiedAskedTarget dep lookahead c u adaptTime ermWindow dep.sender st now r
      ((w.speaker r).block b) ((w.speaker r).reported b)
    let Bc := dep.devBlockSize none
    let Bs := dep.devBlockSize (some (dep.device r))
    let Ds := (Bs : ℝ) / dep.rate
    let up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
    let qC := PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (θ (.devQuantStepG none))
    let qS := PathSample.logNorm (Real.log (1 / 2000)) (1 / 2)
      (θ (.devQuantStepG (some (dep.device r))))
    let tOut := PathSample.outAt θ ω dep r k
    let tCap := PathSample.captureAt θ ω dep (b_ref * Bc)
    ∃ (eS : DevEst ℝ) (capR : ℝ),
      let rawTgt : ℕ → ℝ := fun j => (b_ref * Bc : ℝ)
        + (eS.readAt dep.rate Ds j - capR
          - max 0 (min (unifiedBaseTarget up.base (w.target (b_ref * Bc)) + st.excess r)
              up.base.maxLat)) * dep.rate
      (∀ j, tgt j = unifiedClampBlockTarget dep.rate u up.base.maxLat st.capRef
          (st.lastPlayed r) (b * Bs) rawTgt j)
        ∧ (-(1 / 1000 : ℝ) ≤ eS.devSlope ∧ eS.devSlope ≤ 1 / 1000)
        ∧ -(20 * zToR (zMulHi ekZ dHiZ)) ≤ tOut - tCap
        ∧ tOut - tCap ≤ zToR deltaHiZ + 4 * zToR (zMulHi ekZ dHiZ)
        ∧ PathSample.hostReading θ ω dep.sender tOut - (9 / 1000 + qS / 2 + zToR epsPbZ
            + zToR epsLinZ) ≤ eS.readAt dep.rate Ds k
        ∧ eS.readAt dep.rate Ds k ≤ PathSample.hostReading θ ω dep.sender tOut
            + (zToR epsGpZ + qS / 2 + zToR epsPbZ + zToR epsLinZ)
        ∧ PathSample.hostReading θ ω dep.sender tCap
            - (zToR epsGpZ + qC / 2 + zToR epsPbZ + zToR epsLinZ) ≤ capR
        ∧ capR ≤ PathSample.hostReading θ ω dep.sender tCap
            + (9 / 1000 + qC / 2 + zToR epsPbZ + zToR epsLinZ) := by
  intro w θ ω st now tgt Bc Bs Ds up qC qS tOut tCap
  set m := b / 20; set c0 := capIdx0 dep r p (20 * m)
  set Dc := (Bc : ℝ) / dep.rate
  have hInv := localRunInv_all (c := c) (adaptTime := adaptTime) (ermWindow := ermWindow) hC p n
  obtain ⟨hcp1, hcp2, hcp3, _, _, _, _, hcp8, _⟩ :=
    capIdx_props hC r p hm (show 20 * m ≤ b by omega) (show b ≤ 20 * m + 19 by omega)
  have hB := dep.devBlockSize_pos none; have hBs := dep.devBlockSize_pos (some (dep.device r))
  have hrate := dep.rate_pos; have hreg := extractRegular p.1 p.2
  have hk_m := (mem_block_iff (w.speaker r) b k).mp hk
  have hk1 : b * Bs ≤ k := hk_m.1; have hk2 : k < (b + 1) * Bs := hk_m.2
  have hdevW := unifiedBase_devWin_eq dep lookahead c u adaptTime ermWindow
  obtain ⟨hSW, hCW, hPb, hTgt, hSpkSw⟩ := hST.1
  have hBs_eq : (UnifiedConfig.ofDeployment dep).outBlock r = Bs := Nat.max_eq_right hBs
  have hDs_eq : (UnifiedConfig.ofDeployment dep).outBlockDur r = Ds := by
    unfold UnifiedConfig.outBlockDur; rw [hBs_eq]; rfl
  have hcap_arg : ∀ i : ℕ, ((((i + 1) * dep.devBlockSize none - 1 : ℕ) : ℝ) / dep.rate)
      = (i : ℝ) * ((dep.devBlockSize none : ℝ) / dep.rate)
        + ((dep.devBlockSize none : ℝ) - 1) / dep.rate := fun i => by
    rw [Nat.cast_sub (Nat.mul_pos (Nat.succ_pos _) hB)]; push_cast; ring
  set tcbS : ℕ → ℝ := fun j => (w.clock dep.sender).read ((w.speaker r).asked j)
  set repS : ℕ → ℝ := fun j => (w.speaker r).reported j
  set tcbC : ℕ → ℝ := fun j => (w.clock dep.sender).read (w.source.handed j)
  set repC : ℕ → ℝ := fun j => w.source.reported j
  have hmul_div : ∀ (j s : ℕ), ((j * s : ℕ) : ℝ) / dep.rate = (j : ℝ) * ((s : ℝ) / dep.rate) :=
    fun j s => by rw [Nat.cast_mul, mul_div_assoc]
  have hreq_eq : ∀ i : ℕ, PathSample.requestAt θ ω dep r i
      = PathSample.devTimeOf θ ω dep (some (dep.device r))
          (PathSample.devStartTime ω (dep.device r)) ((i : ℝ) * Ds + -dep.speakerLead r) :=
    fun i => by unfold PathSample.requestAt; congr 1; rw [hmul_div i Bs]; ring
  have hcap_eq : ∀ i : ℕ, PathSample.captureAt θ ω dep ((i + 1) * Bc - 1)
      = PathSample.devTimeOf θ ω dep none 0 ((i : ℝ) * Dc + ((Bc : ℝ) - 1) / dep.rate) :=
    fun i => by unfold PathSample.captureAt; congr 1; exact hcap_arg i
  obtain ⟨capRead, hcapRef_eq, hcapRefRx_eq, slowC, hcapRead_flt⟩ := hinv_ref
  have hepsGp_eq : zToR epsGpZ = 15 / 10000 := by unfold zToR epsGpZ zScale; norm_num
  obtain ⟨eS, heS_eq, heS_lo, heS_hi⟩ := devBlockOk_filter_good hC r p (some (dep.device r))
    (PathSample.devStartTime ω (dep.device r)) (-dep.speakerLead r) rfl
    (hC.houtDur_lo r) (hC.houtDur_hi r) hcp1 hClk (Or.inl rfl) (by omega) (by omega)
    tcbS repS (spkFifo dep r p) (spkBl dep r p) (spkFifo_nonneg dep r p)
    (fun i => StreamingWorld.backlog_nonneg _ _) hSW.1 (by simpa [Nat.sub_sub] using hSW.2)
    (fun j hj => by
      have h1 := hPb.1 j hj; unfold PathSample.outAt at h1
      rwa [hmul_div j Bs] at h1)
    (fun i => by
      dsimp only [tcbS, w]; change PathSample.hostReading θ ω dep.sender ((w.speaker r).asked i) = _
      rw [asked_eq_req_add hC r p i, hreq_eq i])
    (fun i => by dsimp only [spkBl]; unfold spkFifo; rw [← hreq_eq i]; congr 1; ring)
    (fun j => by
      dsimp only [repS, w]
      change PathSample.hostReading θ ω (dep.host r) (PathSample.outAt θ ω dep r (j * Bs))
        + PathSample.devTotalReportErr θ ω dep (some (dep.device r)) j
            (PathSample.outAt θ ω dep r (j * Bs)) (PathSample.speakerPrePause θ ω dep r j) = _
      rw [local_host_eq_sender hC (dep.host r)]
      have hsp : PathSample.speakerPrePause θ ω dep r j
          = PathSample.requestAt θ ω dep r j + spkFifo dep r p j := by unfold spkFifo; ring
      rw [hsp, hreq_eq j]; unfold PathSample.outAt; rw [hmul_div j Bs])
    (9 / 1000) (zToR epsGpZ) (dep.speakerLead r)
    (by rw [abs_neg, abs_of_pos (dep.speakerLead_pos r)]; linarith [hC.hlead_hi r])
    (by rw [neg_add_cancel, abs_zero]; norm_num)
    (by norm_num) (by rw [hepsGp_eq]; norm_num)
    (by have hfn : (fun j : ℕ => PathSample.devTimeOf θ ω dep (some (dep.device r))
            (PathSample.devStartTime ω (dep.device r)) ((j : ℝ) * Ds))
          = (fun j : ℕ => PathSample.outAt θ ω dep r (j * Bs)) := funext fun j => by
          unfold PathSample.outAt; rw [hmul_div j Bs]
        rw [hfn]; exact hST.2.1)
    (devSlowStride Nat.floor Ds) (st.outSlowRing r) k hk1 hk2.le
  obtain ⟨eC, heC_eq, heC_lo, heC_hi⟩ := devBlockOk_filter_good hC r p none 0
    (((Bc : ℝ) - 1) / dep.rate) rfl hC.hcapDur_lo hC.hcapDur_hi
    (by dsimp only [c0, m] at hcp2 hbref_lo ⊢; omega) hClk (Or.inr rfl)
    (by dsimp only [c0, m] at hbref_lo ⊢; omega) hbref_hi
    tcbC repC (capFifo dep p) (capBl dep p) (capFifo_nonneg dep p)
    (fun i => StreamingWorld.backlog_nonneg _ _) hCW.1 (by simpa [Nat.sub_sub] using hCW.2)
    (fun j hj => by
      have h1 := hPb.2 j hj; unfold PathSample.captureAt at h1
      rwa [hmul_div j Bc] at h1)
    (fun i => by
      dsimp only [tcbC, w]; change PathSample.hostReading θ ω dep.sender (w.source.handed i) = _
      rw [handed_eq_cap_add, hcap_eq i])
    (fun i => by
      have hcp' : PathSample.capturePrePause θ ω dep i
          = PathSample.captureAt θ ω dep ((i + 1) * Bc - 1) + capFifo dep p i := by
        unfold capFifo; ring
      dsimp only [capBl]; rw [hcp', hcap_eq i])
    (fun j => by
      dsimp only [repC, w]
      change PathSample.hostReading θ ω dep.sender (PathSample.captureAt θ ω dep (j * Bc))
        + PathSample.devTotalReportErr θ ω dep none j
            (PathSample.captureAt θ ω dep (j * Bc)) (PathSample.capturePrePause θ ω dep j) = _
      have hcp' : PathSample.capturePrePause θ ω dep j
          = PathSample.captureAt θ ω dep ((j + 1) * Bc - 1) + capFifo dep p j := by
        unfold capFifo; ring
      rw [hcp', hcap_eq j]; unfold PathSample.captureAt; rw [hmul_div j Bc])
    (zToR epsGpZ) (9 / 1000) (-Dc)
    (by have hBc1 : (1 : ℝ) ≤ (Bc : ℝ) := by exact_mod_cast hB
        have hnn : 0 ≤ ((Bc : ℝ) - 1) / dep.rate := div_nonneg (by linarith) hrate.le
        rw [abs_of_nonneg hnn]
        have : ((Bc : ℝ) - 1) / dep.rate ≤ Dc := by
          dsimp only [Dc]; rw [sub_div]; linarith [div_pos zero_lt_one hrate]
        linarith [hC.hcapDur_hi])
    (by have heq : ((Bc : ℝ) - 1) / dep.rate + -Dc = -(1 / dep.rate) := by
          dsimp only [Dc]; field_simp [hrate.ne']; ring
        rw [heq, abs_neg, abs_of_pos (one_div_pos.mpr hrate)]
        exact one_div_le_one_div_of_le (by norm_num) hC.hrate)
    (by rw [hepsGp_eq]; norm_num) (by norm_num)
    (by have hfn : (fun j : ℕ => PathSample.devTimeOf θ ω dep none 0 ((j : ℝ) * Dc))
          = (fun j : ℕ => PathSample.captureAt θ ω dep (j * Bc)) := funext fun j => by
          unfold PathSample.captureAt; rw [hmul_div j Bc]
        rw [hfn, hbref_eq]
        exact hST.2.2 (Finset.mem_Icc.mpr ⟨hbref_eq ▸ hbref_lo, hbref_eq ▸ hbref_hi⟩))
    up.capSlowStride slowC (b_ref * Bc) le_rfl (Nat.mul_le_mul_right Bc (Nat.le_succ b_ref))
  have hcapRead_eq := hcapRead_flt eC heC_eq
  have hhd_blk : (((w.speaker r).block b).head?.getD 0) = b * Bs := by
    unfold PlaybackDevice.block
    have hsub : (w.speaker r).first (b + 1) - (w.speaker r).first b = Bs := by
      change (b + 1) * Bs - b * Bs = Bs; rw [Nat.succ_mul]; omega
    rw [hsub]; obtain ⟨q, hq⟩ : ∃ q, Bs = q + 1 := ⟨Bs - 1, by omega⟩
    change (List.range' (b * Bs) Bs).head?.getD 0 = b * Bs
    rw [hq, List.range'_succ]; rfl
  have hringS : pushBounded 262 (b, now,
      devSafeReport (devBiasTol Ds (dep.speakerLead r)) (dep.speakerLead r) now
        ((w.speaker r).reported b)
      - ((((w.speaker r).block b).head?.getD 0 : ℝ) - ((b * Bs : ℕ) : ℝ)) / dep.rate)
      (st.outRing r) = deviceRing 262 tcbS (localOutSafeRep dep w r) b := by
    rw [hhd_blk, sub_self, zero_div, sub_zero, hInv.houtRing r, hb]
    simp only [show b ≠ 0 by omega, ↓reduceIte]
    have hpb := pushBounded_deviceRing 262 tcbS (localOutSafeRep dep w r) (b - 1)
    rwa [show b - 1 + 1 = b by omega] at hpb
  have htgt_eq : ∀ j, tgt j = unifiedClampBlockTarget dep.rate u up.base.maxLat st.capRef
      (st.lastPlayed r) (b * Bs) (fun i => (b_ref * Bc : ℝ)
        + (eS.readAt dep.rate Ds i - capRead
          - max 0 (min (unifiedBaseTarget up.base (w.target (b_ref * Bc)) + st.excess r)
              up.base.maxLat)) * dep.rate) j := fun j => by
    have h1 : (deviceFilterWithSlow 131 (devSlowStride Nat.floor Ds)
        (gateTol physRateBound 131 Ds) Ds
        (pushBounded 262 (b, now,
          devSafeReport (devBiasTol Ds (dep.speakerLead r)) (dep.speakerLead r) now
            ((w.speaker r).reported b)
          - ((((w.speaker r).block b).head?.getD 0 : ℝ) - ((b * Bs : ℕ) : ℝ)) / dep.rate)
          (st.outRing r)) (st.outSlowRing r)).1.or (st.lastSpkEst r) = some eS := by
      rw [hringS]
      have heS' : (deviceFilterWithSlow 131 (devSlowStride Nat.floor Ds)
          (gateTol physRateBound 131 Ds) Ds
          (deviceRing 262 tcbS (localOutSafeRep dep w r) b) (st.outSlowRing r)).1 = some eS :=
        heS_eq
      rw [heS']; rfl
    dsimp only [tgt, unifiedAskedTarget, unifiedAskedTargetK]
    rw [hInv.houtCount r, hb, hdevW, hBs_eq, hDs_eq, hhd_blk]
    have h2 : (UnifiedConfig.ofDeployment dep).rate = dep.rate := rfl
    have h3 : up.base.speedBound = u := rfl
    have h4 : (UnifiedConfig.ofDeployment dep).speakerLead r = dep.speakerLead r := rfl
    rw [h2, h3, h4]
    refine congrArg (fun f => unifiedClampBlockTarget dep.rate u up.base.maxLat st.capRef
        (st.lastPlayed r) (b * Bs) f j) ?_
    funext i; rw [hcapRef_eq]; dsimp only
    rw [show (deviceFilterWithSlow 131 (devSlowStride Nat.floor Ds)
        (gateTol physRateBound 131 Ds) Ds
        (pushBounded (2 * 131) (b, now,
          devSafeReport (devBiasTol Ds (dep.speakerLead r)) (dep.speakerLead r) now
            ((w.speaker r).reported b)
          - (((b * Bs : ℕ) : ℝ) - ((b * Bs : ℕ) : ℝ)) / dep.rate)
          (st.outRing r)) (st.outSlowRing r)).1.or
        (st.lastSpkEst r) = some eS by simpa only [hhd_blk] using h1]
    simp only [unifiedOffsetFromSender, UnifiedConfig.ofDeployment, ↓reduceIte, sub_zero]
    push_cast; rfl
  have heS_slope : -(1 / 1000 : ℝ) ≤ eS.devSlope ∧ eS.devSlope ≤ 1 / 1000 :=
    deviceFilterWithSlow_devSlope_bounds heS_eq
  have hek := exp_emk_bounds.2.1
  have hze : 0 ≤ zToR ekZ := div_nonneg (by exact_mod_cast (by decide +kernel : (0 : ℤ) ≤ ekZ))
    zScale_pos_real.le
  have hek_dhi : Real.exp maxClockLogRate * Dc ≤ zToR (zMulHi ekZ dHiZ)
      ∧ Real.exp maxClockLogRate * Ds ≤ zToR (zMulHi ekZ dHiZ) := by
    have hzd : zToR dHiZ = 7 / 2000 := by unfold zToR dHiZ zScale; norm_num
    exact ⟨(mul_le_mul hek (by linarith [hC.hcapDur_hi]) (by linarith [hC.hcapDur_lo]) hze).trans
      (zMulHi_ge _ _),
      (mul_le_mul hek (by linarith [hC.houtDur_hi r]) (by linarith [hC.houtDur_lo r]) hze).trans
        (zMulHi_ge _ _)⟩
  have hΔt_lo : -(20 * zToR (zMulHi ekZ dHiZ)) ≤ tOut - tCap := by
    have h1 : tCap ≤ PathSample.captureAt θ ω dep ((b_ref + 1) * Bc - 1) :=
      (PathSample.captureAt_strictMono θ ω hreg dep).monotone
        (by rw [Nat.succ_mul]; omega)
    have hca := cap_le_handed_le_asked r p hbref_lt
    have h2 : PathSample.captureAt θ ω dep ((b_ref + 1) * Bc - 1)
        < PathSample.outAt θ ω dep r ((20 * m + 20) * Bs) :=
      lt_of_le_of_lt (hca.1.trans (hca.2.trans ((w.speaker r).asked_mono (by omega))))
        (spkSw_asked_lt_out hC r p hSpkSw)
    have hkle : k ≤ (20 * m + 20) * Bs :=
      hk2.le.trans (Nat.mul_le_mul_right Bs (by omega))
    have hsub := (unifiedWorld_out_sub_bounds dep p (r := r) (j := k)
      (k := (20 * m + 20) * Bs) hkle).2
    change PathSample.outAt θ ω dep r ((20 * m + 20) * Bs) - tOut ≤ _ at hsub
    have hdiff : ((((20 * m + 20) * Bs : ℕ) : ℝ) - (k : ℝ)) / dep.rate ≤ 20 * Ds := by
      have hklo : ((20 * m * Bs : ℕ) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast ((Nat.mul_le_mul_right Bs (show 20 * m ≤ b by omega)).trans hk1)
      dsimp only [Ds]; rw [div_le_iff₀ hrate, mul_assoc, div_mul_cancel₀ _ hrate.ne']
      push_cast at hklo ⊢; linarith
    have h3 : PathSample.outAt θ ω dep r ((20 * m + 20) * Bs) - tOut
        ≤ 20 * zToR (zMulHi ekZ dHiZ) :=
      hsub.trans ((mul_le_mul_of_nonneg_left hdiff (Real.exp_pos _).le).trans
        (by linarith [hek_dhi.2]))
    linarith
  have hΔt_hi : tOut - tCap ≤ zToR deltaHiZ + 4 * zToR (zMulHi ekZ dHiZ) := by
    have h1 := (out_sub_req_bounds hC r p hk).2
    have h3 : PathSample.captureAt θ ω dep ((capIdx0 dep r p b + 2) * Bc - 1) - tCap
        ≤ Real.exp maxClockLogRate * (5 * Dc) := by
      by_cases hle : b_ref * Bc ≤ (capIdx0 dep r p b + 2) * Bc - 1
      · have hsub := (unifiedWorld_capture_sub_bounds dep p hle).2
        change PathSample.captureAt θ ω dep ((capIdx0 dep r p b + 2) * Bc - 1) - tCap ≤ _ at hsub
        have hdiff : ((((capIdx0 dep r p b + 2) * Bc - 1 : ℕ) : ℝ) - ((b_ref * Bc : ℕ) : ℝ))
            / dep.rate ≤ 5 * Dc := by
          have h1' : (capIdx0 dep r p b + 2) * Bc - 1 ≤ (b_ref + 5) * Bc :=
            (Nat.sub_le _ _).trans (Nat.mul_le_mul_right Bc (by omega))
          have h2' : (((capIdx0 dep r p b + 2) * Bc - 1 : ℕ) : ℝ)
              ≤ (((b_ref + 5) * Bc : ℕ) : ℝ) := by exact_mod_cast h1'
          dsimp only [Dc]; rw [div_le_iff₀ hrate, mul_assoc, div_mul_cancel₀ _ hrate.ne']
          push_cast at h2' ⊢; linarith
        exact hsub.trans (mul_le_mul_of_nonneg_left hdiff (Real.exp_pos _).le)
      · have hmono := (PathSample.captureAt_strictMono θ ω hreg dep).monotone
          (show (capIdx0 dep r p b + 2) * Bc - 1 ≤ b_ref * Bc by omega)
        have hnn : (0 : ℝ) ≤ Real.exp maxClockLogRate * (5 * Dc) :=
          mul_nonneg (Real.exp_pos _).le (by dsimp only [Dc]; positivity)
        linarith
    linarith [spk_deltaHi_le hC r, hek_dhi.1, hcp8]
  have hcapR_lo : PathSample.hostReading θ ω dep.sender tCap
      - (zToR epsGpZ + qC / 2 + zToR epsPbZ + zToR epsLinZ) ≤ capRead := by
    rw [hcapRead_eq]; refine le_trans ?_ (le_max_right _ _)
    refine le_min ?_ heC_lo
    rw [hcapRefRx_eq]
    have ht_le : tCap ≤ w.source.handed b_ref :=
      ((PathSample.captureAt_strictMono θ ω hreg dep).monotone
        (by change b_ref * Bc ≤ (b_ref + 1) * Bc - 1
            have hBc_pos : 0 < Bc := hB
            have : b_ref * Bc + 1 ≤ (b_ref + 1) * Bc := by rw [Nat.succ_mul]; omega
            omega)).trans (cap_le_handed_le_asked r p hbref_lt).1
    have hmono := (StreamingWorld.clockAdvance_sub_bounds
      (PathSample.continuous_hostLogRateAt θ ω hreg dep.sender)
      (PathSample.abs_hostLogRateAt_le θ ω dep.sender) ht_le).1
    have hnn_e : 0 ≤ zToR epsGpZ + qC / 2 + zToR epsPbZ + zToR epsLinZ := by
      have h1 : (0 : ℝ) ≤ zToR epsGpZ := div_nonneg
        (by exact_mod_cast (by decide +kernel : (0 : ℤ) ≤ epsGpZ)) zScale_pos_real.le
      have h2 : (0 : ℝ) ≤ zToR epsPbZ := div_nonneg
        (by exact_mod_cast (by decide +kernel : (0 : ℤ) ≤ epsPbZ)) zScale_pos_real.le
      have h3 : (0 : ℝ) ≤ zToR epsLinZ := div_nonneg
        (by exact_mod_cast (by decide +kernel : (0 : ℤ) ≤ epsLinZ)) zScale_pos_real.le
      have h4 := PathSample.logNorm_pos (Real.log (1 / 2000)) (1 / 2) (θ (.devQuantStepG none))
      linarith
    have hpos := mul_nonneg (Real.exp_pos (-maxClockLogRate)).le (sub_nonneg.mpr ht_le)
    change PathSample.hostReading θ ω dep.sender tCap - _
      ≤ PathSample.hostReading θ ω dep.sender (w.source.handed b_ref)
    unfold PathSample.hostReading at *; linarith
  have hcapR_hi : capRead ≤ PathSample.hostReading θ ω dep.sender tCap
      + (9 / 1000 + qC / 2 + zToR epsPbZ + zToR epsLinZ) := by
    rw [hcapRead_eq]
    refine max_le ?_ ((min_le_right _ _).trans heC_hi)
    rw [hcapRefRx_eq]
    have hcb : 20 ≤ (UnifiedConfig.ofDeployment dep).capBufDur := by
      change 20 ≤ (dep.captureBuffer : ℝ) * (((max 1 (dep.devBlockSize none) : ℕ) : ℝ) / dep.rate)
      rw [Nat.max_eq_right (dep.devBlockSize_pos none)]; exact hC.hcapBuf
    have hca := cap_le_handed_le_asked r p hbref_lt
    have hlt_sw := spkSw_asked_lt_out hC r p hSpkSw
    have hkle : k ≤ (20 * m + 20) * Bs := hk2.le.trans (Nat.mul_le_mul_right Bs (by omega))
    have hsubO := (unifiedWorld_out_sub_bounds dep p (r := r) (j := k)
      (k := (20 * m + 20) * Bs) hkle).2
    change PathSample.outAt θ ω dep r ((20 * m + 20) * Bs) - tOut ≤ _ at hsubO
    have hdiffO : ((((20 * m + 20) * Bs : ℕ) : ℝ) - (k : ℝ)) / dep.rate ≤ 20 * Ds := by
      have hklo : ((20 * m * Bs : ℕ) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast ((Nat.mul_le_mul_right Bs (show 20 * m ≤ b by omega)).trans hk1)
      dsimp only [Ds]; rw [div_le_iff₀ hrate, mul_assoc, div_mul_cancel₀ _ hrate.ne']
      push_cast at hklo ⊢; linarith
    have hht : w.source.handed b_ref - tCap ≤ 1 := by
      have h1 : PathSample.outAt θ ω dep r ((20 * m + 20) * Bs) - tOut
          ≤ 20 * zToR (zMulHi ekZ dHiZ) :=
        hsubO.trans ((mul_le_mul_of_nonneg_left hdiffO (Real.exp_pos _).le).trans
          (by linarith [hek_dhi.2]))
      have hr1 : 20 * zToR (zMulHi ekZ dHiZ) ≤ 1 / 10 := by
        have hc : 20 * zMulHi ekZ dHiZ ≤ 7010000 := by decide +kernel
        have : ((20 * zMulHi ekZ dHiZ : ℤ) : ℝ) ≤ 7010000 := by exact_mod_cast hc
        unfold zToR zScale; push_cast at this; linarith
      have hr2 : zToR deltaHiZ + 4 * zToR (zMulHi ekZ dHiZ) ≤ 1 / 10 := by
        have hc : deltaHiZ + 4 * zMulHi ekZ dHiZ ≤ 7010000 := by decide +kernel
        have : ((deltaHiZ + 4 * zMulHi ekZ dHiZ : ℤ) : ℝ) ≤ 7010000 := by exact_mod_cast hc
        unfold zToR zScale; push_cast at this; linarith
      have hle_out := (hca.2.trans ((w.speaker r).asked_mono (by omega))).trans hlt_sw.le
      linarith
    have ht_le : tCap ≤ w.source.handed b_ref :=
      ((PathSample.captureAt_strictMono θ ω hreg dep).monotone
        (by change b_ref * Bc ≤ (b_ref + 1) * Bc - 1
            have hBc_pos : 0 < Bc := hB
            have : b_ref * Bc + 1 ≤ (b_ref + 1) * Bc := by rw [Nat.succ_mul]; omega
            omega)).trans hca.1
    have hsubH := (StreamingWorld.clockAdvance_sub_bounds
      (PathSample.continuous_hostLogRateAt θ ω hreg dep.sender)
      (PathSample.abs_hostLogRateAt_le θ ω dep.sender) ht_le).2
    have hek2 : Real.exp maxClockLogRate ≤ 2 := by
      have hc : ekZ ≤ 2 * zScale := by decide +kernel
      have hr : (ekZ : ℝ) ≤ 2 * (zScale : ℝ) := by exact_mod_cast hc
      exact hek.trans ((div_le_iff₀ zScale_pos_real).mpr hr)
    have hnn_e : 0 ≤ 9 / 1000 + qC / 2 + zToR epsPbZ + zToR epsLinZ := by
      have h2 : (0 : ℝ) ≤ zToR epsPbZ := div_nonneg
        (by exact_mod_cast (by decide +kernel : (0 : ℤ) ≤ epsPbZ)) zScale_pos_real.le
      have h3 : (0 : ℝ) ≤ zToR epsLinZ := div_nonneg
        (by exact_mod_cast (by decide +kernel : (0 : ℤ) ≤ epsLinZ)) zScale_pos_real.le
      have h4 := PathSample.logNorm_pos (Real.log (1 / 2000)) (1 / 2) (θ (.devQuantStepG none))
      linarith
    change PathSample.hostReading θ ω dep.sender (w.source.handed b_ref) - _ ≤ _
    unfold PathSample.hostReading at *; nlinarith
  exact ⟨eS, capRead, htgt_eq, heS_slope, hΔt_lo, hΔt_hi, heS_lo, heS_hi, hcapR_lo, hcapR_hi⟩

private theorem two_one_sub_exp_neg_le :
    2 * (1 - Real.exp (-maxClockLogRate)) ≤ Real.exp (2 * maxClockLogRate) - 1 := by
  have hek_p := Real.exp_pos maxClockLogRate
  have hsq : 0 ≤ (Real.exp maxClockLogRate - 1) ^ 2 * (Real.exp maxClockLogRate + 2) := by
    positivity
  have hinv : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : Real.exp (2 * maxClockLogRate)
      = Real.exp maxClockLogRate * Real.exp maxClockLogRate := by
    rw [show 2 * maxClockLogRate = maxClockLogRate + maxClockLogRate by ring, Real.exp_add]
  nlinarith

private theorem unifiedClampBlockTarget_some_le {rate u maxLat : ℝ}
    {capRef : Option (ℕ × ℝ × ℝ)} {kL first k : ℕ} {xL : ℝ} {rawTgt : ℕ → ℝ}
    (hu0 : 0 ≤ u) (hr0_nn : 0 ≤ rawTgt first) (hr0_le : rawTgt first ≤ rawTgt k)
    (hcap_neg : (k : ℝ) - (first : ℝ) - rate / 2 < 0) :
    let v := unifiedClampBlockTarget rate u maxLat capRef (some (kL, xL)) first rawTgt k
    v ≤ rawTgt k ∨ v < xL + 1 + u := by
  have haux : ∀ anchor : ℝ,
      (anchor = xL + 1 ∨ anchor = max (xL + 1 + u) (max 0 (rawTgt first))) →
      let w := max (anchor + ((k : ℝ) - (first : ℝ)) - rate / 2)
        (min (anchor + ((k : ℝ) - (first : ℝ)) + rate / 2) (rawTgt k))
      w ≤ rawTgt k ∨ w < xL + 1 + u := by
    intro anchor hanc w
    by_cases hle : w ≤ rawTgt k
    · exact Or.inl hle
    · right; push Not at hle
      have hmn_le : min (anchor + ((k : ℝ) - (first : ℝ)) + rate / 2) (rawTgt k) ≤ rawTgt k :=
        min_le_right _ _
      have hpred_gt : rawTgt k < anchor + ((k : ℝ) - (first : ℝ)) - rate / 2 := by
        by_contra hng; push Not at hng
        exact absurd (max_le hng hmn_le) (not_le.mpr hle)
      have hanch_gt : rawTgt k < anchor := by linarith only [hpred_gt, hcap_neg]
      have hanch_le : anchor ≤ xL + 1 + u := by
        rcases hanc with rfl | rfl
        · linarith only [hu0]
        · rw [max_eq_right hr0_nn] at hanch_gt ⊢
          by_cases hcmp : rawTgt first ≤ xL + 1 + u
          · exact max_le le_rfl hcmp
          · exfalso; push Not at hcmp
            rw [max_eq_right hcmp.le] at hanch_gt
            linarith only [hr0_le, hanch_gt]
      exact max_lt (by linarith only [hanch_le, hcap_neg])
        (lt_of_le_of_lt hmn_le (by linarith only [hanch_gt, hanch_le]))
  unfold unifiedClampBlockTarget; dsimp only
  split_ifs
  · exact haux (xL + 1) (Or.inl rfl)
  · exact haux (max (xL + 1 + u) (max 0 (rawTgt first))) (Or.inr rfl)

private theorem local_spk_cap_raw_bounds {dep : Deployment H R} {lookahead : ℕ+} {c : Weights}
    {u adaptTime : ℝ} {ermWindow : ℕ} (hC : LocalPlayContract dep lookahead u)
    (hw : LocalWeightOk c)
    (p : UnifiedSpace H R) {r : Fin R} {b n b_ref k : ℕ}
    (hk : k ∈ ((unifiedWorld dep p).speaker r).block b)
    (hb : (localS dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).askedNext r = b)
    (hClk : ClkOk dep r p) (hm : mStart dep r p ≤ b / 20) (hST : SafeTarget dep r p b)
    (hbref_eq : b_ref = bRefAt dep r p b) (hbref_lt : b_ref < hNAt dep r p b)
    (hbref_lo : capIdx0 dep r p (20 * (b / 20)) - 3 ≤ b_ref)
    (hbref_hi : b_ref ≤ capIdx0 dep r p (20 * (b / 20)) + 23)
    (hbref_lo2 : capIdx0 dep r p b - 3 ≤ b_ref)
    (hinv_ref : ∃ capRead,
      (localSt dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).capRef
        = some (b_ref * dep.devBlockSize none, capRead,
            (unifiedWorld dep p).target (b_ref * dep.devBlockSize none))
      ∧ (localSt dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).capRefRx
          = ((unifiedWorld dep p).clock dep.sender).read ((unifiedWorld dep p).source.handed b_ref)
      ∧ let Dc := (dep.devBlockSize none : ℝ) / dep.rate
        ∃ slow : List (ℕ × ℝ),
        ∀ e, (deviceFilterWithSlow 131
            (paramsOfDeployment dep lookahead c u adaptTime ermWindow).capSlowStride
            (gateTol physRateBound 131 Dc) Dc
            (deviceRing 262
              (fun j => ((unifiedWorld dep p).clock dep.sender).read
                ((unifiedWorld dep p).source.handed j))
              (localCapSafeRep dep (unifiedWorld dep p)) b_ref) slow).1 = some e →
          capRead = max
            ((localSt dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).capRefRx
              - 2 * (UnifiedConfig.ofDeployment dep).capBufDur)
            (min (localSt dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).capRefRx
              (e.readAt dep.rate Dc (b_ref * dep.devBlockSize none)))) :
    let w := unifiedWorld dep p; let θ := extractHyper p.1; let ω := extractDyn p.2
    let st := localSt dep lookahead c u adaptTime ermWindow w n
    let now := (w.clock dep.sender).read ((w.speaker r).asked b)
    let tgt := unifiedAskedTarget dep lookahead c u adaptTime ermWindow dep.sender st now r
      ((w.speaker r).block b) ((w.speaker r).reported b)
    let Bc := dep.devBlockSize none
    let Bs := dep.devBlockSize (some (dep.device r))
    let Ds := (Bs : ℝ) / dep.rate
    let up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
    ∃ (eS : DevEst ℝ) (capR : ℝ),
      let rawTgt : ℕ → ℝ := fun j => (b_ref * Bc : ℝ)
        + (eS.readAt dep.rate Ds j - capR
          - max 0 (min (unifiedBaseTarget up.base (w.target (b_ref * Bc)) + st.excess r)
              up.base.maxLat)) * dep.rate
      (∀ j, tgt j = unifiedClampBlockTarget dep.rate u up.base.maxLat st.capRef
          (st.lastPlayed r) (b * Bs) rawTgt j)
        ∧ (-(1 / 1000 : ℝ) ≤ eS.devSlope ∧ eS.devSlope ≤ 1 / 1000)
        ∧ (b_ref * Bc : ℝ) - (105 / 10) * dep.rate ≤ rawTgt k
        ∧ 0 ≤ rawTgt k
        ∧ PathSample.captureAt θ ω dep ⌊rawTgt k⌋₊
            ≤ PathSample.outAt θ ω dep r k - zToR deltaHiZ
              - Real.exp maxClockLogRate * (((lookahead : ℕ) + 3 : ℝ) / dep.rate) := by
  intro w θ ω st now tgt
  set Bc := dep.devBlockSize none; set Bs := dep.devBlockSize (some (dep.device r))
  set Ds := (Bs : ℝ) / dep.rate
  set up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
  set hrate := dep.rate_pos; have hreg := extractRegular p.1 p.2
  have hInv := localRunInv_all (c := c) (adaptTime := adaptTime) (ermWindow := ermWindow) hC p n
  have hcp2 : 3400 ≤ capIdx0 dep r p (20 * (b / 20)) :=
    (capIdx_props hC r p hm (show 20 * (b / 20) ≤ b by omega)
      (show b ≤ 20 * (b / 20) + 19 by omega)).2.1
  obtain ⟨eS, capR, htgt_eq, heS_slope, hΔt_lo, hΔt_hi, heS_lo, heS_hi, hcapR_lo, hcapR_hi⟩ :=
    local_read_diff_bounds hC p hk hb hClk hm hST hbref_eq hbref_lt hbref_lo hbref_hi hbref_lo2
      hinv_ref
  let rawTgt : ℕ → ℝ := fun j => (b_ref * Bc : ℝ)
    + (eS.readAt dep.rate Ds j - capR
      - max 0 (min (unifiedBaseTarget up.base (w.target (b_ref * Bc)) + st.excess r)
          up.base.maxLat)) * dep.rate
  set outR := eS.readAt dep.rate Ds k
  set qC := PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (θ (.devQuantStepG none))
  set qS := PathSample.logNorm (Real.log (1 / 2000)) (1 / 2)
    (θ (.devQuantStepG (some (dep.device r))))
  set tOut := PathSample.outAt θ ω dep r k
  set tCap := PathSample.captureAt θ ω dep (b_ref * Bc); set Δt := tOut - tCap
  have hTgt := hST.1.2.2.2.1
  have htgt_bds := hTgt.2 b_ref (Finset.mem_Icc.mpr ⟨hbref_lo, hbref_hi⟩)
  have hwtgt_eq : w.target (b_ref * Bc) = PathSample.targetLatencyAt θ tCap := rfl
  have hex_bds := hInv.hexcess r
  have hmaxLat : up.base.maxLat = 10 := by
    unfold up paramsOfDeployment deriveUnifiedParams UnifiedConfig.ofDeployment
    norm_num
  have hqC_pos : 0 < qC := PathSample.logNorm_pos _ _ _
  have hqS_pos : 0 < qS := PathSample.logNorm_pos _ _ _
  have hlBase_nn : 0 ≤ zToR lBaseZ := by
    have hc : (0 : ℤ) ≤ lBaseZ := by decide +kernel
    exact div_nonneg (by exact_mod_cast hc) zScale_pos_real.le
  have htgt_nn_w : 0 ≤ w.target (b_ref * Bc) := by
    rw [hwtgt_eq]; linarith [htgt_bds.1, hqC_pos, hqS_pos, hlBase_nn]
  have hbase_bds := unifiedBaseTarget_local_bounds (dep := dep) (lookahead := lookahead)
    (u := u) (adaptTime := adaptTime) (ermWindow := ermWindow) hw htgt_nn_w
  have he2 : Real.exp 2 ≤ 75 / 10 := by
    have h1 := zExpHi_ge (x := 2 * zScale) (by unfold zScale; decide)
    have h2 : zExpHi (2 * zScale) ≤ 750000000 := by decide +kernel
    rw [show zToR (2 * zScale) = 2 by unfold zToR zScale; norm_num] at h1
    have h3 : zToR (zExpHi (2 * zScale)) ≤ 75 / 10 := by
      have hr : (zExpHi (2 * zScale) : ℝ) ≤ 750000000 := by exact_mod_cast h2
      unfold zToR; rw [show (zScale : ℝ) = 100000000 by unfold zScale; norm_num]; linarith
    linarith
  have hqC : qC ≤ 375 / 100000 := by
    unfold qC PathSample.logNorm; rw [Real.exp_add, Real.exp_log (by norm_num)]
    have hm := Real.exp_le_exp.mpr (show (1 / 2 : ℝ) * θ (.devQuantStepG none) ≤ 2 by
      linarith [(le_max_left _ _).trans hTgt.1])
    linarith [mul_le_mul_of_nonneg_left (hm.trans he2) (by norm_num : (0 : ℝ) ≤ 1 / 2000)]
  have hqS : qS ≤ 375 / 100000 := by
    unfold qS PathSample.logNorm; rw [Real.exp_add, Real.exp_log (by norm_num)]
    have hm := Real.exp_le_exp.mpr (show (1 / 2 : ℝ) * θ (.devQuantStepG (some (dep.device r)))
      ≤ 2 by linarith [(le_max_right _ _).trans hTgt.1])
    linarith [mul_le_mul_of_nonneg_left (hm.trans he2) (by norm_num : (0 : ℝ) ≤ 1 / 2000)]
  have hlBase_le1 : zToR lBaseZ ≤ 1 := by
    have hc : lBaseZ ≤ zScale := by decide +kernel
    have hr : (lBaseZ : ℝ) ≤ (zScale : ℝ) := by exact_mod_cast hc
    unfold zToR; exact (div_le_one zScale_pos_real).mpr hr
  have hlvl_lo : zToR lBaseZ - 1 / 10000 + (qC + qS) / 2
      ≤ max 0 (min (unifiedBaseTarget up.base (w.target (b_ref * Bc)) + st.excess r)
          up.base.maxLat) := by
    refine le_trans (le_min ?_ ?_) (le_max_right _ _)
    · rw [hwtgt_eq] at hbase_bds ⊢; linarith [htgt_bds.1, hex_bds.1, hbase_bds.1]
    · rw [hmaxLat]; linarith [hlBase_le1, hqC, hqS]
  have hlvl_hi : max 0 (min (unifiedBaseTarget up.base (w.target (b_ref * Bc)) + st.excess r)
      up.base.maxLat) ≤ 10 := by
    rw [hmaxLat]; exact max_le (by norm_num) (min_le_right _ _)
  have hek := exp_emk_bounds.2.1; have hemk := exp_emk_bounds.1; have he2k := exp_emk_bounds.2.2.2
  have hze : 0 ≤ zToR ekZ := div_nonneg (by exact_mod_cast (by decide +kernel : (0 : ℤ) ≤ ekZ))
    zScale_pos_real.le
  have hΔt_abs : |Δt|
      ≤ max (zToR deltaHiZ + 4 * zToR (zMulHi ekZ dHiZ)) (20 * zToR (zMulHi ekZ dHiZ)) := by
    have hmr := le_max_right (zToR deltaHiZ + 4 * zToR (zMulHi ekZ dHiZ))
      (20 * zToR (zMulHi ekZ dHiZ))
    rw [abs_le]; exact ⟨by linarith, hΔt_hi.trans (le_max_left _ _)⟩
  have hhr_sub := hostReading_sub_err_le θ ω hreg dep.sender tCap tOut
  have hraw_lo : (b_ref * Bc : ℝ) - (105 / 10) * dep.rate ≤ rawTgt k := by
    have hlin : zToR epsLinZ ≤ 7 / 10000 := by
      have hc : epsLinZ ≤ 70000 := by decide +kernel
      have : (epsLinZ : ℝ) ≤ 70000 := by exact_mod_cast hc
      unfold zToR zScale; linarith
    have hpb : zToR epsPbZ = 45 / 100000 := by unfold zToR epsPbZ zScale; norm_num
    have habs_le : |Δt| ≤ 701 / 10000 := by
      have hc1 : 20 * zMulHi ekZ dHiZ ≤ 7010000 := by decide +kernel
      have hc2 : deltaHiZ + 4 * zMulHi ekZ dHiZ ≤ 7010000 := by decide +kernel
      have hr1 : 20 * zToR (zMulHi ekZ dHiZ) ≤ 701 / 10000 := by
        have : ((20 * zMulHi ekZ dHiZ : ℤ) : ℝ) ≤ 7010000 := by exact_mod_cast hc1
        unfold zToR zScale; push_cast at this; linarith
      have hr2 : zToR deltaHiZ + 4 * zToR (zMulHi ekZ dHiZ) ≤ 701 / 10000 := by
        have : ((deltaHiZ + 4 * zMulHi ekZ dHiZ : ℤ) : ℝ) ≤ 7010000 := by exact_mod_cast hc2
        unfold zToR zScale; push_cast at this; linarith
      exact hΔt_abs.trans (max_le hr2 hr1)
    have hek_sub : Real.exp maxClockLogRate - 1 ≤ 6 / 10000 := by
      have hc : ekZ ≤ 100060000 := by decide +kernel
      have : (ekZ : ℝ) ≤ 100060000 := by exact_mod_cast hc
      unfold zToR zScale at hek; linarith
    have hhr_g : PathSample.hostReading θ ω dep.sender tOut
        - PathSample.hostReading θ ω dep.sender tCap ≥ -(71 / 1000) := by
      have := mul_le_mul hek_sub habs_le (abs_nonneg _) (by norm_num)
      linarith [(abs_le.mp hhr_sub).1, (abs_le.mp habs_le).1]
    dsimp only [rawTgt]; nlinarith [heS_lo, hcapR_hi]
  have hraw_nn : 0 ≤ rawTgt k := by
    have hbref_ge : (3397 : ℝ) ≤ (b_ref : ℝ) := by exact_mod_cast (show 3397 ≤ b_ref by omega)
    have hBc_ge : (33 / 10000) * dep.rate ≤ (Bc : ℝ) := by
      have := hC.hcapDur_lo; rwa [le_div_iff₀ hrate] at this
    nlinarith
  have hread_hi : outR - capR
      ≤ Δt + (Real.exp maxClockLogRate - 1) * |Δt|
        + 2 * (zToR epsLinZ + zToR epsGpZ + zToR epsPbZ) + (qC + qS) / 2 := by
    linarith [(abs_le.mp hhr_sub).2, heS_hi, hcapR_lo]
  set A := zToR (zMulHi e2kZ (ldHiZ + 2 * dHiZ)) + zToR (zMulHi ekZ dCapZ)
    + zToR (zMulHi ekZ epsLaZ) + zToR extraLinZ
  have hA_eq : zToR lBaseZ - 1 / 10000 = A + 2 * (zToR epsLinZ + zToR epsGpZ + zToR epsPbZ) := by
    have h10000 : zToR (zScale / 10000) = 1 / 10000 := by unfold zToR zScale; norm_num
    have hlB : zToR lBaseZ = A + 2 * (zToR epsLinZ + zToR epsGpZ + zToR epsPbZ)
        + zToR (zScale / 10000) := by unfold lBaseZ A zToR; push_cast; ring
    linarith
  have hs_le : (rawTgt k - (b_ref * Bc : ℝ)) / dep.rate
      ≤ Δt + (Real.exp maxClockLogRate - 1) * |Δt| - A := by
    dsimp only [rawTgt]; rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hrate.ne']; linarith
  have hex_ge : Real.exp maxClockLogRate * (Real.exp (2 * maxClockLogRate) - 1) * |Δt|
      ≤ zToR extraLinZ := by
    have he2' : Real.exp (2 * maxClockLogRate) - 1 ≤ zToR (e2kZ - zScale) := by
      rw [show zToR (e2kZ - zScale) = zToR e2kZ - 1 by
        unfold zToR; push_cast; rw [sub_div, div_self zScale_pos_real.ne']]
      linarith
    have h2k0 : (0 : ℝ) ≤ 2 * maxClockLogRate := by unfold maxClockLogRate; norm_num
    have h1 : Real.exp maxClockLogRate * (Real.exp (2 * maxClockLogRate) - 1)
        ≤ zToR (zMulHi ekZ (e2kZ - zScale)) :=
      (mul_le_mul hek he2' (by linarith [Real.one_le_exp h2k0]) hze).trans (zMulHi_ge _ _)
    have h2 : |Δt| ≤ zToR (max (deltaHiZ + 4 * zMulHi ekZ dHiZ) (20 * zMulHi ekZ dHiZ)) := by
      have hmax : max (deltaHiZ + 4 * zMulHi ekZ dHiZ) (20 * zMulHi ekZ dHiZ)
          = 20 * zMulHi ekZ dHiZ := by decide +kernel
      have hle_m : deltaHiZ + 4 * zMulHi ekZ dHiZ ≤ 20 * zMulHi ekZ dHiZ := by decide +kernel
      have hle_r : zToR deltaHiZ + 4 * zToR (zMulHi ekZ dHiZ) ≤ 20 * zToR (zMulHi ekZ dHiZ) := by
        have hr : ((deltaHiZ + 4 * zMulHi ekZ dHiZ : ℤ) : ℝ) / zScale
            ≤ ((20 * zMulHi ekZ dHiZ : ℤ) : ℝ) / zScale :=
          div_le_div_of_nonneg_right (by exact_mod_cast hle_m) zScale_pos_real.le
        unfold zToR; push_cast at hr; rw [add_div, mul_div_assoc, mul_div_assoc] at hr; linarith
      rw [hmax, show zToR (20 * zMulHi ekZ dHiZ) = 20 * zToR (zMulHi ekZ dHiZ) by
        unfold zToR; push_cast; ring]
      exact hΔt_abs.trans (max_le hle_r le_rfl)
    exact (mul_le_mul h1 h2 (abs_nonneg _)
      (by have : (0 : ℤ) ≤ zMulHi ekZ (e2kZ - zScale) := by decide +kernel
          exact div_nonneg (by exact_mod_cast this) zScale_pos_real.le)).trans (zMulHi_ge _ _)
  have hA_low : zToR deltaHiZ
        + Real.exp maxClockLogRate * (((lookahead : ℕ) + 3 : ℝ) / dep.rate)
        + (Real.exp (2 * maxClockLogRate) - 1) * |Δt|
      ≤ Real.exp (-maxClockLogRate) * A := by
    have hla : Real.exp maxClockLogRate * (((lookahead : ℕ) + 3 : ℝ) / dep.rate)
        ≤ zToR (zMulHi ekZ ((zScale + 6999) / 7000)) := by
      have h1' : (((lookahead : ℕ) + 3 : ℝ) / dep.rate) ≤ 1 / 7000 :=
        (div_le_iff₀ hrate).mpr (by linarith [hC.hlookahead])
      exact (mul_le_mul hek (h1'.trans (by unfold zToR zScale; norm_num))
        (div_nonneg (by positivity) hrate.le) hze).trans (zMulHi_ge _ _)
    have hc : deltaHiZ + zMulHi ekZ ((zScale + 6999) / 7000)
        ≤ zMulLo emkZ (zMulHi e2kZ (ldHiZ + 2 * dHiZ) + zMulHi ekZ dCapZ + zMulHi ekZ epsLaZ) := by
      decide +kernel
    have hnn : (0 : ℤ) ≤ zMulHi e2kZ (ldHiZ + 2 * dHiZ) + zMulHi ekZ dCapZ + zMulHi ekZ epsLaZ := by
      decide +kernel
    have hsum : zToR (deltaHiZ + zMulHi ekZ ((zScale + 6999) / 7000))
        ≤ Real.exp (-maxClockLogRate)
          * zToR (zMulHi e2kZ (ldHiZ + 2 * dHiZ) + zMulHi ekZ dCapZ + zMulHi ekZ epsLaZ) :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hc) zScale_pos_real.le).trans
        ((zMulLo_le _ _).trans (mul_le_mul_of_nonneg_right hemk
          (div_nonneg (by exact_mod_cast hnn) zScale_pos_real.le)))
    have hsum1 : zToR (deltaHiZ + zMulHi ekZ ((zScale + 6999) / 7000))
        = zToR deltaHiZ + zToR (zMulHi ekZ ((zScale + 6999) / 7000)) := by
      unfold zToR; push_cast; ring
    have hsum2 : zToR (zMulHi e2kZ (ldHiZ + 2 * dHiZ) + zMulHi ekZ dCapZ + zMulHi ekZ epsLaZ)
        = zToR (zMulHi e2kZ (ldHiZ + 2 * dHiZ)) + zToR (zMulHi ekZ dCapZ)
          + zToR (zMulHi ekZ epsLaZ) := by unfold zToR; push_cast; ring
    have h3 : (Real.exp (2 * maxClockLogRate) - 1) * |Δt|
        ≤ Real.exp (-maxClockLogRate) * zToR extraLinZ := by
      have := mul_le_mul_of_nonneg_left hex_ge (Real.exp_pos (-maxClockLogRate)).le
      rwa [← mul_assoc, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
    rw [hsum1, hsum2] at hsum; dsimp only [A]; linarith
  have hcap_raw : PathSample.captureAt θ ω dep ⌊rawTgt k⌋₊
      ≤ PathSample.outAt θ ω dep r k - zToR deltaHiZ
        - Real.exp maxClockLogRate * (((lookahead : ℕ) + 3 : ℝ) / dep.rate) := by
    have hfl_le : (⌊rawTgt k⌋₊ : ℝ) ≤ rawTgt k := Nat.floor_le hraw_nn
    by_cases hcmp : b_ref * Bc ≤ ⌊rawTgt k⌋₊
    · have hsub := (unifiedWorld_capture_sub_bounds dep p hcmp).2
      change PathSample.captureAt θ ω dep ⌊rawTgt k⌋₊ - tCap ≤ _ at hsub
      rw [Nat.cast_mul] at hsub
      have hdiff := (div_le_div_of_nonneg_right (show (⌊rawTgt k⌋₊ : ℝ) - (b_ref * Bc : ℝ)
        ≤ rawTgt k - (b_ref * Bc : ℝ) by linarith) hrate.le).trans hs_le
      have hA_nn : 0 ≤ A := by
        have hc : (0 : ℤ) ≤ zMulHi e2kZ (ldHiZ + 2 * dHiZ) + zMulHi ekZ dCapZ
            + zMulHi ekZ epsLaZ + extraLinZ := by decide +kernel
        rw [show A = zToR (zMulHi e2kZ (ldHiZ + 2 * dHiZ) + zMulHi ekZ dCapZ
            + zMulHi ekZ epsLaZ + extraLinZ) by unfold A zToR; push_cast; ring]
        exact div_nonneg (by exact_mod_cast hc) zScale_pos_real.le
      have he_le : Real.exp (-maxClockLogRate) ≤ Real.exp maxClockLogRate :=
        Real.exp_le_exp.mpr (by unfold maxClockLogRate; norm_num)
      have hpos1 : 0 ≤ Real.exp maxClockLogRate - 1 := by
        have : (0 : ℝ) ≤ maxClockLogRate := by unfold maxClockLogRate; norm_num
        linarith [Real.one_le_exp this]
      have hsq : Real.exp maxClockLogRate * (Real.exp maxClockLogRate - 1)
          + (Real.exp maxClockLogRate - 1) = Real.exp (2 * maxClockLogRate) - 1 := by
        rw [show 2 * maxClockLogRate = maxClockLogRate + maxClockLogRate by ring, Real.exp_add]
        ring
      have hstep := hsub.trans (mul_le_mul_of_nonneg_left hdiff (Real.exp_pos _).le)
      have hΔ : Real.exp maxClockLogRate * Δt - Δt ≤ (Real.exp maxClockLogRate - 1) * |Δt| := by
        have h1' := mul_le_mul_of_nonneg_left (le_abs_self Δt) hpos1
        linarith only [h1']
      have hA_cmp : Real.exp (-maxClockLogRate) * A ≤ Real.exp maxClockLogRate * A :=
        mul_le_mul_of_nonneg_right he_le hA_nn
      have hmul : Real.exp maxClockLogRate * (Δt + (Real.exp maxClockLogRate - 1) * |Δt| - A)
          ≤ Δt + (Real.exp (2 * maxClockLogRate) - 1) * |Δt| - Real.exp (-maxClockLogRate) * A := by
        have h1' : Real.exp maxClockLogRate * (Δt + (Real.exp maxClockLogRate - 1) * |Δt| - A)
            = Real.exp maxClockLogRate * Δt
              + (Real.exp maxClockLogRate * (Real.exp maxClockLogRate - 1)) * |Δt|
              - Real.exp maxClockLogRate * A := by ring
        have h2' : (Real.exp maxClockLogRate * (Real.exp maxClockLogRate - 1)) * |Δt|
              + (Real.exp maxClockLogRate - 1) * |Δt|
            = (Real.exp (2 * maxClockLogRate) - 1) * |Δt| := by
          rw [← add_mul, hsq]
        linarith only [h1', h2', hΔ, hA_cmp]
      linarith only [hstep, hmul, hA_low]
    · have hsub := (unifiedWorld_capture_sub_bounds dep p (le_of_not_ge hcmp)).1
      change _ ≤ tCap - PathSample.captureAt θ ω dep ⌊rawTgt k⌋₊ at hsub
      rw [Nat.cast_mul] at hsub
      have hdiff := (div_le_div_of_nonneg_right (show (⌊rawTgt k⌋₊ : ℝ) - (b_ref * Bc : ℝ)
        ≤ rawTgt k - (b_ref * Bc : ℝ) by linarith) hrate.le).trans hs_le
      have h1m : 0 ≤ 1 - Real.exp (-maxClockLogRate) := by
        have : -maxClockLogRate ≤ 0 := by unfold maxClockLogRate; norm_num
        linarith [Real.exp_le_one_iff.mpr this]
      have hid := two_one_sub_exp_neg_le
      have hterm : Real.exp (-maxClockLogRate) * (Real.exp maxClockLogRate - 1)
          = 1 - Real.exp (-maxClockLogRate) := by
        rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      have hstep := mul_le_mul_of_nonneg_left
        (show -(Δt + (Real.exp maxClockLogRate - 1) * |Δt| - A)
        ≤ ((b_ref * Bc : ℝ) - (⌊rawTgt k⌋₊ : ℝ)) / dep.rate by
          rw [show ((b_ref * Bc : ℝ) - (⌊rawTgt k⌋₊ : ℝ)) / dep.rate
            = -(((⌊rawTgt k⌋₊ : ℝ) - (b_ref * Bc : ℝ)) / dep.rate) by ring]
          linarith only [hdiff]) (Real.exp_pos (-maxClockLogRate)).le
      have hneg : Real.exp (-maxClockLogRate) * Δt - Δt
          ≤ (1 - Real.exp (-maxClockLogRate)) * |Δt| := by
        have h1' := mul_le_mul_of_nonneg_left (neg_le_abs Δt) h1m
        linarith only [h1']
      have hmul2 : Real.exp (-maxClockLogRate) * (Δt + (Real.exp maxClockLogRate - 1) * |Δt| - A)
          ≤ Δt + (Real.exp (2 * maxClockLogRate) - 1) * |Δt| - Real.exp (-maxClockLogRate) * A := by
        have hmid : 2 * (1 - Real.exp (-maxClockLogRate)) * |Δt|
            ≤ (Real.exp (2 * maxClockLogRate) - 1) * |Δt| :=
          mul_le_mul_of_nonneg_right hid (abs_nonneg _)
        have hexp : Real.exp (-maxClockLogRate) * (Δt + (Real.exp maxClockLogRate - 1) * |Δt| - A)
            = Real.exp (-maxClockLogRate) * Δt + (1 - Real.exp (-maxClockLogRate)) * |Δt|
              - Real.exp (-maxClockLogRate) * A := by
          rw [mul_sub, mul_add, ← mul_assoc, hterm]
        linarith
      linarith
  exact ⟨eS, capR, htgt_eq, heS_slope, hraw_lo, hraw_nn, hcap_raw⟩

private theorem local_spk_cap_filter_bounds {dep : Deployment H R} {lookahead : ℕ+} {c : Weights}
    {u adaptTime : ℝ} {ermWindow : ℕ} (hC : LocalPlayContract dep lookahead u)
    (hw : LocalWeightOk c)
    (p : UnifiedSpace H R) {r : Fin R} {b n b_ref k : ℕ}
    (hk : k ∈ ((unifiedWorld dep p).speaker r).block b)
    (hb : (localS dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).askedNext r = b)
    (hClk : ClkOk dep r p) (hm : mStart dep r p ≤ b / 20) (hST : SafeTarget dep r p b)
    (hbref_eq : b_ref = bRefAt dep r p b) (hbref_lt : b_ref < hNAt dep r p b)
    (hbref_lo : capIdx0 dep r p (20 * (b / 20)) - 3 ≤ b_ref)
    (hbref_hi : b_ref ≤ capIdx0 dep r p (20 * (b / 20)) + 23)
    (hbref_lo2 : capIdx0 dep r p b - 3 ≤ b_ref)
    (hinv_ref : ∃ capRead,
      (localSt dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).capRef
        = some (b_ref * dep.devBlockSize none, capRead,
            (unifiedWorld dep p).target (b_ref * dep.devBlockSize none))
      ∧ (localSt dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).capRefRx
          = ((unifiedWorld dep p).clock dep.sender).read ((unifiedWorld dep p).source.handed b_ref)
      ∧ let Dc := (dep.devBlockSize none : ℝ) / dep.rate
        ∃ slow : List (ℕ × ℝ),
        ∀ e, (deviceFilterWithSlow 131
            (paramsOfDeployment dep lookahead c u adaptTime ermWindow).capSlowStride
            (gateTol physRateBound 131 Dc) Dc
            (deviceRing 262
              (fun j => ((unifiedWorld dep p).clock dep.sender).read
                ((unifiedWorld dep p).source.handed j))
              (localCapSafeRep dep (unifiedWorld dep p)) b_ref) slow).1 = some e →
          capRead = max
            ((localSt dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).capRefRx
              - 2 * (UnifiedConfig.ofDeployment dep).capBufDur)
            (min (localSt dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).capRefRx
              (e.readAt dep.rate Dc (b_ref * dep.devBlockSize none)))) :
    let w := unifiedWorld dep p; let θ := extractHyper p.1; let ω := extractDyn p.2
    let st := localSt dep lookahead c u adaptTime ermWindow w n
    let now := (w.clock dep.sender).read ((w.speaker r).asked b)
    let tgt := unifiedAskedTarget dep lookahead c u adaptTime ermWindow dep.sender st now r
      ((w.speaker r).block b) ((w.speaker r).reported b)
    ∃ rVal : ℝ,
      (b_ref * dep.devBlockSize none : ℝ) - (106 / 10) * dep.rate ≤ tgt k
        ∧ 0 ≤ tgt k
        ∧ 0 ≤ rVal
        ∧ PathSample.captureAt θ ω dep ⌊rVal⌋₊
            ≤ PathSample.outAt θ ω dep r k - zToR deltaHiZ
              - Real.exp maxClockLogRate * (((lookahead : ℕ) + 3 : ℝ) / dep.rate)
        ∧ (st.lastPlayed r = none → tgt k ≤ rVal)
        ∧ (∀ kL xL, st.lastPlayed r = some (kL, xL) →
            tgt k ≤ rVal ∨ tgt k < xL + 1 + u) := by
  intro w θ ω st now tgt
  set Bc := dep.devBlockSize none; set Bs := dep.devBlockSize (some (dep.device r))
  set Ds := (Bs : ℝ) / dep.rate; set hrate := dep.rate_pos
  set up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
  obtain ⟨eS, capR, htgt_eq, heS_slope, hraw_lo, hraw_nn, hcap_raw⟩ :=
    local_spk_cap_raw_bounds hC hw p hk hb hClk hm hST hbref_eq hbref_lt hbref_lo hbref_hi
      hbref_lo2 hinv_ref
  set rawTgt : ℕ → ℝ := fun j => (b_ref * Bc : ℝ)
    + (eS.readAt dep.rate Ds j - capR
      - max 0 (min (unifiedBaseTarget up.base (w.target (b_ref * Bc)) + st.excess r)
          up.base.maxLat)) * dep.rate
  set r0 : ℝ := rawTgt (b * Bs)
  set rk : ℝ := rawTgt k
  have hcp2 : 3400 ≤ capIdx0 dep r p (20 * (b / 20)) :=
    (capIdx_props hC r p hm (show 20 * (b / 20) ≤ b by omega)
      (show b ≤ 20 * (b / 20) + 19 by omega)).2.1
  have hmaxLat : up.base.maxLat = 10 := by
    unfold up paramsOfDeployment deriveUnifiedParams UnifiedConfig.ofDeployment
    norm_num
  have hk_bds := (mem_block_iff (w.speaker r) b k).mp hk
  have hk_ge : ((b * Bs : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_bds.1
  have hk_diff_lt : (k : ℝ) - ((b * Bs : ℕ) : ℝ) ≤ (Bs : ℝ) := by
    have h1 : k ≤ b * Bs + Bs := by
      have : k < (b + 1) * Bs := hk_bds.2; rw [Nat.add_mul, one_mul] at this; omega
    have h2 : (k : ℝ) ≤ ((b * Bs : ℕ) : ℝ) + (Bs : ℝ) := by exact_mod_cast h1
    linarith only [h2]
  have hBs_le : (Bs : ℝ) ≤ (7 / 2000) * dep.rate := (div_le_iff₀ hrate).mp (hC.houtDur_hi r)
  have hraw_diff : rk - r0 = (1 + eS.devSlope) * ((k : ℝ) - ((b * Bs : ℕ) : ℝ)) := by
    dsimp only [rk, r0, rawTgt]; unfold DevEst.readAt; field_simp [hrate.ne']; ring
  have hr0_le_rk : r0 ≤ rk := by
    have h1 : 0 ≤ (1 + eS.devSlope) * ((k : ℝ) - ((b * Bs : ℕ) : ℝ)) :=
      mul_nonneg (by linarith only [heS_slope.1]) (by linarith only [hk_ge])
    linarith only [hraw_diff, h1]
  have hr0_lo : (b_ref * Bc : ℝ) - (106 / 10) * dep.rate ≤ r0 := by
    have h2 : (1 + eS.devSlope) * ((k : ℝ) - ((b * Bs : ℕ) : ℝ))
        ≤ (1001 / 1000) * ((7 / 2000) * dep.rate) :=
      mul_le_mul (by linarith only [heS_slope.2]) (hk_diff_lt.trans hBs_le)
        (by linarith only [hk_ge]) (by norm_num)
    linarith only [hraw_lo, hraw_diff, h2, hrate]
  have hbref_ge : (3397 : ℝ) ≤ (b_ref : ℝ) := by exact_mod_cast (show 3397 ≤ b_ref by omega)
  have hBc_ge : (33 / 10000) * dep.rate ≤ (Bc : ℝ) := (le_div_iff₀ hrate).mp hC.hcapDur_lo
  have hprod_ge : (11 : ℝ) * dep.rate ≤ (b_ref : ℝ) * (Bc : ℝ) := by
    have h1 := mul_le_mul hbref_ge hBc_ge (by positivity) (by norm_num)
    linarith only [h1, hrate]
  have hr0_nn : 0 ≤ r0 := by linarith only [hr0_lo, hprod_ge, hrate]
  have hcap_neg : (k : ℝ) - ((b * Bs : ℕ) : ℝ) - dep.rate / 2 < 0 := by
    linarith only [hk_diff_lt, hBs_le, hC.hrate]
  obtain ⟨capRead_ref, hcr_eq, _, _⟩ := hinv_ref
  have htgt_k : tgt k = unifiedClampBlockTarget dep.rate u up.base.maxLat st.capRef
      (st.lastPlayed r) (b * Bs) rawTgt k := htgt_eq k
  have htgt_lo : (b_ref * Bc : ℝ) - (106 / 10) * dep.rate ≤ tgt k := by
    rw [htgt_k]; unfold unifiedClampBlockTarget; dsimp only
    refine le_trans (le_min ?_ (by linarith only [hraw_lo, hrate])) (le_max_right _ _)
    cases hlp : st.lastPlayed r with
    | none =>
        have h1 : r0 ≤ max 0 r0 := le_max_right _ _
        linarith only [h1, hr0_lo, hk_ge, hrate]
    | some kx =>
        rcases kx with ⟨kL, xL⟩; dsimp only; split_ifs with hif
        · have hnto := hif.2; rw [hcr_eq] at hnto; simp only [decide_eq_true_eq] at hnto
          rw [hmaxLat] at hnto; push_cast at hnto
          linarith only [hnto, hk_ge, hC.hu_le, hC.hrate]
        · have h1 : r0 ≤ max (xL + 1 + u) (max 0 r0) := (le_max_right _ _).trans (le_max_right _ _)
          linarith only [h1, hr0_lo, hk_ge, hrate]
  have htgt_nn : 0 ≤ tgt k := by linarith only [htgt_lo, hprod_ge, hrate]
  have hnone_le : st.lastPlayed r = none → tgt k ≤ rk := by
    intro hlp; rw [htgt_k]; unfold unifiedClampBlockTarget; rw [hlp]; dsimp only
    refine max_le ?_ (min_le_right _ _)
    change max 0 r0 + ((k : ℝ) - ((b * Bs : ℕ) : ℝ)) - dep.rate / 2 ≤ rk
    rw [max_eq_right hr0_nn]; linarith only [hr0_le_rk, hcap_neg]
  have hsome_le : ∀ kL xL, st.lastPlayed r = some (kL, xL) →
      tgt k ≤ rk ∨ tgt k < xL + 1 + u := by
    intro kL xL hlp
    rw [htgt_k, hlp]
    exact unifiedClampBlockTarget_some_le hC.hu_nonneg hr0_nn hr0_le_rk hcap_neg
  exact ⟨rk, htgt_lo, htgt_nn, hraw_nn, hcap_raw, hnone_le, hsome_le⟩

private theorem safeTarget_jump_cap_le {dep : Deployment H R} {lookahead : ℕ+} {c : Weights}
    {u adaptTime : ℝ} {ermWindow : ℕ} (hC : LocalPlayContract dep lookahead u)
    (hw : LocalWeightOk c)
    (p : UnifiedSpace H R) {r : Fin R} {b n k : ℕ} {x : ℝ}
    (hk : k ∈ ((unifiedWorld dep p).speaker r).block b)
    (hb : (localS dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).askedNext r = b)
    (he : earliest
      ((localS dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).toState.key
        (unifiedWorld dep p))
      ((localS dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).toState.due)
      = some (.asked r b))
    (hClk : ClkOk dep r p) (hm : mStart dep r p ≤ b / 20) (hST : SafeTarget dep r p b)
    (hg : unifiedAskedGuard dep lookahead c u adaptTime ermWindow dep.sender
      (localSt dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n)
      (((unifiedWorld dep p).clock dep.sender).read (((unifiedWorld dep p).speaker r).asked b)) x
      = true)
    (hx : x = max 0 (unifiedAskedTarget dep lookahead c u adaptTime ermWindow dep.sender
      (localSt dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n)
      (((unifiedWorld dep p).clock dep.sender).read (((unifiedWorld dep p).speaker r).asked b))
      r (((unifiedWorld dep p).speaker r).block b)
        (((unifiedWorld dep p).speaker r).reported b) k))
    (hjump : ∀ kL xL,
      (localSt dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).lastPlayed r
        = some (kL, xL) → xL + 1 + u ≤ x) :
    PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ⌊x⌋₊
      ≤ PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r k - zToR deltaHiZ
        - Real.exp maxClockLogRate * (((lookahead : ℕ) + 3 : ℝ) / dep.rate) := by
  set w := unifiedWorld dep p; set θ := extractHyper p.1; set ω := extractDyn p.2
  set m := b / 20; set Bc := dep.devBlockSize none
  have hInv := localRunInv_all (c := c) (adaptTime := adaptTime) (ermWindow := ermWindow) hC p n
  have hcp := capIdx_props hC r p hm (show 20 * m ≤ b by omega) (show b ≤ 20 * m + 19 by omega)
  have hcp19 := capIdx_props hC r p hm (show 20 * m ≤ 20 * m + 19 by omega) le_rfl
  have hreg := extractRegular p.1 p.2
  rcases hInv.hcapRef with ⟨hnone, _⟩ |
      ⟨b_ref, hblt, hkref, hnone_gt, hsr, capR, hcr, hcrx, _, hflt⟩
  · unfold unifiedAskedGuard ageBounded at hg; rw [hnone] at hg; simp at hg
  have hbref_eq : b_ref = bRefAt dep r p b := bRef_eq_bRefAt p hb he hblt hkref hnone_gt
  have hblt' : b_ref < hNAt dep r p b := by rw [← handedNext_eq_hNAt p hb he]; exact hblt
  have hbref_hi : b_ref ≤ capIdx0 dep r p (20 * m) + 23 := by
    have hca := cap_le_handed_le_asked r p hblt'
    have hlt := lt_of_le_of_lt (hca.1.trans (hca.2.trans ((w.speaker r).asked_mono (by omega))))
      (spkSw_asked_lt_out hC r p hST.1.2.2.2.2)
    exact (hcp19.2.2.2.2.2.2.2.2 b_ref hlt).trans hcp.2.2.2.2.2.1
  by_cases hA1 : b_ref + 4 ≤ capIdx0 dep r p b
  · unfold unifiedAskedGuard at hg; simp only [Bool.and_eq_true] at hg
    obtain ⟨hx0, hcr_h⟩ := (candPlayable_eq_true_iff lookahead _ x).mp hg.1.1.2
    have hfl_in : inRanges (localSt dep lookahead c u adaptTime ermWindow w n).held ⌊x⌋₊ := by
      refine hcr_h ⌊x⌋₊ ?_
      rw [abs_lt]; have := Nat.floor_le hx0; have := Nat.lt_floor_add_one x
      have hla1 : (1 : ℝ) ≤ (lookahead : ℕ) := by exact_mod_cast lookahead.pos
      exact ⟨by linarith, by linarith⟩
    have hfl_lt : ⌊x⌋₊ < (b_ref + 1) * Bc := by
      obtain ⟨iv, hiv, _, h2⟩ := hfl_in; have h3 := (hsr.1 iv hiv).2; exact lt_of_le_of_lt h2 h3
    have hstep := dMin_le_cap_step hC p (show b_ref ≤ capIdx0 dep r p b by omega)
    have h4 : (4 : ℝ) ≤ ((capIdx0 dep r p b - b_ref : ℕ) : ℝ) := by
      exact_mod_cast (show 4 ≤ capIdx0 dep r p b - b_ref by omega)
    have hdm_nn : 0 ≤ zToR dMinZ := by
      have : (0 : ℤ) ≤ dMinZ := by decide +kernel
      exact div_nonneg (by exact_mod_cast this) zScale_pos_real.le
    have hcap1 : PathSample.captureAt θ ω dep ⌊x⌋₊
        ≤ PathSample.captureAt θ ω dep ((b_ref + 1) * Bc - 1) :=
      (PathSample.captureAt_strictMono θ ω hreg dep).monotone (by omega)
    have hout1 : PathSample.requestAt θ ω dep r b + zToR dCbSpkZ
        ≤ PathSample.outAt θ ω dep r k := by
      have h1 : PathSample.outAt θ ω dep r (b * dep.devBlockSize (some (dep.device r)))
          ≤ PathSample.outAt θ ω dep r k :=
        (PathSample.outAt_strictMono θ ω hreg dep r).monotone
          ((mem_block_iff (w.speaker r) b k).mp hk).1
      have h3 : zToR dCbSpkZ ≤ Real.exp (-maxClockLogRate) * dep.speakerLead r :=
        (zMulLo_le emkZ ldLoZ).trans (mul_le_mul exp_emk_bounds.1
          (by rw [show zToR ldLoZ = 9 / 4000 by unfold zToR ldLoZ zScale; norm_num]
              exact hC.hlead_lo r)
          (by unfold zToR ldLoZ zScale; norm_num) (Real.exp_pos _).le)
      linarith [(out_sub_req_bounds hC r p hk).1]
    have hmar : zToR deltaHiZ + Real.exp maxClockLogRate * (((lookahead : ℕ) + 3 : ℝ) / dep.rate)
        ≤ zToR dCapZ + 4 * zToR dMinZ + zToR dCbSpkZ := by
      have hze : 0 ≤ zToR ekZ := div_nonneg (by exact_mod_cast (by decide +kernel : (0 : ℤ) ≤ ekZ))
        zScale_pos_real.le
      have hla : Real.exp maxClockLogRate * (((lookahead : ℕ) + 3 : ℝ) / dep.rate)
          ≤ zToR epsLaZ := by
        have h1' : (((lookahead : ℕ) + 3 : ℝ) / dep.rate) ≤ 1 / 7000 :=
          (div_le_iff₀ dep.rate_pos).mpr (by linarith [hC.hlookahead])
        exact (mul_le_mul exp_emk_bounds.2.1
          (h1'.trans (by unfold zToR laOverRZ zScale; norm_num))
          (div_nonneg (by positivity) dep.rate_pos.le) hze).trans (zMulHi_ge _ _)
      have hc : deltaHiZ + epsLaZ ≤ dCapZ + 4 * dMinZ + dCbSpkZ := by decide +kernel
      have hcr' : zToR deltaHiZ + zToR epsLaZ ≤ zToR dCapZ + 4 * zToR dMinZ + zToR dCbSpkZ := by
        have h1' : ((deltaHiZ + epsLaZ : ℤ) : ℝ) / zScale
            ≤ ((dCapZ + 4 * dMinZ + dCbSpkZ : ℤ) : ℝ) / zScale :=
          div_le_div_of_nonneg_right (by exact_mod_cast hc) zScale_pos_real.le
        unfold zToR; push_cast at h1'
        rw [add_div, add_div, add_div, mul_div_assoc] at h1'; linarith
      linarith
    nlinarith [hcp.2.2.2.2.2.2.1]
  · have hcp_lo : capIdx0 dep r p (20 * (b / 20)) ≤ capIdx0 dep r p b := hcp.2.2.1
    obtain ⟨rVal, _, htgt_nn, _, hcap_r, hnone_le, hsome_le⟩ :=
      local_spk_cap_filter_bounds hC hw p hk hb hClk hm hST hbref_eq hblt'
        (by omega) hbref_hi (by omega) ⟨capR, hcr, hcrx, hflt⟩
    have hx_eq : x = unifiedAskedTarget dep lookahead c u adaptTime ermWindow dep.sender
        (localSt dep lookahead c u adaptTime ermWindow w n)
        ((w.clock dep.sender).read ((w.speaker r).asked b)) r
        ((w.speaker r).block b) ((w.speaker r).reported b) k := by
      rw [hx, max_eq_right htgt_nn]
    have hx_le_r : x ≤ rVal := by
      cases hlp : (localSt dep lookahead c u adaptTime ermWindow w n).lastPlayed r with
      | none => rw [hx_eq]; exact hnone_le hlp
      | some kx =>
          rcases kx with ⟨kL, xL⟩
          have hj := hjump kL xL hlp
          rcases hsome_le kL xL hlp with h1 | h2
          · rw [hx_eq]; exact h1
          · linarith
    exact ((PathSample.captureAt_strictMono θ ω hreg dep).monotone
      (Nat.floor_mono hx_le_r)).trans hcap_r

private theorem goodBlock_guard_and_target {dep : Deployment H R} {lookahead : ℕ+} {c : Weights}
    {u adaptTime : ℝ} {ermWindow : ℕ} (hC : LocalPlayContract dep lookahead u)
    (hw : LocalWeightOk c)
    (p : UnifiedSpace H R) {r : Fin R} {b n k : ℕ}
    (hk : k ∈ ((unifiedWorld dep p).speaker r).block b)
    (hb : (localS dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).askedNext r = b)
    (he : earliest
      ((localS dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).toState.key
        (unifiedWorld dep p))
      ((localS dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).toState.due)
      = some (.asked r b))
    (hClk : ClkOk dep r p) (hm : mStart dep r p ≤ b / 20) (hgb : GoodBlock dep r p b) :
    let w := unifiedWorld dep p; let θ := extractHyper p.1; let ω := extractDyn p.2
    let st := localSt dep lookahead c u adaptTime ermWindow w n
    let now := (w.clock dep.sender).read ((w.speaker r).asked b)
    let guard := unifiedAskedGuard dep lookahead c u adaptTime ermWindow dep.sender st now
    let tgt := unifiedAskedTarget dep lookahead c u adaptTime ermWindow dep.sender st now r
      ((w.speaker r).block b) ((w.speaker r).reported b)
    let Bc := dep.devBlockSize none; let b_ref := bRefAt dep r p b
    let L := (b_ref * Bc : ℝ) - 11 * dep.rate
    let U := (((b_ref + 1) * Bc - (lookahead : ℕ) : ℕ) : ℝ)
    (w.speaker r).asked b < (w.speaker r).out k
      ∧ capIdx0 dep r p b ≤ b_ref
      ∧ b_ref ≤ capIdx0 dep r p (20 * (b / 20)) + 23
      ∧ PathSample.outAt θ ω dep r k - zToR deltaHiZ
          ≤ PathSample.captureAt θ ω dep ((b_ref + 1) * Bc - 1)
      ∧ 0 ≤ L ∧ L + (4 / 10) * dep.rate ≤ tgt k
      ∧ ((st.lastPlayed r = none → tgt k ≤ U)
          ∧ (∀ kL xL, st.lastPlayed r = some (kL, xL) → xL + 1 + u ≤ U → tgt k ≤ U))
      ∧ (∀ x, L ≤ x → x ≤ U → guard x = true)
      ∧ (∀ x, guard x = true → L ≤ x) := by
  intro w θ ω st now guard tgt Bc b_ref L U
  set m := b / 20; set c0 := capIdx0 dep r p (20 * m)
  set Bs := dep.devBlockSize (some (dep.device r))
  have hInv := localRunInv_all (c := c) (adaptTime := adaptTime) (ermWindow := ermWindow) hC p n
  obtain ⟨hcp1, hcp2, hcp3, hcp4, hcp5, hcp6, hcp7, hcp8, hcp9⟩ :=
    capIdx_props hC r p hm (show 20 * m ≤ b by omega) (show b ≤ 20 * m + 19 by omega)
  have hcp19 := capIdx_props hC r p hm (show 20 * m ≤ 20 * m + 19 by omega) le_rfl
  have hreg := extractRegular p.1 p.2; have hB := dep.devBlockSize_pos none
  have hrate := dep.rate_pos; obtain ⟨hNX, hCF, hCWI, hST⟩ := hgb
  have hno_xrun : (w.speaker r).asked b < (w.speaker r).out k := by
    have h1 := asked_eq_req_add hC r p b
    have he1 : (1999 / 2000 : ℝ) ≤ Real.exp (-maxClockLogRate) := by
      have := Real.add_one_le_exp (-maxClockLogRate); unfold maxClockLogRate at *; linarith
    have hdc : zToR dCbSpkZ < (1999 / 2000 : ℝ) * (9 / 4000) := by
      have hc : dCbSpkZ ≤ 224887 := by decide +kernel
      have : (dCbSpkZ : ℝ) ≤ 224887 := by exact_mod_cast hc
      unfold zToR zScale; linarith
    have h3 := mul_le_mul he1 (hC.hlead_lo r) (by norm_num) (Real.exp_pos _).le
    have h4 : PathSample.outAt θ ω dep r (b * Bs) ≤ (w.speaker r).out k :=
      (PathSample.outAt_strictMono θ ω hreg dep r).monotone
        ((mem_block_iff (w.speaker r) b k).mp hk).1
    linarith [hNX.1, hNX.2, (out_sub_req_bounds hC r p hk).1]
  have hhN_eq :=
    handedNext_eq_hNAt (c := c) (adaptTime := adaptTime) (ermWindow := ermWindow) p hb he
  have hcf_lt : capIdx0 dep r p b < hNAt dep r p b := by
    have h1 : w.source.handed (capIdx0 dep r p b) < (w.speaker r).asked b := by
      have hh := handed_eq_cap_add dep p (capIdx0 dep r p b)
      have ha : PathSample.requestAt θ ω dep r b ≤ (w.speaker r).asked b := by
        have h1' := spkFifo_nonneg dep r p b
        have h2' := StreamingWorld.backlog_nonneg (PathSample.hostPaused θ ω dep.sender)
          (PathSample.speakerPrePause θ ω dep r b)
        rw [asked_eq_req_add hC r p b]; unfold spkBl; linarith
      linarith [hCF.1, hCF.2, hcp7]
    by_contra hge; push Not at hge
    have hfs : (w.speaker r).asked b < w.source.handed (hNAt dep r p b) :=
      Nat.find_spec (exists_handed_gt dep r p b)
    linarith [w.source.handed_mono hge]
  have hhN_hi : hNAt dep r p b - 1 ≤ c0 + 23 := by
    have hca := cap_le_handed_le_asked r p (show hNAt dep r p b - 1 < hNAt dep r p b by omega)
    have hlt := lt_of_le_of_lt (hca.1.trans (hca.2.trans ((w.speaker r).asked_mono (by omega))))
      (spkSw_asked_lt_out hC r p hST.1.2.2.2.2)
    exact (hcp19.2.2.2.2.2.2.2.2 _ hlt).trans hcp6
  have hc0_le : c0 ≤ capIdx0 dep r p b := hcp3
  have hc0_ge : 3400 ≤ c0 := hcp2
  have hbref_eq_pred : b_ref = hNAt dep r p b - 1 := by
    symm; exact bRef_eq_bRefAt p hb he (by rw [hhN_eq]; omega)
      (hCWI _ (Finset.mem_Icc.mpr ⟨by dsimp only [c0, m] at hc0_le ⊢; omega, hhN_hi⟩))
      (fun j h1 h2 => by rw [hhN_eq] at h2; omega)
  have hbref_lo : capIdx0 dep r p b ≤ b_ref := by omega
  have hbref_hi : b_ref ≤ c0 + 23 := by omega
  have hout_cap : PathSample.outAt θ ω dep r k - zToR deltaHiZ
      ≤ PathSample.captureAt θ ω dep ((b_ref + 1) * Bc - 1) := by
    have hsub := (unifiedWorld_capture_sub_bounds dep p
      (m := (capIdx0 dep r p b + 1) * Bc - 1) (n := (capIdx0 dep r p b + 2) * Bc - 1)
      (Nat.sub_le_sub_right (Nat.mul_le_mul_right Bc (by omega)) 1)).2
    have hdiff : ((((capIdx0 dep r p b + 2) * Bc - 1 : ℕ) : ℝ)
        - (((capIdx0 dep r p b + 1) * Bc - 1 : ℕ) : ℝ)) / dep.rate = (Bc : ℝ) / dep.rate := by
      rw [Nat.cast_sub (Nat.mul_pos (Nat.succ_pos _) hB),
        Nat.cast_sub (Nat.mul_pos (Nat.succ_pos _) hB)]; push_cast; ring
    rw [hdiff] at hsub
    change PathSample.captureAt θ ω dep ((capIdx0 dep r p b + 2) * Bc - 1)
      - PathSample.captureAt θ ω dep ((capIdx0 dep r p b + 1) * Bc - 1) ≤ _ at hsub
    have h3 : PathSample.captureAt θ ω dep ((capIdx0 dep r p b + 1) * Bc - 1)
        ≤ PathSample.captureAt θ ω dep ((b_ref + 1) * Bc - 1) :=
      (PathSample.captureAt_strictMono θ ω hreg dep).monotone
        (Nat.sub_le_sub_right (Nat.mul_le_mul_right Bc (by omega)) 1)
    linarith [(out_sub_req_bounds hC r p hk).2, hcp8, spk_deltaHi_le hC r]
  rcases hInv.hcapRef with ⟨_, hnil⟩ |
      ⟨br, hbrlt, hbrk, hbrng, _, capR, hcr, hcrx, _, hflt⟩
  · obtain ⟨_, _, hgl⟩ := hInv.hcontig (c0 - 3400) (by rw [hhN_eq]; omega)
      (fun j h1 h2 => hCWI j (Finset.mem_Icc.mpr ⟨h1,
        by rw [hhN_eq] at h2; dsimp only [c0, m] at hhN_hi ⊢; omega⟩))
    rw [hnil] at hgl; simp at hgl
  have hbr_eq : br = b_ref := bRef_eq_bRefAt p hb he hbrlt hbrk hbrng
  subst hbr_eq
  obtain ⟨rVal, htgt_lo0, _, _, hcap_r, hnone_le, hsome_le⟩ :=
    local_spk_cap_filter_bounds hC hw p hk hb hClk hm hST rfl
      (by omega) (by dsimp only [c0, m] at hc0_le ⊢; omega) hbref_hi (by omega)
      ⟨capR, hcr, hcrx, hflt⟩
  have hL_nn : 0 ≤ L := by
    have h1 : (3400 : ℝ) ≤ (b_ref : ℝ) := by exact_mod_cast (show 3400 ≤ b_ref by omega)
    have h2 : (33 / 10000) * dep.rate ≤ (Bc : ℝ) := by
      have := hC.hcapDur_lo; rwa [le_div_iff₀ hrate] at this
    dsimp only [L]; nlinarith
  have htgt_lo : L + (4 / 10) * dep.rate ≤ tgt k := by dsimp only [L]; linarith [htgt_lo0]
  have hr_hi : rVal ≤ U := by
    have hcap_diff : Real.exp maxClockLogRate * (((lookahead : ℕ) + 3 : ℝ) / dep.rate)
        ≤ PathSample.captureAt θ ω dep ((b_ref + 1) * Bc - 1)
          - PathSample.captureAt θ ω dep ⌊rVal⌋₊ := by linarith [hout_cap, hcap_r]
    have hfl_lt : ⌊rVal⌋₊ ≤ (b_ref + 1) * Bc - 1 := by
      by_contra hgt; push Not at hgt
      have := (PathSample.captureAt_strictMono θ ω hreg dep).monotone hgt.le
      have : (0 : ℝ) < Real.exp maxClockLogRate * (((lookahead : ℕ) + 3 : ℝ) / dep.rate) := by
        positivity
      linarith
    have hstep := le_of_mul_le_mul_left
      (hcap_diff.trans (unifiedWorld_capture_sub_bounds dep p hfl_lt).2) (Real.exp_pos _)
    have hnat : ((lookahead : ℕ) + 3 : ℝ)
        ≤ (((b_ref + 1) * Bc - 1 : ℕ) : ℝ) - (⌊rVal⌋₊ : ℝ) := by
      rwa [div_le_div_iff_of_pos_right hrate] at hstep
    have h1 : (lookahead : ℕ) ≤ (b_ref + 1) * Bc := by
      have : (⌊rVal⌋₊ : ℝ) + ((lookahead : ℕ) + 3 : ℝ)
          ≤ (((b_ref + 1) * Bc - 1 : ℕ) : ℝ) := by linarith
      have : ⌊rVal⌋₊ + ((lookahead : ℕ) + 3) ≤ (b_ref + 1) * Bc - 1 := by exact_mod_cast this
      omega
    have h3 := Nat.lt_floor_add_one rVal
    dsimp only [U]; rw [Nat.cast_sub h1]
    rw [Nat.cast_sub (Nat.mul_pos (Nat.succ_pos _) hB)] at hnat; push_cast at hnat ⊢; linarith
  have htgt_hi : (st.lastPlayed r = none → tgt k ≤ U)
      ∧ (∀ kL xL, st.lastPlayed r = some (kL, xL) → xL + 1 + u ≤ U → tgt k ≤ U) := by
    refine ⟨fun hnone => (hnone_le hnone).trans hr_hi, fun kL xL hsome hle => ?_⟩
    rcases hsome_le kL xL hsome with h1 | h2
    · exact h1.trans hr_hi
    · linarith
  have hmaxLat : (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.maxLat = 10 := by
    unfold paramsOfDeployment deriveUnifiedParams UnifiedConfig.ofDeployment
    norm_num
  have hBcap : (UnifiedConfig.ofDeployment dep).capBlock = Bc := Nat.max_eq_right hB
  have hgd_in : ∀ x, L ≤ x → x ≤ U → guard x = true := by
    intro x hx1 hx2; dsimp only [guard]; unfold unifiedAskedGuard
    simp only [UnifiedConfig.ofDeployment, decide_true, Bool.true_or, Bool.true_and,
      Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [candPlayable_eq_true_iff]; refine ⟨hL_nn.trans hx1, fun j hj => ?_⟩
      obtain ⟨lo, hlo, hgl⟩ := hInv.hcontig (c0 - 3400) (by rw [hhN_eq]; omega)
        (fun i h1 h2 => hCWI i (Finset.mem_Icc.mpr ⟨h1,
          by rw [hhN_eq] at h2; dsimp only [c0, m] at hhN_hi ⊢; omega⟩))
      refine ⟨(lo, (localS dep lookahead c u adaptTime ermWindow w n).handedNext * Bc - 1),
        List.mem_of_getLast? hgl, ?_, ?_⟩
      · have hBc_ge : (33 / 10000) * dep.rate ≤ (Bc : ℝ) := by
          have := hC.hcapDur_lo; rwa [le_div_iff₀ hrate] at this
        have hsub : (3400 : ℝ) * (Bc : ℝ)
            ≤ (b_ref : ℝ) * (Bc : ℝ) - (((c0 - 3400) * Bc : ℕ) : ℝ) := by
          have hnat : (c0 - 3400) * Bc + 3400 * Bc ≤ b_ref * Bc := by
            rw [← Nat.add_mul]; exact Nat.mul_le_mul_right Bc (by omega)
          have hr : ((((c0 - 3400) * Bc + 3400 * Bc : ℕ) : ℝ))
              ≤ ((b_ref * Bc : ℕ) : ℝ) := Nat.cast_le.mpr hnat
          rw [Nat.cast_add, Nat.cast_mul (m := 3400), Nat.cast_mul (m := b_ref)] at hr
          have h3400c : ((3400 : ℕ) : ℝ) = 3400 := by norm_num
          rw [h3400c] at hr; linarith
        have h3400 : (1122 / 100) * dep.rate ≤ (3400 : ℝ) * (Bc : ℝ) := by linarith only [hBc_ge]
        have hlo_le : (((c0 - 3400) * Bc : ℕ) : ℝ) + ((lookahead : ℕ) : ℝ) ≤ L := by
          dsimp only [L]; linarith [hC.hlookahead]
        have hj' : |(j : ℝ) - x| < ((lookahead : ℕ) : ℝ) := hj
        have hj_gt : (((c0 - 3400) * Bc : ℕ) : ℝ) < (j : ℝ) := by
          linarith [(abs_lt.mp hj').1]
        have : (c0 - 3400) * Bc < j := by exact_mod_cast hj_gt
        have hlo' : lo ≤ (c0 - 3400) * Bc := hlo
        omega
      · have h1 : (lookahead : ℕ) ≤ (b_ref + 1) * Bc := by
          have hBc_ge : (33 / 10000) * dep.rate ≤ (Bc : ℝ) := by
            have := hC.hcapDur_lo; rwa [le_div_iff₀ hrate] at this
          have : ((lookahead : ℕ) : ℝ) ≤ (Bc : ℝ) := by linarith [hC.hlookahead]
          exact (show (lookahead : ℕ) ≤ Bc by exact_mod_cast this).trans
            (Nat.le_mul_of_pos_left Bc (Nat.succ_pos _))
        dsimp only [U] at hx2; rw [Nat.cast_sub h1] at hx2
        have hj' : |(j : ℝ) - x| < ((lookahead : ℕ) : ℝ) := hj
        have hj_lt : (j : ℝ) < (((b_ref + 1) * Bc : ℕ) : ℝ) := by
          linarith [(abs_lt.mp hj').2]
        have : j < (b_ref + 1) * Bc := by exact_mod_cast hj_lt
        rw [hhN_eq, show hNAt dep r p b = b_ref + 1 by omega]; omega
    · unfold ageBounded; dsimp only [st]; rw [hcr, hmaxLat]; simp only [decide_eq_true_eq]
      have h1 : U ≤ (b_ref * Bc : ℝ) + (Bc : ℝ) + (lookahead : ℕ) := by
        have hnat : ((b_ref + 1) * Bc - (lookahead : ℕ) : ℕ) ≤ (b_ref + 1) * Bc := Nat.sub_le _ _
        have hr : ((((b_ref + 1) * Bc - (lookahead : ℕ) : ℕ) : ℝ))
            ≤ (((b_ref + 1) * Bc : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        dsimp only [U]; push_cast at hr; linarith
      have hcb_eq : max 1 Bc = Bc := Nat.max_eq_right hB
      change ((b_ref * Bc : ℕ) : ℝ) ≤ x + (10 + 1) * dep.rate
        ∧ x ≤ ((b_ref * Bc : ℕ) : ℝ) + ((max 1 Bc : ℕ) : ℝ) + ((lookahead : ℕ) : ℝ)
      rw [hcb_eq]
      exact ⟨by dsimp only [L] at hx1; push_cast; linarith, by push_cast; exact hx2.trans h1⟩
    · dsimp only [st]; rw [hmaxLat, hcrx]
      have hca := cap_le_handed_le_asked r p (show b_ref < hNAt dep r p b by omega)
      have hd_le : zToR deltaHiZ ≤ 1 := by
        have hc : deltaHiZ ≤ zScale := by decide +kernel
        have hr : (deltaHiZ : ℝ) ≤ (zScale : ℝ) := by exact_mod_cast hc
        unfold zToR; exact (div_le_one zScale_pos_real).mpr hr
      have hnx' : (w.speaker r).asked b < PathSample.outAt θ ω dep r k := hno_xrun
      have hdt : (w.speaker r).asked b - w.source.handed b_ref ≤ 1 := by linarith [hnx', hca.1]
      have hpr : (1 : ℝ) ≤ physRateBound := by unfold physRateBound; norm_num
      have hch := PathSample.continuous_hostLogRateAt θ ω hreg dep.sender
      have hbh := PathSample.abs_hostLogRateAt_le θ ω dep.sender
      change PathSample.hostReading θ ω dep.sender ((w.speaker r).asked b)
        - PathSample.hostReading θ ω dep.sender (w.source.handed b_ref) ≤ _
      unfold PathSample.hostReading
      by_cases hle : w.source.handed b_ref ≤ (w.speaker r).asked b
      · have hsub := (StreamingWorld.clockAdvance_sub_bounds hch hbh hle).2
        have hek_le : Real.exp maxClockLogRate ≤ 2 := by
          have hc : ekZ ≤ 2 * zScale := by decide +kernel
          have hr : (ekZ : ℝ) ≤ 2 * (zScale : ℝ) := by exact_mod_cast hc
          have hzr : zToR ekZ ≤ 2 := (div_le_iff₀ zScale_pos_real).mpr hr
          exact exp_emk_bounds.2.1.trans hzr
        nlinarith
      · have hsub := (StreamingWorld.clockAdvance_sub_bounds hch hbh (le_of_not_ge hle)).1
        nlinarith [Real.exp_pos (-maxClockLogRate)]
  have hgd_lo : ∀ x, guard x = true → L ≤ x := fun x hx => by
    dsimp only [guard, st, unifiedAskedGuard, ageBounded] at hx
    rw [hcr, hmaxLat] at hx
    simp only [UnifiedConfig.ofDeployment, Bool.and_eq_true] at hx
    have hage := of_decide_eq_true hx.1.2
    dsimp only [L]; push_cast at hage; linarith [hage.1]
  exact ⟨hno_xrun, hbref_lo, hbref_hi, hout_cap, hL_nn, htgt_lo, htgt_hi, hgd_in, hgd_lo⟩

abbrev localB (dep : Deployment H R) (r : Fin R) (k : ℕ) : ℕ :=
  k / dep.devBlockSize (some (dep.device r))

def localNBlk {dep : Deployment H R} {lookahead : ℕ+} {c : Weights} {u adaptTime : ℝ}
    {ermWindow : ℕ} (hC : LocalPlayContract dep lookahead u) (ha : 0 < adaptTime)
    (p : UnifiedSpace H R) (r : Fin R) (b : ℕ) : ℕ :=
  (local_exists_asked_step (c := c) (ermWindow := ermWindow) hC ha p r b).choose

private theorem localNBlk_spec {dep : Deployment H R} {lookahead : ℕ+} {c : Weights}
    {u adaptTime : ℝ} {ermWindow : ℕ} (hC : LocalPlayContract dep lookahead u) (ha : 0 < adaptTime)
    (p : UnifiedSpace H R) (r : Fin R) (b : ℕ) :
    let w := unifiedWorld dep p
    let n := localNBlk (c := c) (ermWindow := ermWindow) hC ha p r b
    (localS dep lookahead c u adaptTime ermWindow w n).askedNext r = b
      ∧ earliest ((localS dep lookahead c u adaptTime ermWindow w n).toState.key w)
          ((localS dep lookahead c u adaptTime ermWindow w n).toState.due) = some (.asked r b) :=
  (local_exists_asked_step (c := c) (ermWindow := ermWindow) hC ha p r b).choose_spec

abbrev localG {dep : Deployment H R} {lookahead : ℕ+} {c : Weights} {u adaptTime : ℝ}
    {ermWindow : ℕ} (hC : LocalPlayContract dep lookahead u) (ha : 0 < adaptTime)
    (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : ℝ → Bool :=
  let w := unifiedWorld dep p; let b := localB dep r k
  let n := localNBlk (c := c) (ermWindow := ermWindow) hC ha p r b
  unifiedAskedGuard dep lookahead c u adaptTime ermWindow dep.sender
    (localSt dep lookahead c u adaptTime ermWindow w n)
    ((w.clock dep.sender).read ((w.speaker r).asked b))

abbrev localTgt {dep : Deployment H R} {lookahead : ℕ+} {c : Weights} {u adaptTime : ℝ}
    {ermWindow : ℕ} (hC : LocalPlayContract dep lookahead u) (ha : 0 < adaptTime)
    (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : ℝ :=
  let b := localB dep r k
  unifiedStepAskedTargetAt dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) lookahead r
    (localNBlk (c := c) (ermWindow := ermWindow) hC ha p r b) b k

abbrev localPre {dep : Deployment H R} {lookahead : ℕ+} {c : Weights} {u adaptTime : ℝ}
    {ermWindow : ℕ} (hC : LocalPlayContract dep lookahead u) (ha : 0 < adaptTime)
    (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : Option (ℕ × ℝ) × (ℝ × ℝ) :=
  let b := localB dep r k
  unifiedStepAskedPre dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) lookahead r
    (localNBlk (c := c) (ermWindow := ermWindow) hC ha p r b) b k

abbrev localPost {dep : Deployment H R} {lookahead : ℕ+} {c : Weights} {u adaptTime : ℝ}
    {ermWindow : ℕ} (hC : LocalPlayContract dep lookahead u) (ha : 0 < adaptTime)
    (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : Option (ℕ × ℝ) × (ℝ × ℝ) :=
  let b := localB dep r k
  unifiedStepAskedPost dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) lookahead r
    (localNBlk (c := c) (ermWindow := ermWindow) hC ha p r b) b k

abbrev localCand {dep : Deployment H R} {lookahead : ℕ+} {c : Weights} {u adaptTime : ℝ}
    {ermWindow : ℕ} (hC : LocalPlayContract dep lookahead u) (ha : 0 < adaptTime)
    (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : ℝ :=
  let up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
  (gapCand up.base.gainE up.base.gain u
    (localTgt (c := c) (ermWindow := ermWindow) hC ha p r k) k
    (localPre (c := c) (ermWindow := ermWindow) hC ha p r k)).1

private theorem mem_speaker_block_div (dep : Deployment H R) (p : UnifiedSpace H R) (r : Fin R)
    (k : ℕ) : k ∈ ((unifiedWorld dep p).speaker r).block (localB dep r k) := by
  set Bs := dep.devBlockSize (some (dep.device r))
  have hBs : 0 < Bs := dep.devBlockSize_pos (some (dep.device r))
  rw [mem_block_iff]; change (k / Bs) * Bs ≤ k ∧ k < (k / Bs + 1) * Bs
  have h1 := Nat.div_add_mod k Bs; have h2 := Nat.mod_lt k hBs
  rw [Nat.add_mul, one_mul, Nat.mul_comm (k / Bs) Bs]; omega

private theorem gapCand_step_bounds {gE g u t : ℝ} (hu : 0 ≤ u) {k k' : ℕ} {x : ℝ}
    {a : Option (ℕ × ℝ) × (ℝ × ℝ)} (ha : a.1 = some (k', x)) (hk : k = k' + 1) :
    x + 1 - u ≤ (gapCand gE g u t k a).1 ∧ (gapCand gE g u t k a).1 ≤ x + 1 + u := by
  unfold gapCand; rw [ha]; dsimp only; simp only [hk, ↓reduceIte]
  unfold Unisono.Solutions.Optimal.V2.playStep; dsimp only
  have hcl := abs_le.mp (Unisono.Solutions.Optimal.V2.abs_clampPace_le hu
    (a.2.2 + (gE * (t - x) - g * a.2.2)))
  exact ⟨by linarith, by linarith⟩

private theorem playBlockPreState_posLE (p : ProtocolParams ℝ) (hu0 : 0 ≤ p.speedBound)
    (hu1 : p.speedBound ≤ 1) (guard : ℝ → Bool) (target : ℕ → ℝ)
    (last : Option (ℕ × ℝ)) (lqr : ℝ × ℝ) (s k : ℕ) :
    ∀ kL xL, last = some (kL, xL) →
      ∃ j' y', (playBlockPreState p guard target last lqr s k).1 = some (j', y')
        ∧ xL ≤ y' := by
  have hstep : ∀ (l : List ℕ) (acc : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ))
      (kL : ℕ) (xL : ℝ), acc.1 = some (kL, xL) →
      ∃ j' y', (l.foldl (fun a j => playSample p guard (target j) j a) acc).1 = some (j', y')
        ∧ xL ≤ y' := by
    intro l; induction l with
    | nil => intro acc kL xL h; exact ⟨kL, xL, h, le_rfl⟩
    | cons j rest ih =>
        intro acc kL xL h; dsimp only [List.foldl]
        have h1 : ∃ j1 y1, (playSample p guard (target j) j acc).1 = some (j1, y1)
            ∧ xL ≤ y1 := by
          unfold playSample; dsimp only
          split_ifs
          · refine ⟨j, (playSampleCand p (target j) j acc).1, rfl, ?_⟩
            unfold playSampleCand; rw [h]; dsimp only
            split_ifs
            · unfold Unisono.Solutions.Optimal.V2.playStep; dsimp only
              have hcl := (abs_le.mp (Unisono.Solutions.Optimal.V2.abs_clampPace_le hu0
                (acc.2.1.2 + (p.gainE * (target j - xL) - p.gain * acc.2.1.2)))).1
              linarith
            · exact (by linarith : xL ≤ xL + 1 + p.speedBound).trans (le_max_left _ _)
          · exact ⟨kL, xL, h, le_rfl⟩
        obtain ⟨j1, y1, h1eq, h1le⟩ := h1
        obtain ⟨j', y', h2eq, h2le⟩ := ih _ j1 y1 h1eq
        exact ⟨j', y', h2eq, h1le.trans h2le⟩
  intro kL xL h; exact hstep _ _ kL xL h

private theorem localPre_posLE {dep : Deployment H R} {lookahead : ℕ+} {c : Weights}
    {u adaptTime : ℝ} {ermWindow : ℕ} (hC : LocalPlayContract dep lookahead u) (ha : 0 < adaptTime)
    (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) :
    let w := unifiedWorld dep p; let b := localB dep r k
    let n := localNBlk (c := c) (ermWindow := ermWindow) hC ha p r b
    ∀ kL xL, (localSt dep lookahead c u adaptTime ermWindow w n).lastPlayed r = some (kL, xL) →
      ∃ j' y', (localPre (c := c) (ermWindow := ermWindow) hC ha p r k).1 = some (j', y')
        ∧ xL ≤ y' := by
  intro w b n kL xL hlp
  have hu0 : 0 ≤ (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.speedBound :=
    hC.hu_nonneg
  have hu1 : (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.speedBound ≤ 1 := by
    change u ≤ 1; linarith [hC.hu_le]
  have h1 := playBlockPreState_posLE
    (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base hu0 hu1
    (unifiedAskedGuard dep lookahead c u adaptTime ermWindow dep.sender
      (localSt dep lookahead c u adaptTime ermWindow w n)
      ((w.clock dep.sender).read ((w.speaker r).asked b)))
    (unifiedAskedTarget dep lookahead c u adaptTime ermWindow dep.sender
      (localSt dep lookahead c u adaptTime ermWindow w n)
      ((w.clock dep.sender).read ((w.speaker r).asked b)) r
      ((w.speaker r).block b) ((w.speaker r).reported b))
    ((localSt dep lookahead c u adaptTime ermWindow w n).lastPlayed r)
    ((localSt dep lookahead c u adaptTime ermWindow w n).lqr r)
    ((w.speaker r).first b) k kL xL hlp
  dsimp only [localPre, unifiedStepAskedPre]
  rwa [local_host_eq_sender hC (w.host r)]

private theorem local_lastPlayed_none_of_asked_zero {dep : Deployment H R} {lookahead : ℕ+}
    {c : Weights} {u adaptTime : ℝ} {ermWindow : ℕ} (hC : LocalPlayContract dep lookahead u)
    (p : UnifiedSpace H R) (r : Fin R) :
    ∀ n, (localS dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).askedNext r = 0 →
      (localSt dep lookahead c u adaptTime ermWindow (unifiedWorld dep p) n).lastPlayed r
        = none := by
  set w := unifiedWorld dep p; set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  set cfg := UnifiedConfig.ofDeployment dep
  set up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro h0
      have hmn : (localS dep lookahead c u adaptTime ermWindow w n).askedNext r = 0 := by
        have hle : (localS dep lookahead c u adaptTime ermWindow w n).askedNext r
            ≤ (localS dep lookahead c u adaptTime ermWindow w (n + 1)).askedNext r :=
          askedNext_monotone σ w lookahead r (Nat.le_succ n)
        omega
      have hih := ih hmn
      have hInv := localRunInv_all (c := c) (adaptTime := adaptTime) (ermWindow := ermWindow) hC p n
      obtain ⟨ev, hev⟩ := earliest_exists
        ((localS dep lookahead c u adaptTime ermWindow w n).toState.key w)
        (localS dep lookahead c u adaptTime ermWindow w n).toState.due_ne_nil
      have hs1 : localS dep lookahead c u adaptTime ermWindow w (n + 1)
          = (localS dep lookahead c u adaptTime ermWindow w n).step σ w lookahead := rfl
      rcases (localS dep lookahead c u adaptTime ermWindow w n).toState.mem_due
        (earliest_spec _ _ _ hev).1 with rfl | ⟨r', rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · set bh := (localS dep lookahead c u adaptTime ermWindow w n).handedNext
        have hst1 : localSt dep lookahead c u adaptTime ermWindow w (n + 1)
            = (unifiedStepHost Nat.floor Int.floor cfg up dep.sender
                (localSt dep lookahead c u adaptTime ermWindow w n)
                ⟨(w.clock dep.sender).read (w.source.handed bh),
                  toObs (.handed ((w.source.brings bh).map fun k => (k, w.target k))
                    (w.source.reported bh))⟩).1 := by
          change (runUnifiedHostStep Nat.floor Int.floor cfg up dep.sender
            (((localS dep lookahead c u adaptTime ermWindow w (n + 1)).views dep.sender).map
              toHostEvent)).1 = _
          rw [hs1]; unfold CodedState.step; rw [hev]; dsimp only
          have hwS : w.sender = dep.sender := rfl
          rw [handle_views_eq, hwS, Function.update_self, List.map_append, List.map_singleton,
            congrArg Prod.fst (runUnifiedHostStep_concat ..)]; rfl
        rw [hst1]; unfold unifiedStepHost; dsimp only
        cases (localSt dep lookahead c u adaptTime ermWindow w n).ticking <;> exact hih
      · by_cases hrr : r' = r
        · subst hrr
          have := askedNext_succ_of_asked σ w lookahead hev
          change (localS dep lookahead c u adaptTime ermWindow w (n + 1)).askedNext r' = _ at this
          omega
        · set ba := (localS dep lookahead c u adaptTime ermWindow w n).askedNext r'
          have hst1 : localSt dep lookahead c u adaptTime ermWindow w (n + 1)
              = (unifiedStepHost Nat.floor Int.floor cfg up dep.sender
                  (localSt dep lookahead c u adaptTime ermWindow w n)
                  ⟨(w.clock dep.sender).read ((w.speaker r').asked ba),
                    toObs (.asked r' ((w.speaker r').block ba)
                      ((w.speaker r').reported ba))⟩).1 := by
            change (runUnifiedHostStep Nat.floor Int.floor cfg up dep.sender
              (((localS dep lookahead c u adaptTime ermWindow w (n + 1)).views dep.sender).map
                toHostEvent)).1 = _
            rw [hs1]; unfold CodedState.step; rw [hev]; dsimp only
            rw [local_host_eq_sender hC (w.host r'), handle_views_eq, Function.update_self,
              List.map_append, List.map_singleton,
              congrArg Prod.fst (runUnifiedHostStep_concat ..)]; rfl
          rw [hst1]; unfold unifiedStepHost; dsimp only
          cases (localSt dep lookahead c u adaptTime ermWindow w n).ticking <;>
            · simp only [Bool.false_eq_true, ↓reduceIte, unifiedStepAsked, toObs,
                Function.update_of_ne (Ne.symm hrr)]
              exact hih
      · rw [hInv.hinFlight] at hq; simp at hq
      · set uT := (localS dep lookahead c u adaptTime ermWindow w n).timers[q]
        have huH := local_host_eq_sender hC uT.host
        have hst1 : localSt dep lookahead c u adaptTime ermWindow w (n + 1)
            = (unifiedStepHost Nat.floor Int.floor cfg up dep.sender
                (localSt dep lookahead c u adaptTime ermWindow w n)
                (⟨(w.clock dep.sender).read uT.time, .timer⟩ : HostEvent H R ℝ)).1 := by
          change (runUnifiedHostStep Nat.floor Int.floor cfg up dep.sender
            (((localS dep lookahead c u adaptTime ermWindow w (n + 1)).views dep.sender).map
              toHostEvent)).1 = _
          rw [hs1]; unfold CodedState.step; rw [hev]; simp only [List.getElem?_eq_getElem hq, uT,
            huH, handle_views_eq, Function.update_self, List.map_append, List.map_singleton]
          rw [congrArg Prod.fst (runUnifiedHostStep_concat ..)]; rfl
        rw [hst1]; unfold unifiedStepHost; dsimp only
        cases (localSt dep lookahead c u adaptTime ermWindow w n).ticking <;>
          · simp only [Bool.false_eq_true, ↓reduceIte, unifiedStepTimer, cfg,
              UnifiedConfig.ofDeployment]; exact hih

private theorem bRefAt_lt_hNAt {dep : Deployment H R} {lookahead : ℕ+} {c : Weights}
    {u adaptTime : ℝ} {ermWindow : ℕ} (hC : LocalPlayContract dep lookahead u) (ha : 0 < adaptTime)
    (p : UnifiedSpace H R) (r : Fin R) {b : ℕ} (hm : mStart dep r p ≤ b / 20)
    (hgb : GoodBlock dep r p b) : bRefAt dep r p b < hNAt dep r p b := by
  set m := b / 20; set c0 := capIdx0 dep r p (20 * m)
  have hsp := localNBlk_spec (c := c) (ermWindow := ermWindow) hC ha p r b
  have hhN_eq :=
    handedNext_eq_hNAt (c := c) (adaptTime := adaptTime) (ermWindow := ermWindow) p hsp.1 hsp.2
  have hInv := localRunInv_all (c := c) (adaptTime := adaptTime) (ermWindow := ermWindow)
    hC p (localNBlk (c := c) (ermWindow := ermWindow) hC ha p r b)
  rcases hInv.hcapRef with ⟨_, hnil⟩ | ⟨br, hblt, hbk, hbng, _, _, _, _, _, _⟩
  · exfalso
    obtain ⟨_, hcp2, hcp3, _, _, hcp6, hcp7, _, _⟩ :=
      capIdx_props hC r p hm (show 20 * m ≤ b by omega) (show b ≤ 20 * m + 19 by omega)
    have hcp19 := capIdx_props hC r p hm (show 20 * m ≤ 20 * m + 19 by omega) le_rfl
    have hcf_lt : capIdx0 dep r p b < hNAt dep r p b := by
      have hh := handed_eq_cap_add dep p (capIdx0 dep r p b)
      have ha' : PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b
          ≤ ((unifiedWorld dep p).speaker r).asked b := by
        have h1 := spkFifo_nonneg dep r p b
        have h2 := StreamingWorld.backlog_nonneg
          (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) dep.sender)
          (PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r b)
        rw [asked_eq_req_add hC r p b]; unfold spkBl; linarith
      by_contra hge; push Not at hge
      have hfs : ((unifiedWorld dep p).speaker r).asked b
          < (unifiedWorld dep p).source.handed (hNAt dep r p b) :=
        Nat.find_spec (exists_handed_gt dep r p b)
      linarith [hgb.2.1.1, hgb.2.1.2, hcp7, (unifiedWorld dep p).source.handed_mono hge]
    obtain ⟨_, _, hgl⟩ := hInv.hcontig (c0 - 3400) (by rw [hhN_eq]; omega) (fun j h1 h2 =>
      hgb.2.2.1 j (Finset.mem_Icc.mpr ⟨h1, by
        have hca := cap_le_handed_le_asked r p (show j < hNAt dep r p b by rw [← hhN_eq]; exact h2)
        have hlt := lt_of_le_of_lt (hca.1.trans (hca.2.trans
          (((unifiedWorld dep p).speaker r).asked_mono (by omega))))
          (spkSw_asked_lt_out hC r p hgb.2.2.2.1.2.2.2.2)
        exact (hcp19.2.2.2.2.2.2.2.2 j hlt).trans hcp6⟩))
    rw [hnil] at hgl; simp at hgl
  · rw [← bRef_eq_bRefAt p hsp.1 hsp.2 hblt hbk hbng, ← hhN_eq]; exact hblt

private theorem gapRun_props {dep : Deployment H R} {lookahead : ℕ+} {c : Weights}
    {u adaptTime : ℝ} {ermWindow : ℕ} (hC : LocalPlayContract dep lookahead u) (ha : 0 < adaptTime)
    (p : UnifiedSpace H R) (r : Fin R) :
    let w := unifiedWorld dep p
    let up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
    let G := localG (c := c) (ermWindow := ermWindow) hC ha p r
    let tgt := localTgt (c := c) (ermWindow := ermWindow) hC ha p r
    let pre := localPre (c := c) (ermWindow := ermWindow) hC ha p r
    let post := localPost (c := c) (ermWindow := ermWindow) hC ha p r
    let cand := localCand (c := c) (ermWindow := ermWindow) hC ha p r
    (∀ k, pre (k + 1) = post k)
      ∧ (∀ k, post k = if G k (cand k) = true
          then (some (k, cand k), gapCand up.base.gainE up.base.gain u (tgt k) k (pre k))
          else pre k)
      ∧ (∀ k, (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead r k
          = if (w.speaker r).asked (localB dep r k) < (w.speaker r).out k ∧ G k (cand k) = true
            then some (cand k) else none)
      ∧ (∀ k a x, (post k).1 = some (a, x) →
          a ≤ k ∧ (post k).2.1 = x ∧ G a x = true ∧ 0 ≤ x ∧ (post a).1 = some (a, x)
            ∧ cand a = x ∧ ∀ j, a < j → j ≤ k → G j (cand j) = false)
      ∧ (∀ k a x, (pre k).1 = some (a, x) →
          a < k ∧ (pre k).2.1 = x ∧ G a x = true ∧ 0 ≤ x ∧ (post a).1 = some (a, x)
            ∧ cand a = x ∧ ∀ j, a < j → j < k → G j (cand j) = false)
      ∧ (∀ k, G k (cand k) = true →
          PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ⌊cand k⌋₊
            ≤ (w.speaker r).asked (localB dep r k)) := by
  intro w up G tgt pre post cand
  have hwH : w.host r = dep.sender := local_host_eq_sender hC (w.host r)
  have hreq : ∀ k, k ∈ (w.speaker r).block (localB dep r k)
      ∧ (localS dep lookahead c u adaptTime ermWindow w
          (localNBlk (c := c) (ermWindow := ermWindow) hC ha p r (localB dep r k))).askedNext r
          = localB dep r k
      ∧ earliest ((localS dep lookahead c u adaptTime ermWindow w
            (localNBlk (c := c) (ermWindow := ermWindow) hC ha p r (localB dep r k))).toState.key w)
          ((localS dep lookahead c u adaptTime ermWindow w
            (localNBlk (c := c) (ermWindow := ermWindow) hC ha p r (localB dep r k))).toState.due)
          = some (.asked r (localB dep r k)) := fun k =>
    ⟨mem_speaker_block_div dep p r k, localNBlk_spec hC ha p r (localB dep r k)⟩
  have hpre_succ : ∀ k, pre (k + 1) = post k := fun k =>
    unifiedStepAskedPre_succ dep lookahead c u adaptTime ermWindow w lookahead
      (hreq k).1 (hreq k).2.1 (hreq k).2.2 (hreq (k + 1)).1 (hreq (k + 1)).2.1 (hreq (k + 1)).2.2
  have hpost_step : ∀ k, post k = if G k (cand k) = true
      then (some (k, cand k), gapCand up.base.gainE up.base.gain u (tgt k) k (pre k))
      else pre k := fun k => by
    have h1 := unifiedStepAskedPost_eq_gapStep dep lookahead c u adaptTime ermWindow w lookahead
      r (localNBlk (c := c) (ermWindow := ermWindow) hC ha p r (localB dep r k)) (localB dep r k) k
    have hsb : up.base.speedBound = u := rfl
    dsimp only [post, pre, cand, G, tgt, localPost, localPre, localCand, localG, localTgt]
    rw [h1]; unfold gapStep; rw [hwH, hsb]
  have hplays : ∀ k, (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead r k
      = if (w.speaker r).asked (localB dep r k) < (w.speaker r).out k ∧ G k (cand k) = true
        then some (cand k) else none := fun k => by
    have h1 := local_plays_eq_ite (c := c) (adaptTime := adaptTime) (ermWindow := ermWindow)
      hC p (hreq k).1 (hreq k).2.1 (hreq k).2.2
    have hc_eq : (playSampleCand up.base (unifiedAskedTarget dep lookahead c u adaptTime ermWindow
        dep.sender (localSt dep lookahead c u adaptTime ermWindow w
          (localNBlk (c := c) (ermWindow := ermWindow) hC ha p r (localB dep r k)))
        ((w.clock dep.sender).read ((w.speaker r).asked (localB dep r k))) r
        ((w.speaker r).block (localB dep r k)) ((w.speaker r).reported (localB dep r k)) k) k
        (playBlockPreState up.base (G k) (unifiedAskedTarget dep lookahead c u adaptTime ermWindow
          dep.sender (localSt dep lookahead c u adaptTime ermWindow w
            (localNBlk (c := c) (ermWindow := ermWindow) hC ha p r (localB dep r k)))
          ((w.clock dep.sender).read ((w.speaker r).asked (localB dep r k))) r
          ((w.speaker r).block (localB dep r k)) ((w.speaker r).reported (localB dep r k)))
          ((localSt dep lookahead c u adaptTime ermWindow w
            (localNBlk (c := c) (ermWindow := ermWindow) hC ha p r (localB dep r k))).lastPlayed r)
          ((localSt dep lookahead c u adaptTime ermWindow w
            (localNBlk (c := c) (ermWindow := ermWindow) hC ha p r (localB dep r k))).lqr r)
          ((w.speaker r).first (localB dep r k)) k)).1 = cand k := by
      dsimp only [cand, pre, tgt, localCand, localPre, localTgt,
        unifiedStepAskedPre, unifiedStepAskedTargetAt]
      rw [hwH]; unfold playSampleCand gapCand
      cases (playBlockPreState up.base (G k) _ _ _ _ k).1 with
      | none => rfl | some kx => rcases kx with ⟨_, _⟩; rfl
    rw [h1, hc_eq]
  have hpre0 : (pre 0).1 = none := by
    have hB0 : localB dep r 0 = 0 := Nat.zero_div _
    have hlp := local_lastPlayed_none_of_asked_zero (c := c) (adaptTime := adaptTime)
      (ermWindow := ermWindow) hC p r
      (localNBlk (c := c) (ermWindow := ermWindow) hC ha p r 0) (localNBlk_spec hC ha p r 0).1
    dsimp only [pre, localPre, unifiedStepAskedPre, playBlockPreState]
    rw [hB0, (w.speaker r).first_zero, Nat.sub_self, List.range'_zero, List.foldl_nil, hwH]
    exact hlp
  have hpost_inv : ∀ k a x, (post k).1 = some (a, x) →
      a ≤ k ∧ (post k).2.1 = x ∧ G a x = true ∧ 0 ≤ x ∧ (post a).1 = some (a, x)
        ∧ cand a = x ∧ ∀ j, a < j → j ≤ k → G j (cand j) = false := by
    intro k; induction k with
    | zero =>
        intro a x hax; rw [hpost_step 0] at hax ⊢
        by_cases hg : G 0 (cand 0) = true
        · simp only [hg, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hax ⊢
          rcases hax with ⟨rfl, rfl⟩
          have hx0 : 0 ≤ cand 0 := by
            dsimp only [G, localG] at hg; unfold unifiedAskedGuard at hg
            simp only [Bool.and_eq_true] at hg
            exact ((candPlayable_eq_true_iff lookahead _ _).mp hg.1.1.2).1
          exact ⟨le_rfl, rfl, hg, hx0, by rw [hpost_step 0]; simp [hg], rfl,
            fun j h1 h2 => by omega⟩
        · simp [hg, hpre0] at hax
    | succ k ih =>
        intro a x hax; rw [hpost_step (k + 1)] at hax ⊢
        by_cases hg : G (k + 1) (cand (k + 1)) = true
        · simp only [hg, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hax ⊢
          rcases hax with ⟨rfl, rfl⟩
          have hx0 : 0 ≤ cand (k + 1) := by
            dsimp only [G, localG] at hg; unfold unifiedAskedGuard at hg
            simp only [Bool.and_eq_true] at hg
            exact ((candPlayable_eq_true_iff lookahead _ _).mp hg.1.1.2).1
          exact ⟨le_rfl, rfl, hg, hx0, by rw [hpost_step (k + 1)]; simp [hg], rfl,
            fun j h1 h2 => by omega⟩
        · simp only [hg] at hax; rw [hpre_succ k] at hax
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih a x hax
          refine ⟨by omega, by simp [hg, hpre_succ k, h2], h3, h4, h5, h6, fun j hj1 hj2 => ?_⟩
          rcases Nat.lt_or_eq_of_le hj2 with hlt | rfl
          · exact h7 j hj1 (by omega)
          · exact Bool.eq_false_iff.mpr hg
  have hpre_inv : ∀ k a x, (pre k).1 = some (a, x) →
      a < k ∧ (pre k).2.1 = x ∧ G a x = true ∧ 0 ≤ x ∧ (post a).1 = some (a, x)
        ∧ cand a = x ∧ ∀ j, a < j → j < k → G j (cand j) = false := by
    intro k a x hax; cases k with
    | zero => rw [hpre0] at hax; cases hax
    | succ k =>
        rw [hpre_succ k] at hax ⊢
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hpost_inv k a x hax
        exact ⟨by omega, h2, h3, h4, h5, h6, fun j hj1 hj2 => h7 j hj1 (by omega)⟩
  have hcap_le : ∀ k, G k (cand k) = true →
      PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ⌊cand k⌋₊
        ≤ (w.speaker r).asked (localB dep r k) := by
    intro k hg
    have hInv := localRunInv_all (c := c) (adaptTime := adaptTime) (ermWindow := ermWindow)
      hC p (localNBlk (c := c) (ermWindow := ermWindow) hC ha p r (localB dep r k))
    dsimp only [G, localG] at hg; unfold unifiedAskedGuard at hg; simp only [Bool.and_eq_true] at hg
    obtain ⟨hx0, hcr_h⟩ := (candPlayable_eq_true_iff lookahead _ _).mp hg.1.1.2
    have hfl_in : inRanges (localSt dep lookahead c u adaptTime ermWindow w
        (localNBlk (c := c) (ermWindow := ermWindow) hC ha p r (localB dep r k))).held
        ⌊cand k⌋₊ := by
      refine hcr_h ⌊cand k⌋₊ ?_; rw [abs_lt]
      have := Nat.floor_le hx0; have := Nat.lt_floor_add_one (cand k)
      have : (1 : ℝ) ≤ (lookahead : ℕ) := by exact_mod_cast lookahead.pos
      exact ⟨by linarith, by linarith⟩
    have hfl_lt : ⌊cand k⌋₊ < hNAt dep r p (localB dep r k) * dep.devBlockSize none := by
      obtain ⟨iv, hiv, _, h2⟩ := hfl_in; have h3 := (hInv.hsorted.1 iv hiv).2
      rw [handedNext_eq_hNAt p (hreq k).2.1 (hreq k).2.2] at h3; exact lt_of_le_of_lt h2 h3
    have hhN_pos : 0 < hNAt dep r p (localB dep r k) := by
      by_contra h0; have : hNAt dep r p (localB dep r k) = 0 := by omega
      rw [this, zero_mul] at hfl_lt; omega
    have hca := cap_le_handed_le_asked r p
      (show hNAt dep r p (localB dep r k) - 1 < hNAt dep r p (localB dep r k) by omega)
    have hle_i : ⌊cand k⌋₊
        ≤ (hNAt dep r p (localB dep r k) - 1 + 1) * dep.devBlockSize none - 1 := by
      rw [Nat.sub_add_cancel hhN_pos]; omega
    exact ((PathSample.captureAt_strictMono (extractHyper p.1) (extractDyn p.2)
      (extractRegular p.1 p.2) dep).monotone hle_i).trans (hca.1.trans hca.2)
  exact ⟨hpre_succ, hpost_step, hplays, hpost_inv, hpre_inv, hcap_le⟩

private theorem gapRun_back_jump {dep : Deployment H R} {lookahead : ℕ+} {c : Weights}
    {u adaptTime : ℝ} {ermWindow : ℕ} (hC : LocalPlayContract dep lookahead u) (ha : 0 < adaptTime)
    (p : UnifiedSpace H R) (r : Fin R) (K0 : ℕ) :
    ∀ a x, (localPost (c := c) (ermWindow := ermWindow) hC ha p r a).1 = some (a, x) →
      ∃ a0 x0, a0 ≤ a
        ∧ (localPost (c := c) (ermWindow := ermWindow) hC ha p r a0).1 = some (a0, x0)
        ∧ (a0 < K0 ∨ ¬ SafeTarget dep r p (localB dep r a0)
            ∨ (x0 = max 0 (localTgt (c := c) (ermWindow := ermWindow) hC ha p r a0)
                ∧ ((localPre (c := c) (ermWindow := ermWindow) hC ha p r a0).1 = none
                    ∨ ∃ j' y', (localPre (c := c) (ermWindow := ermWindow) hC ha p r a0).1
                        = some (j', y') ∧ y' + 1 + u ≤ x0)))
        ∧ ∀ M, a0 < M → M ≤ a + 1 →
            ∃ a' x', a0 ≤ a' ∧ a' < M
              ∧ (localPre (c := c) (ermWindow := ermWindow) hC ha p r M).1 = some (a', x')
              ∧ x ≤ x' + (1 + u) * (((Finset.Ico M (a + 1)).filter fun j =>
                  localG (c := c) (ermWindow := ermWindow) hC ha p r j
                    (localCand (c := c) (ermWindow := ermWindow) hC ha p r j) = true).card
                  : ℝ) := by
  obtain ⟨hpre_succ, hpost_step, _, hpost_inv, hpre_inv, _⟩ :=
    gapRun_props (c := c) (ermWindow := ermWindow) hC ha p r
  intro a; induction a using Nat.strongRecOn with
  | ind a ih =>
      intro x hax
      by_cases hstop : a < K0 ∨ ¬ SafeTarget dep r p (localB dep r a)
          ∨ (x = max 0 (localTgt (c := c) (ermWindow := ermWindow) hC ha p r a)
              ∧ ((localPre (c := c) (ermWindow := ermWindow) hC ha p r a).1 = none
                  ∨ ∃ j' y', (localPre (c := c) (ermWindow := ermWindow) hC ha p r a).1
                      = some (j', y') ∧ y' + 1 + u ≤ x))
      · refine ⟨a, x, le_rfl, hax, hstop, fun M hM1 hM2 => ?_⟩
        have hMeq : M = a + 1 := by omega
        subst hMeq
        exact ⟨a, x, le_rfl, Nat.lt_succ_self a, by rw [hpre_succ]; exact hax, by simp⟩
      · push Not at hstop
        have hca : localCand (c := c) (ermWindow := ermWindow) hC ha p r a = x :=
          (hpost_inv a a x hax).2.2.2.2.2.1
        have hstep : ∃ j' y', j' < a
            ∧ (localPre (c := c) (ermWindow := ermWindow) hC ha p r a).1 = some (j', y')
            ∧ x ≤ y' + (1 + u) := by
          by_cases hnone : (localPre (c := c) (ermWindow := ermWindow) hC ha p r a).1 = none
          · exfalso
            have hx_eq : x = max 0 (localTgt (c := c) (ermWindow := ermWindow) hC ha p r a) := by
              rw [← hca]; unfold localCand gapCand; rw [hnone]
            exact (hstop.2.2 hx_eq).1 hnone
          · obtain ⟨⟨j', y'⟩, hpr⟩ := Option.ne_none_iff_exists'.mp hnone
            refine ⟨j', y', (hpre_inv a j' y' hpr).1, hpr, ?_⟩
            by_cases h1 : a = j' + 1
            · have hub : localCand (c := c) (ermWindow := ermWindow) hC ha p r a ≤ y' + 1 + u :=
                (gapCand_step_bounds hC.hu_nonneg hpr h1).2
              linarith
            · have hc : x = max (y' + 1 + u) (max 0
                  (localTgt (c := c) (ermWindow := ermWindow) hC ha p r a)) := by
                rw [← hca]; unfold localCand gapCand; rw [hpr]; dsimp only
                simp only [h1, ↓reduceIte]
              by_cases hm : y' + 1 + u ≤ max 0
                  (localTgt (c := c) (ermWindow := ermWindow) hC ha p r a)
              · exfalso
                have hx_eq :
                    x = max 0 (localTgt (c := c) (ermWindow := ermWindow) hC ha p r a) := by
                  rw [hc, max_eq_right hm]
                have hgt := (hstop.2.2 hx_eq).2 j' y' hpr
                linarith
              · push Not at hm; rw [hc, max_eq_left hm.le]; linarith
        obtain ⟨j', y', hj'lt, hprj, hxy'⟩ := hstep
        have hj'post := (hpre_inv a j' y' hprj).2.2.2.2.1
        obtain ⟨a0, x0, ha0_le, ha0_post, ha0_stop, ha0_M⟩ := ih j' hj'lt y' hj'post
        refine ⟨a0, x0, ha0_le.trans hj'lt.le, ha0_post, ha0_stop, fun M hM1 hM2 => ?_⟩
        by_cases hMa : M = a + 1
        · subst hMa
          exact ⟨a, x, ha0_le.trans hj'lt.le, Nat.lt_succ_self a,
            by rw [hpre_succ]; exact hax, by simp⟩
        · have ha_mem : a ∈ (Finset.Ico M (a + 1)).filter fun j =>
              localG (c := c) (ermWindow := ermWindow) hC ha p r j
                (localCand (c := c) (ermWindow := ermWindow) hC ha p r j) = true := by
            rw [Finset.mem_filter, Finset.mem_Ico]
            have hga := (hpost_inv a a x hax).2.2.1; rw [← hca] at hga
            exact ⟨⟨by omega, Nat.lt_succ_self a⟩, hga⟩
          by_cases hMj' : M ≤ j' + 1
          · obtain ⟨a', x', ha'1, ha'2, hpreM, hy'_le⟩ := ha0_M M hM1 hMj'
            refine ⟨a', x', ha'1, ha'2, hpreM, ?_⟩
            have hsub : ((Finset.Ico M (j' + 1)).filter fun j =>
                localG (c := c) (ermWindow := ermWindow) hC ha p r j
                  (localCand (c := c) (ermWindow := ermWindow) hC ha p r j) = true)
                ⊆ ((Finset.Ico M (a + 1)).filter fun j =>
                  localG (c := c) (ermWindow := ermWindow) hC ha p r j
                    (localCand (c := c) (ermWindow := ermWindow) hC ha p r j) = true).erase a := by
              intro j hj; rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_Ico]
              rw [Finset.mem_filter, Finset.mem_Ico] at hj
              exact ⟨by omega, ⟨hj.1.1, by omega⟩, hj.2⟩
            have hcard : ((Finset.Ico M (j' + 1)).filter fun j =>
                localG (c := c) (ermWindow := ermWindow) hC ha p r j
                  (localCand (c := c) (ermWindow := ermWindow) hC ha p r j) = true).card + 1
                ≤ ((Finset.Ico M (a + 1)).filter fun j =>
                  localG (c := c) (ermWindow := ermWindow) hC ha p r j
                    (localCand (c := c) (ermWindow := ermWindow) hC ha p r j) = true).card := by
              have h1 := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem ha_mem] at h1
              have hpos := Finset.card_pos.mpr ⟨a, ha_mem⟩; omega
            have hcr : (((Finset.Ico M (j' + 1)).filter fun j =>
                localG (c := c) (ermWindow := ermWindow) hC ha p r j
                  (localCand (c := c) (ermWindow := ermWindow) hC ha p r j) = true).card : ℝ) + 1
                ≤ (((Finset.Ico M (a + 1)).filter fun j =>
                  localG (c := c) (ermWindow := ermWindow) hC ha p r j
                    (localCand (c := c) (ermWindow := ermWindow) hC ha p r j) = true).card
                  : ℝ) := by
              exact_mod_cast hcard
            have hm := mul_le_mul_of_nonneg_left hcr (by linarith [hC.hu_nonneg] : 0 ≤ 1 + u)
            linarith
          · have hpreM : (localPre (c := c) (ermWindow := ermWindow) hC ha p r M).1
                = some (j', y') := by
              have haux : ∀ d, j' + 1 + d ≤ M →
                  (localPre (c := c) (ermWindow := ermWindow) hC ha p r (j' + 1 + d)).1
                    = some (j', y') := by
                intro d; induction d with
                | zero => intro _; rw [add_zero, hpre_succ]; exact hj'post
                | succ d ihd =>
                    intro hd; rw [show j' + 1 + (d + 1) = (j' + 1 + d) + 1 by omega,
                      hpre_succ, hpost_step]
                    have hnf := (hpre_inv a j' y' hprj).2.2.2.2.2.2 (j' + 1 + d)
                      (by omega) (by omega)
                    simp only [hnf, Bool.false_eq_true, ↓reduceIte]; exact ihd (by omega)
              have := haux (M - (j' + 1)) (by omega)
              rwa [show j' + 1 + (M - (j' + 1)) = M by omega] at this
            refine ⟨j', y', ha0_le, by omega, hpreM, ?_⟩
            have hcard1 : (1 : ℝ) ≤ (((Finset.Ico M (a + 1)).filter fun j =>
                localG (c := c) (ermWindow := ermWindow) hC ha p r j
                  (localCand (c := c) (ermWindow := ermWindow) hC ha p r j) = true).card : ℝ) := by
              exact_mod_cast (Finset.card_pos.mpr ⟨a, ha_mem⟩)
            have hm := mul_le_mul_of_nonneg_left hcard1 (by linarith [hC.hu_nonneg] : 0 ≤ 1 + u)
            linarith

open Classical in
private theorem card_Slo_le {dep : Deployment H R} {lookahead : ℕ+} {c : Weights}
    {u adaptTime : ℝ} {ermWindow : ℕ} (hC : LocalPlayContract dep lookahead u)
    (hw : LocalWeightOk c) (ha : 0 < adaptTime)
    (p : UnifiedSpace H R) (r : Fin R) (hClk : ClkOk dep r p) (K : ℕ) :
    let Bs := dep.devBlockSize (some (dep.device r)); let Bc := dep.devBlockSize none
    let K0 := 20 * mStart dep r p * Bs
    let Slo := (Finset.Ico K0 K).filter fun k => GoodBlock dep r p (localB dep r k)
      ∧ localG (c := c) (ermWindow := ermWindow) hC ha p r k
          (localCand (c := c) (ermWindow := ermWindow) hC ha p r k) = false
      ∧ localCand (c := c) (ermWindow := ermWindow) hC ha p r k
          < (bRefAt dep r p (localB dep r k) * Bc : ℝ) - 11 * dep.rate
    (Slo.card : ℝ) ≤ 1 + (((Finset.Ico (20 * mStart dep r p) (K / Bs + 1)).filter
        fun b => ¬ GoodBlock dep r p b).card : ℝ)
      + ((K - K0 : ℕ) : ℝ) / dep.rate := by
  intro Bs Bc K0 Slo
  set w := unifiedWorld dep p
  obtain ⟨hpre_succ, hpost_step, _, hpost_inv, hpre_inv, _⟩ :=
    gapRun_props (c := c) (ermWindow := ermWindow) hC ha p r
  have hBs : 0 < Bs := dep.devBlockSize_pos (some (dep.device r))
  have hB : 0 < Bc := dep.devBlockSize_pos none; have hrate := dep.rate_pos
  have hreg := extractRegular p.1 p.2
  have hBs_ge2 : 2 ≤ Bs := by
    have h1 : (33 / 10000) * dep.rate ≤ (Bs : ℝ) := (le_div_iff₀ hrate).mp (hC.houtDur_lo r)
    exact_mod_cast (by linarith [hC.hrate] : (2 : ℝ) ≤ (Bs : ℝ))
  have hgb_at : ∀ k, K0 ≤ k → GoodBlock dep r p (localB dep r k) →
      let b_ref := bRefAt dep r p (localB dep r k)
      let L := (b_ref * Bc : ℝ) - 11 * dep.rate
      let U := (((b_ref + 1) * Bc - (lookahead : ℕ) : ℕ) : ℝ)
      PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r k - zToR deltaHiZ
          ≤ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((b_ref + 1) * Bc - 1)
        ∧ 0 ≤ L ∧ L + (4 / 10) * dep.rate
            ≤ localTgt (c := c) (ermWindow := ermWindow) hC ha p r k
        ∧ (∀ x, L ≤ x → x ≤ U → localG (c := c) (ermWindow := ermWindow) hC ha p r k x = true)
        ∧ (∀ x, localG (c := c) (ermWindow := ermWindow) hC ha p r k x = true → L ≤ x) := by
    intro k hk0 hgb
    have hm : mStart dep r p ≤ localB dep r k / 20 := by
      have : 20 * mStart dep r p ≤ localB dep r k := (Nat.le_div_iff_mul_le hBs).mpr hk0; omega
    have hsp := localNBlk_spec (c := c) (ermWindow := ermWindow) hC ha p r (localB dep r k)
    have hres := goodBlock_guard_and_target hC hw p (mem_speaker_block_div dep p r k) hsp.1 hsp.2
      hClk hm hgb
    have htgt_eq : localTgt (c := c) (ermWindow := ermWindow) hC ha p r k
        = unifiedAskedTarget dep lookahead c u adaptTime ermWindow dep.sender
          (localSt dep lookahead c u adaptTime ermWindow w
            (localNBlk (c := c) (ermWindow := ermWindow) hC ha p r (localB dep r k)))
          ((w.clock dep.sender).read ((w.speaker r).asked (localB dep r k))) r
          ((w.speaker r).block (localB dep r k)) ((w.speaker r).reported (localB dep r k)) k := by
      unfold localTgt unifiedStepAskedTargetAt; rw [local_host_eq_sender hC (w.host r)]
    rw [htgt_eq]
    exact ⟨hres.2.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2.1,
      hres.2.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.2⟩
  have hslo_first : ∀ k ∈ Slo, k = localB dep r k * Bs ∧ 0 < k
      ∧ localG (c := c) (ermWindow := ermWindow) hC ha p r (k - 1)
          (localCand (c := c) (ermWindow := ermWindow) hC ha p r (k - 1)) = true
      ∧ (bRefAt dep r p (localB dep r k) * Bc : ℝ) - (106 / 10) * dep.rate
          ≤ localCand (c := c) (ermWindow := ermWindow) hC ha p r (k + 1) := by
    intro k hk; rw [Finset.mem_filter, Finset.mem_Ico] at hk
    obtain ⟨⟨hk0, _⟩, hgb, hgf, hlo⟩ := hk; have hgbk := hgb_at k hk0 hgb
    have hpr_some : ∃ a x, (localPre (c := c) (ermWindow := ermWindow) hC ha p r k).1
        = some (a, x) := by
      cases hpr : (localPre (c := c) (ermWindow := ermWindow) hC ha p r k).1 with
      | none =>
          exfalso; have hc : localCand (c := c) (ermWindow := ermWindow) hC ha p r k
              = max 0 (localTgt (c := c) (ermWindow := ermWindow) hC ha p r k) := by
            unfold localCand gapCand; rw [hpr]
          have := max_eq_right (show 0 ≤ localTgt (c := c) (ermWindow := ermWindow) hC ha p r k by
            linarith [hgbk.2.1, hgbk.2.2.1])
          linarith [hgbk.2.2.1]
      | some ax => exact ⟨ax.1, ax.2, rfl⟩
    obtain ⟨a, x, hpr⟩ := hpr_some
    have ha_lt := (hpre_inv k a x hpr).1
    have hka : k = a + 1 := by
      by_contra hne
      have hc : localCand (c := c) (ermWindow := ermWindow) hC ha p r k
          = max (x + 1 + u) (max 0 (localTgt (c := c) (ermWindow := ermWindow) hC ha p r k)) := by
        unfold localCand gapCand; rw [hpr]; dsimp only; simp only [hne, ↓reduceIte]
      have : localTgt (c := c) (ermWindow := ermWindow) hC ha p r k
          ≤ localCand (c := c) (ermWindow := ermWindow) hC ha p r k := by
        rw [hc]; exact (le_max_right 0 _).trans (le_max_right _ _)
      linarith [hgbk.2.2.1]
    have hkm1 : a = k - 1 := by omega
    have hga : localG (c := c) (ermWindow := ermWindow) hC ha p r (k - 1)
        (localCand (c := c) (ermWindow := ermWindow) hC ha p r (k - 1)) = true := by
      have h1 := (hpre_inv k a x hpr).2.2.1; have h2 := (hpre_inv k a x hpr).2.2.2.2.2.1
      rw [← hkm1, h2]; exact h1
    have hcand_ge : x + 1 - u ≤ localCand (c := c) (ermWindow := ermWindow) hC ha p r k :=
      (gapCand_step_bounds hC.hu_nonneg hpr hka).1
    have hfirst : k = localB dep r k * Bs := by
      by_contra hne
      have hBsame : localB dep r (k - 1) = localB dep r k := by
        unfold localB; have h1 := Nat.div_add_mod k Bs; have h2 := Nat.mod_lt k hBs
        have hmc : Bs * (k / Bs) = (k / Bs) * Bs := Nat.mul_comm _ _
        have hm0 : 0 < k % Bs := by
          by_contra h0; apply hne; change k = (k / Bs) * Bs; omega
        have heq1 : k - 1 = Bs * (k / Bs) + (k % Bs - 1) := by omega
        have hlt1 : k % Bs - 1 < Bs := by omega
        rw [heq1, Nat.mul_add_div hBs, Nat.div_eq_of_lt hlt1, add_zero]
      have hgx : localG (c := c) (ermWindow := ermWindow) hC ha p r k x = true := by
        have h1 := (hpre_inv k a x hpr).2.2.1
        unfold localG at h1 ⊢; rwa [hkm1, hBsame] at h1
      linarith [hgbk.2.2.2.2 x hgx, hC.hu_le]
    have hBk1 : localB dep r (k + 1) = localB dep r k := by
      unfold localB
      have heq1 : k + 1 = Bs * (k / Bs) + 1 := by
        change k = (k / Bs) * Bs at hfirst; rw [Nat.mul_comm, ← hfirst]
      change (k + 1) / Bs = k / Bs
      rw [heq1, Nat.mul_add_div hBs, Nat.div_eq_of_lt (by omega : 1 < Bs), add_zero]
    have hpre_k1 : (localPre (c := c) (ermWindow := ermWindow) hC ha p r (k + 1)).1
        = some (a, x) := by
      rw [hpre_succ, hpost_step]; simp only [hgf, Bool.false_eq_true, ↓reduceIte]; exact hpr
    have hgbk1 := hgb_at (k + 1) (by omega) (by rwa [hBk1])
    have hc_k1 : localTgt (c := c) (ermWindow := ermWindow) hC ha p r (k + 1)
        ≤ localCand (c := c) (ermWindow := ermWindow) hC ha p r (k + 1) := by
      unfold localCand gapCand; rw [hpre_k1]; dsimp only
      have hne1 : k + 1 ≠ a + 1 := by omega
      simp only [hne1, ↓reduceIte]; exact (le_max_right 0 _).trans (le_max_right _ _)
    rw [hBk1] at hgbk1; exact ⟨hfirst, by omega, hga, by linarith [hgbk1.2.2.1]⟩
  have hrun_step : ∀ j₁ j₂, j₁ ≤ j₂ →
      (∀ j, j₁ ≤ j → j ≤ j₂ → localG (c := c) (ermWindow := ermWindow) hC ha p r j
        (localCand (c := c) (ermWindow := ermWindow) hC ha p r j) = true) →
      localCand (c := c) (ermWindow := ermWindow) hC ha p r j₁ + (1 - u) * ((j₂ - j₁ : ℕ) : ℝ)
        ≤ localCand (c := c) (ermWindow := ermWindow) hC ha p r j₂ := by
    intro j₁ j₂ h12 hall; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
    induction d with
    | zero => simp
    | succ d ih =>
        have hih := ih (by omega) (fun j h1 h2 => hall j h1 (by omega))
        have hgd := hall (j₁ + d) (by omega) (by omega)
        have hpre_s : (localPre (c := c) (ermWindow := ermWindow) hC ha p r (j₁ + d + 1)).1
            = some (j₁ + d, localCand (c := c) (ermWindow := ermWindow) hC ha p r (j₁ + d)) := by
          rw [hpre_succ, hpost_step]; simp only [hgd, ↓reduceIte]
        have hc_s : localCand (c := c) (ermWindow := ermWindow) hC ha p r (j₁ + d) + 1 - u
            ≤ localCand (c := c) (ermWindow := ermWindow) hC ha p r (j₁ + d + 1) :=
          (gapCand_step_bounds hC.hu_nonneg hpre_s rfl).1
        have hsub : j₁ + (d + 1) - j₁ = (j₁ + d - j₁) + 1 := by omega
        rw [hsub, Nat.cast_add, Nat.cast_one, ← Nat.add_assoc]; linarith
  set l := Slo.sort (· ≤ ·); have hlen : l.length = Slo.card := Finset.length_sort _
  have hget_lt : ∀ i₁ i₂ (h1 : i₁ < l.length) (h2 : i₂ < l.length), i₁ < i₂ → l[i₁] < l[i₂] :=
    fun i₁ i₂ h1 h2 hlt => lt_of_le_of_ne
      (List.pairwise_iff_getElem.mp (Finset.pairwise_sort Slo (· ≤ ·)) i₁ i₂ h1 h2 hlt)
      (fun heq => absurd ((List.Nodup.getElem_inj_iff (Finset.sort_nodup Slo (· ≤ ·))).mp heq)
        (ne_of_lt hlt))
  have hmem_l : ∀ i (hi : i < l.length), l[i] ∈ Slo := fun i hi =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
  have hgap_or_bad : ∀ i (hi : i + 1 < l.length),
      (∃ b ∈ Finset.Ico (localB dep r l[i]) (localB dep r l[i + 1]), ¬ GoodBlock dep r p b)
        ∨ dep.rate ≤ ((l[i + 1] - l[i] : ℕ) : ℝ) := by
    intro i hi
    by_cases hbad : ∃ b ∈ Finset.Ico (localB dep r l[i]) (localB dep r l[i + 1]),
        ¬ GoodBlock dep r p b
    · exact Or.inl hbad
    · right; push Not at hbad; set k₁ := l[i]; set k₂ := l[i + 1]
      have hk1_mem := hmem_l i (by omega); have hk2_mem := hmem_l (i + 1) hi
      have hk12 : k₁ < k₂ := hget_lt i (i + 1) (by omega) hi (Nat.lt_succ_self i)
      obtain ⟨hk1_f, _, _, hc_k1⟩ := hslo_first k₁ hk1_mem
      obtain ⟨hk2_f, _, hgk2m, _⟩ := hslo_first k₂ hk2_mem
      have hB12 : localB dep r k₁ < localB dep r k₂ := by
        by_contra hge; push Not at hge
        have : k₂ ≤ k₁ := by rw [hk1_f, hk2_f]; exact Nat.mul_le_mul_right Bs hge
        omega
      have hk1s_lt : k₁ + 1 ≤ k₂ - 1 := by
        have : localB dep r k₁ * Bs + Bs ≤ localB dep r k₂ * Bs := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right Bs hB12
        omega
      have hall_gb : ∀ j, k₁ + 1 ≤ j → j ≤ k₂ → GoodBlock dep r p (localB dep r j) :=
        fun j h1 h2 => by
          have hB1 : localB dep r k₁ ≤ localB dep r j := Nat.div_le_div_right (by omega)
          have hB2 : localB dep r j ≤ localB dep r k₂ := Nat.div_le_div_right h2
          rcases Nat.lt_or_eq_of_le hB2 with hlt | heq
          · exact hbad _ (Finset.mem_Ico.mpr ⟨hB1, hlt⟩)
          · rw [heq]; exact (Finset.mem_filter.mp hk2_mem).2.1
      set badP := (Finset.Icc (k₁ + 1) (k₂ - 1)).filter fun j =>
        localG (c := c) (ermWindow := ermWindow) hC ha p r j
          (localCand (c := c) (ermWindow := ermWindow) hC ha p r j) = false
      set j0 := if hne : badP.Nonempty then badP.max' hne + 1 else k₁ + 1
      have hj0_ge : k₁ + 1 ≤ j0 := by
        dsimp only [j0]; split_ifs with hne
        · have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem badP hne)).1).1; omega
        · exact le_rfl
      have hj0_le : j0 ≤ k₂ - 1 := by
        dsimp only [j0]; split_ifs with hne
        · have hm := Finset.mem_filter.mp (Finset.max'_mem badP hne)
          have hne2 : badP.max' hne ≠ k₂ - 1 := fun heq => by rw [heq, hgk2m] at hm; simp at hm
          have := (Finset.mem_Icc.mp hm.1).2; omega
        · exact hk1s_lt
      have hall_play : ∀ j, j0 ≤ j → j ≤ k₂ - 1 →
          localG (c := c) (ermWindow := ermWindow) hC ha p r j
            (localCand (c := c) (ermWindow := ermWindow) hC ha p r j) = true := fun j h1 h2 => by
        by_contra hf; have hfb := Bool.eq_false_iff.mpr hf
        have hmem : j ∈ badP := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2⟩, hfb⟩
        dsimp only [j0] at h1; simp only [show badP.Nonempty from ⟨j, hmem⟩, ↓reduceDIte] at h1
        have := Finset.le_max' badP j hmem; omega
      have hk0_1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk1_mem).1).1
      have hj0_lo : (bRefAt dep r p (localB dep r j0) * Bc : ℝ) - (106 / 10) * dep.rate
          ≤ localCand (c := c) (ermWindow := ermWindow) hC ha p r j0 := by
        dsimp only [j0]; split_ifs with hne
        · set jp := badP.max' hne
          have hjp_m := Finset.mem_filter.mp (Finset.max'_mem badP hne)
          have hjp_ge := (Finset.mem_Icc.mp hjp_m.1).1
          have hjp_le := (Finset.mem_Icc.mp hjp_m.1).2
          have hpre_j0 : (localPre (c := c) (ermWindow := ermWindow) hC ha p r (jp + 1)).1
              = (localPre (c := c) (ermWindow := ermWindow) hC ha p r jp).1 := by
            rw [hpre_succ, hpost_step, hjp_m.2]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hc_ge_tgt : localTgt (c := c) (ermWindow := ermWindow) hC ha p r (jp + 1)
              ≤ localCand (c := c) (ermWindow := ermWindow) hC ha p r (jp + 1) := by
            unfold localCand gapCand; rw [hpre_j0]
            cases hpr : (localPre (c := c) (ermWindow := ermWindow) hC ha p r jp).1 with
            | none => exact le_max_right _ _
            | some ax =>
                have halt := (hpre_inv jp ax.1 ax.2 hpr).1
                have hne' : jp + 1 ≠ ax.1 + 1 := by omega
                dsimp only; simp only [hne', ↓reduceIte]
                exact (le_max_right 0 _).trans (le_max_right _ _)
          have hgb_j0 := hgb_at (jp + 1) (by omega) (hall_gb (jp + 1) (by omega) (by omega))
          linarith [hgb_j0.2.2.1]
        · have hBk1 : localB dep r (k₁ + 1) = localB dep r k₁ := by
            unfold localB
            have heq1 : k₁ + 1 = Bs * (k₁ / Bs) + 1 := by
              change k₁ = (k₁ / Bs) * Bs at hk1_f; rw [Nat.mul_comm, ← hk1_f]
            change (k₁ + 1) / Bs = k₁ / Bs
            rw [heq1, Nat.mul_add_div hBs, Nat.div_eq_of_lt (by omega : 1 < Bs), add_zero]
          rw [hBk1]; exact hc_k1
      have hrun := hrun_step j0 (k₂ - 1) hj0_le hall_play
      have hck2_ge : localCand (c := c) (ermWindow := ermWindow) hC ha p r (k₂ - 1) + (1 - u)
          ≤ localCand (c := c) (ermWindow := ermWindow) hC ha p r k₂ := by
        have hk2_eq : k₂ = (k₂ - 1) + 1 := by omega
        have hpr2 : (localPre (c := c) (ermWindow := ermWindow) hC ha p r k₂).1
            = some (k₂ - 1, localCand (c := c) (ermWindow := ermWindow) hC ha p r (k₂ - 1)) := by
          conv_lhs => rw [hk2_eq]
          rw [hpre_succ, hpost_step, hgk2m]; simp only [↓reduceIte]
        have hc_k2 : localCand (c := c) (ermWindow := ermWindow) hC ha p r (k₂ - 1) + 1 - u
            ≤ localCand (c := c) (ermWindow := ermWindow) hC ha p r k₂ :=
          (gapCand_step_bounds hC.hu_nonneg hpr2 hk2_eq).1
        linarith
      have hck2_lt := (Finset.mem_filter.mp hk2_mem).2.2.2
      have hbr_diff : (bRefAt dep r p (localB dep r k₂) * Bc : ℝ)
            - (bRefAt dep r p (localB dep r j0) * Bc : ℝ)
          ≤ Real.exp (2 * maxClockLogRate) * ((k₂ - j0 : ℕ) : ℝ) + (87 / 1000) * dep.rate := by
        set br1 := bRefAt dep r p (localB dep r j0); set br2 := bRefAt dep r p (localB dep r k₂)
        by_cases hbr_le : br1 ≤ br2
        · have hcap_sub := (unifiedWorld_capture_sub_bounds dep p
            (m := br1 * Bc) (n := br2 * Bc) (Nat.mul_le_mul_right Bc hbr_le)).1
          have hm2 : mStart dep r p ≤ localB dep r k₂ / 20 := by
            have : 20 * mStart dep r p ≤ localB dep r k₂ :=
              (Nat.le_div_iff_mul_le hBs).mpr (by omega)
            omega
          have hbr2_lt := bRefAt_lt_hNAt (c := c) (ermWindow := ermWindow) hC ha p r hm2
            (hall_gb k₂ (by omega) le_rfl)
          have hca2 := cap_le_handed_le_asked r p hbr2_lt
          have hbr2_cap : PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (br2 * Bc)
              ≤ PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
                  ((20 * (localB dep r k₂ / 20) + 20) * Bs) := by
            have h1 : PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (br2 * Bc)
                ≤ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
                    ((br2 + 1) * Bc - 1) :=
              (PathSample.captureAt_strictMono _ _ hreg dep).monotone
                (by have : br2 * Bc + 1 ≤ (br2 + 1) * Bc := by rw [Nat.succ_mul]; omega
                    omega)
            have h2 := spkSw_asked_lt_out hC r p (hall_gb k₂ (by omega) le_rfl).2.2.2.1.2.2.2.2
            exact h1.trans (hca2.1.trans (hca2.2.trans (((w.speaker r).asked_mono (by omega)).trans
              h2.le)))
          have hbr1_cap : PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
                ((br1 + 1) * Bc - 1)
              - PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (br1 * Bc)
              ≤ Real.exp maxClockLogRate * ((Bc : ℝ) / dep.rate) := by
            have hsub := (unifiedWorld_capture_sub_bounds dep p (m := br1 * Bc)
              (n := (br1 + 1) * Bc - 1) (by
                have : br1 * Bc + 1 ≤ (br1 + 1) * Bc := by rw [Nat.succ_mul]; omega
                omega)).2
            have hdiff : ((((br1 + 1) * Bc - 1 : ℕ) : ℝ) - ((br1 * Bc : ℕ) : ℝ)) / dep.rate
                ≤ (Bc : ℝ) / dep.rate := by
              rw [Nat.cast_sub (Nat.mul_pos (Nat.succ_pos _) hB)]; push_cast
              rw [div_le_div_iff_of_pos_right hrate]; linarith
            exact hsub.trans (mul_le_mul_of_nonneg_left hdiff (Real.exp_pos _).le)
          have hkle2 : j0 ≤ (20 * (localB dep r k₂ / 20) + 20) * Bs := by
            have h1 := ((mem_block_iff (w.speaker r) (localB dep r k₂) k₂).mp
              (mem_speaker_block_div dep p r k₂)).2
            have h2 : (localB dep r k₂ + 1) * Bs ≤ (20 * (localB dep r k₂ / 20) + 20) * Bs :=
              Nat.mul_le_mul_right Bs (by omega)
            change k₂ < (localB dep r k₂ + 1) * Bs at h1; omega
          have hout_sub := (unifiedWorld_out_sub_bounds dep p (r := r) (j := j0)
            (k := (20 * (localB dep r k₂ / 20) + 20) * Bs) hkle2).2
          have hdiff_out : ((((20 * (localB dep r k₂ / 20) + 20) * Bs : ℕ) : ℝ) - (j0 : ℝ))
              / dep.rate ≤ ((k₂ - j0 : ℕ) : ℝ) / dep.rate + 20 * ((Bs : ℝ) / dep.rate) := by
            have h1 : (20 * (localB dep r k₂ / 20) + 20) * Bs ≤ k₂ + 20 * Bs := by
              have : 20 * (localB dep r k₂ / 20) * Bs ≤ localB dep r k₂ * Bs :=
                Nat.mul_le_mul_right Bs (by omega)
              rw [Nat.add_mul]; omega
            have hr1 : ((((20 * (localB dep r k₂ / 20) + 20) * Bs : ℕ) : ℝ))
                ≤ (k₂ : ℝ) + 20 * (Bs : ℝ) := by exact_mod_cast h1
            rw [Nat.cast_sub (by omega : j0 ≤ k₂), ← mul_div_assoc, ← add_div,
              div_le_div_iff_of_pos_right hrate]
            linarith
          have hek_le : Real.exp maxClockLogRate ≤ 1001 / 1000 := by
            have hc : ekZ ≤ 100100000 := by decide +kernel
            have hr : (ekZ : ℝ) ≤ 100100000 := by exact_mod_cast hc
            have h1 := exp_emk_bounds.2.1; unfold zToR zScale at h1; linarith
          have hdhi_le : zToR deltaHiZ ≤ 12 / 1000 := by
            have hc : deltaHiZ ≤ 1200000 := by decide +kernel
            have hr : (deltaHiZ : ℝ) ≤ 1200000 := by exact_mod_cast hc
            unfold zToR zScale; linarith
          have hcap_diff : PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (br2 * Bc)
              - PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (br1 * Bc)
              ≤ Real.exp maxClockLogRate * (((k₂ - j0 : ℕ) : ℝ) / dep.rate) + 86 / 1000 := by
            have ho1 := hout_sub.trans (mul_le_mul_of_nonneg_left hdiff_out (Real.exp_pos _).le)
            change PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r _
              - PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r j0 ≤ _ at ho1
            have h20 : Real.exp maxClockLogRate * (20 * ((Bs : ℝ) / dep.rate)) ≤ 701 / 10000 :=
              (mul_le_mul hek_le (by linarith [hC.houtDur_hi r] : 20 * ((Bs : ℝ) / dep.rate)
                ≤ 7 / 100) (by positivity) (by norm_num)).trans (by norm_num)
            have h1c : Real.exp maxClockLogRate * ((Bc : ℝ) / dep.rate) ≤ 36 / 10000 :=
              (mul_le_mul hek_le hC.hcapDur_hi (by positivity) (by norm_num)).trans (by norm_num)
            have hgb_j0 := hgb_at j0 (by omega) (hall_gb j0 hj0_ge (by omega))
            rw [mul_add] at ho1; linarith [hgb_j0.1]
          have hmul_k := mul_le_mul_of_nonneg_left (hcap_sub.trans hcap_diff)
            (Real.exp_pos maxClockLogRate).le
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
            mul_add, ← mul_assoc, ← Real.exp_add, show maxClockLogRate + maxClockLogRate
              = 2 * maxClockLogRate by ring] at hmul_k
          have hbr_cast : ((br2 * Bc : ℕ) : ℝ) - ((br1 * Bc : ℕ) : ℝ)
              = (br2 * Bc : ℝ) - (br1 * Bc : ℝ) := by push_cast; rfl
          rw [hbr_cast] at hmul_k
          have h86 : Real.exp maxClockLogRate * (86 / 1000) ≤ 87 / 1000 := by linarith
          have hmul_k' : ((br2 * Bc : ℝ) - (br1 * Bc : ℝ)) / dep.rate
              ≤ Real.exp (2 * maxClockLogRate) * (((k₂ - j0 : ℕ) : ℝ) / dep.rate) + 87 / 1000 := by
            linarith
          have hstep_r := (div_le_iff₀ hrate).mp hmul_k'
          rw [add_mul, mul_div_assoc', div_mul_cancel₀ _ hrate.ne'] at hstep_r; linarith
        · have hle : (br2 * Bc : ℝ) ≤ (br1 * Bc : ℝ) := by
            have : ((br2 * Bc : ℕ) : ℝ) ≤ ((br1 * Bc : ℕ) : ℝ) :=
              Nat.cast_le.mpr (Nat.mul_le_mul_right Bc (by omega))
            push_cast at this; exact this
          have hnn : (0 : ℝ) ≤ Real.exp (2 * maxClockLogRate) * ((k₂ - j0 : ℕ) : ℝ)
              + (87 / 1000) * dep.rate := by positivity
          linarith
      have he2k_le : Real.exp (2 * maxClockLogRate) ≤ 10011 / 10000 := by
        have hc : e2kZ ≤ 100110000 := by decide +kernel
        have hr : (e2kZ : ℝ) ≤ 100110000 := by exact_mod_cast hc
        have h1 := exp_emk_bounds.2.2.2; unfold zToR zScale at h1; linarith
      have hk_diff : ((k₂ - 1 - j0 : ℕ) : ℝ) + 1 = ((k₂ - j0 : ℕ) : ℝ) := by
        exact_mod_cast (show k₂ - 1 - j0 + 1 = k₂ - j0 by omega)
      have hstep_u : (1 - u) * ((k₂ - j0 : ℕ) : ℝ)
          = (1 - u) * ((k₂ - 1 - j0 : ℕ) : ℝ) + (1 - u) := by
        rw [← hk_diff, mul_add, mul_one]
      have hrate_step : (313 / 1000) * dep.rate < (361 / 100000) * ((k₂ - j0 : ℕ) : ℝ) := by
        have h1 : (1 - u) * ((k₂ - j0 : ℕ) : ℝ) < (Real.exp (2 * maxClockLogRate)
            * ((k₂ - j0 : ℕ) : ℝ)) - (313 / 1000) * dep.rate := by
          linarith
        have h3 := mul_le_mul_of_nonneg_right
          (show Real.exp (2 * maxClockLogRate) - (1 - u) ≤ 361 / 100000 by linarith [hC.hu_le])
          (Nat.cast_nonneg (k₂ - j0))
        linarith
      have hkj_le : ((k₂ - j0 : ℕ) : ℝ) ≤ ((k₂ - k₁ : ℕ) : ℝ) := by
        exact_mod_cast (show k₂ - j0 ≤ k₂ - k₁ by omega)
      linarith
  by_cases hl0 : l.length ≤ 1
  · have : (Slo.card : ℝ) ≤ 1 := by rw [← hlen]; exact_mod_cast hl0
    have hnn1 : (0 : ℝ) ≤ (((Finset.Ico (20 * mStart dep r p) (K / Bs + 1)).filter
        fun b => ¬ GoodBlock dep r p b).card : ℝ) := Nat.cast_nonneg _
    have hnn2 : (0 : ℝ) ≤ ((K - K0 : ℕ) : ℝ) / dep.rate := by positivity
    linarith
  · set idx := Finset.range (l.length - 1)
    set pred : ℕ → Prop := fun i =>
      if h : i + 1 < l.length then
        ∃ b ∈ Finset.Ico (localB dep r l[i]) (localB dep r l[i + 1]), ¬ GoodBlock dep r p b
      else False
    set idxB := idx.filter pred; set idxG := idx.filter fun i => ¬ pred i
    have hpart : idxB.card + idxG.card = l.length - 1 := by
      simpa [idx, idxB, idxG] using Finset.card_filter_add_card_filter_not (s := idx) (p := pred)
    have hB_card : idxB.card ≤ ((Finset.Ico (20 * mStart dep r p) (K / Bs + 1)).filter
        fun b => ¬ GoodBlock dep r p b).card := by
      let f : ℕ → ℕ := fun i =>
        if h : ∃ b, b ∈ Finset.Ico (localB dep r (l.getD i 0)) (localB dep r (l.getD (i + 1) 0))
            ∧ ¬ GoodBlock dep r p b
        then h.choose else 0
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro i hi; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
        have hlt : i + 1 < l.length := by omega
        have hi2 : ∃ b ∈ Finset.Ico (localB dep r l[i]) (localB dep r l[i + 1]),
            ¬ GoodBlock dep r p b := by
          have := hi.2; dsimp only [pred] at this; rwa [dite_eq_left hlt] at this
        have hex : ∃ b, b ∈ Finset.Ico (localB dep r (l.getD i 0))
            (localB dep r (l.getD (i + 1) 0)) ∧ ¬ GoodBlock dep r p b := by
          obtain ⟨b, hb1, hb2⟩ := hi2
          exact ⟨b, by rwa [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hlt], hb2⟩
        dsimp only [f]; simp only [hex, ↓reduceDIte]
        have hch1 : localB dep r (l.getD i 0) ≤ hex.choose :=
          (Finset.mem_Ico.mp hex.choose_spec.1).1
        have hch2 : hex.choose < localB dep r (l.getD (i + 1) 0) :=
          (Finset.mem_Ico.mp hex.choose_spec.1).2
        have hge0 : localB dep r (l.getD i 0) = localB dep r l[i] := by
          rw [List.getD_eq_getElem _ _ (by omega)]
        have hge1 : localB dep r (l.getD (i + 1) 0) = localB dep r l[i + 1] := by
          rw [List.getD_eq_getElem _ _ hlt]
        have hli := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hmem_l i (by omega))).1).1
        have hli1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hmem_l (i + 1) hlt)).1).2
        have hb_lo : 20 * mStart dep r p ≤ localB dep r l[i] := (Nat.le_div_iff_mul_le hBs).mpr hli
        have hb_hi : localB dep r l[i + 1] ≤ K / Bs := Nat.div_le_div_right hli1.le
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, hex.choose_spec.2⟩
      · intro i₁ hi₁ i₂ hi₂ heq; by_contra hne
        have hlt_sym : ∀ a₁ a₂, a₁ ∈ idxB → a₂ ∈ idxB → a₁ < a₂ → f a₁ < f a₂ := by
          intro a₁ a₂ ha₁ ha₂ h12; rw [Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
          have h1 : a₁ + 1 < l.length := by omega
          have h2 : a₂ + 1 < l.length := by omega
          have hex1 : ∃ b, b ∈ Finset.Ico (localB dep r (l.getD a₁ 0))
              (localB dep r (l.getD (a₁ + 1) 0)) ∧ ¬ GoodBlock dep r p b := by
            have := ha₁.2; dsimp only [pred] at this; rw [dite_eq_left h1] at this
            obtain ⟨b, hb1, hb2⟩ := this
            exact ⟨b, by
              rwa [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ h1], hb2⟩
          have hex2 : ∃ b, b ∈ Finset.Ico (localB dep r (l.getD a₂ 0))
              (localB dep r (l.getD (a₂ + 1) 0)) ∧ ¬ GoodBlock dep r p b := by
            have := ha₂.2; dsimp only [pred] at this; rw [dite_eq_left h2] at this
            obtain ⟨b, hb1, hb2⟩ := this
            exact ⟨b, by
              rwa [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ h2], hb2⟩
          dsimp only [f]; simp only [hex1, hex2, ↓reduceDIte]
          have hc1 : hex1.choose < localB dep r (l.getD (a₁ + 1) 0) :=
            (Finset.mem_Ico.mp hex1.choose_spec.1).2
          have hc2 : localB dep r (l.getD a₂ 0) ≤ hex2.choose :=
            (Finset.mem_Ico.mp hex2.choose_spec.1).1
          have hg1 : localB dep r (l.getD (a₁ + 1) 0) = localB dep r l[a₁ + 1] := by
            rw [List.getD_eq_getElem _ _ h1]
          have hg2 : localB dep r (l.getD a₂ 0) = localB dep r l[a₂] := by
            rw [List.getD_eq_getElem _ _ (by omega)]
          have hle_l : l[a₁ + 1] ≤ l[a₂] := by
            rcases Nat.lt_or_eq_of_le (show a₁ + 1 ≤ a₂ by omega) with hlt' | heq'
            · exact (hget_lt _ _ h1 (by omega) hlt').le
            · subst heq'; exact le_rfl
          have hbl : localB dep r l[a₁ + 1] ≤ localB dep r l[a₂] := Nat.div_le_div_right hle_l
          omega
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · exact absurd heq (ne_of_lt (hlt_sym i₁ i₂ (Finset.mem_coe.mp hi₁)
            (Finset.mem_coe.mp hi₂) h))
        · exact absurd heq.symm (ne_of_lt (hlt_sym i₂ i₁ (Finset.mem_coe.mp hi₂)
            (Finset.mem_coe.mp hi₁) h))
    have hG_card : (idxG.card : ℝ) * dep.rate ≤ ((K - K0 : ℕ) : ℝ) := by
      have h1 : (idxG.card : ℝ) * dep.rate
          ≤ ∑ i ∈ idxG, ((l.getD (i + 1) 0 - l.getD i 0 : ℕ) : ℝ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_filter, Finset.mem_range] at hi; have hlt : i + 1 < l.length := by omega
        rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ (by omega)]
        rcases hgap_or_bad i hlt with hb | hg
        · exfalso; apply hi.2; dsimp only [pred]; simp only [hlt, ↓reduceDIte]; exact hb
        · exact hg
      have h2 : ∑ i ∈ idxG, ((l.getD (i + 1) 0 - l.getD i 0 : ℕ) : ℝ)
          ≤ ∑ i ∈ idx, ((l.getD (i + 1) 0 - l.getD i 0 : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.cast_nonneg _)
      have htele : ∀ (m : ℕ) (hm : m < l.length),
          ∑ i ∈ Finset.range m, ((l.getD (i + 1) 0 - l.getD i 0 : ℕ) : ℝ)
            = (l[m]'hm : ℝ) - (l[0]'(by omega) : ℝ) := by
        intro m; induction m with
        | zero => intro _; simp
        | succ m ihm =>
            intro hm; rw [Finset.sum_range_succ, ihm (by omega),
              List.getD_eq_getElem _ _ hm, List.getD_eq_getElem _ _ (by omega)]
            rw [Nat.cast_sub (hget_lt m (m + 1) (by omega) hm (Nat.lt_succ_self m)).le]; ring
      have h3 := htele (l.length - 1) (by omega)
      have hlast := (Finset.mem_Ico.mp (Finset.mem_filter.mp
        (hmem_l (l.length - 1) (by omega))).1).2
      have hfirst := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hmem_l 0 (by omega))).1).1
      have h4 : (l[l.length - 1] : ℝ) - (l[0] : ℝ) ≤ ((K - K0 : ℕ) : ℝ) := by
        rw [← Nat.cast_sub (hget_lt 0 (l.length - 1) (by omega) (by omega) (by omega)).le]
        exact_mod_cast (show l[l.length - 1] - l[0] ≤ K - K0 by omega)
      linarith
    have hG_div : (idxG.card : ℝ) ≤ ((K - K0 : ℕ) : ℝ) / dep.rate := (le_div_iff₀ hrate).mpr hG_card
    have hB_r : (idxB.card : ℝ) ≤ (((Finset.Ico (20 * mStart dep r p) (K / Bs + 1)).filter
        fun b => ¬ GoodBlock dep r p b).card : ℝ) := by exact_mod_cast hB_card
    have htot : (Slo.card : ℝ) = 1 + (idxB.card : ℝ) + (idxG.card : ℝ) := by
      exact_mod_cast (show Slo.card = 1 + idxB.card + idxG.card by omega)
    linarith

open Classical in
private theorem card_Shi_le {dep : Deployment H R} {lookahead : ℕ+} {c : Weights}
    {u adaptTime : ℝ} {ermWindow : ℕ} (hC : LocalPlayContract dep lookahead u)
    (hw : LocalWeightOk c) (ha : 0 < adaptTime)
    (p : UnifiedSpace H R) (r : Fin R) (hClk : ClkOk dep r p) (K : ℕ) :
    let Bs := dep.devBlockSize (some (dep.device r)); let Bc := dep.devBlockSize none
    let K0 := 20 * mStart dep r p * Bs
    let Shi (M : ℕ) := (Finset.Ico K0 M).filter fun k => GoodBlock dep r p (localB dep r k)
      ∧ localG (c := c) (ermWindow := ermWindow) hC ha p r k
          (localCand (c := c) (ermWindow := ermWindow) hC ha p r k) = false
      ∧ (((bRefAt dep r p (localB dep r k) + 1) * Bc - (lookahead : ℕ) : ℕ) : ℝ)
          < localCand (c := c) (ermWindow := ermWindow) hC ha p r k
    let Trans (M : ℕ) := (Finset.Ico (20 * mStart dep r p) (M / Bs)).filter fun b =>
      ¬ SafeTarget dep r p b ∧ SafeTarget dep r p (b + 1)
    let Mhi := (zToR (zMulHi ekZ deltaHiZ) + zToR laOverRZ) * dep.rate
    ((Shi K).card : ℝ) ≤ zToR driftZ * ((K - K0 : ℕ) : ℝ)
      + (((Trans K).card + 1 : ℕ) : ℝ) * Mhi := by
  intro Bs Bc K0 Shi Trans Mhi
  set w := unifiedWorld dep p
  obtain ⟨hpre_succ, hpost_step, _, hpost_inv, hpre_inv, hcap_le⟩ :=
    gapRun_props (c := c) (ermWindow := ermWindow) hC ha p r
  have hback := gapRun_back_jump (c := c) (ermWindow := ermWindow) hC ha p r K0
  have hBs : 0 < Bs := dep.devBlockSize_pos (some (dep.device r))
  have hB : 0 < Bc := dep.devBlockSize_pos none; have hrate := dep.rate_pos
  have hreg := extractRegular p.1 p.2; have hu0 := hC.hu_nonneg
  have hdrift_ge : (1 + u - Real.exp (-(2 * maxClockLogRate))) / (1 + u) ≤ zToR driftZ := by
    have hu : u ≤ zToR uHiZ := by
      rw [show zToR uHiZ = 1 / 400 by unfold zToR uHiZ zScale; norm_num]; exact hC.hu_le
    have h1u : 0 < 1 + u := by linarith
    have h1z : 0 < 1 + zToR uHiZ := by unfold zToR uHiZ zScale; norm_num
    have h2 : (1 + u - Real.exp (-(2 * maxClockLogRate))) / (1 + u)
        ≤ (1 + zToR uHiZ - zToR em2kZ) / (1 + zToR uHiZ) := by
      rw [div_le_div_iff₀ h1u h1z]
      have hm := mul_le_mul exp_emk_bounds.2.2.1 (by linarith : 1 + u ≤ 1 + zToR uHiZ)
        h1u.le (Real.exp_pos _).le
      linarith
    have h3 : (1 + zToR uHiZ - zToR em2kZ) / (1 + zToR uHiZ) ≤ zToR driftZ := by
      rw [show 1 + zToR uHiZ - zToR em2kZ = zToR (zScale + uHiZ - em2kZ) by
          unfold zToR; push_cast; field_simp [zScale_pos_real.ne'],
        show 1 + zToR uHiZ = zToR (zScale + uHiZ) by
          unfold zToR; push_cast; field_simp [zScale_pos_real.ne']]
      exact zDivHi_ge (zScale + uHiZ - em2kZ) (by decide +kernel)
    exact h2.trans h3
  have hdrift_nn : 0 ≤ zToR driftZ := div_nonneg
    (by exact_mod_cast (by decide +kernel : (0 : ℤ) ≤ driftZ)) zScale_pos_real.le
  have hMhi_nn : 0 ≤ Mhi := mul_nonneg (add_nonneg
    (div_nonneg (by exact_mod_cast (by decide +kernel : (0 : ℤ) ≤ zMulHi ekZ deltaHiZ))
      zScale_pos_real.le)
    (div_nonneg (by exact_mod_cast (by decide +kernel : (0 : ℤ) ≤ laOverRZ))
      zScale_pos_real.le)) hrate.le
  have hgb_at : ∀ k, K0 ≤ k → GoodBlock dep r p (localB dep r k) →
      let b_ref := bRefAt dep r p (localB dep r k)
      let st := localSt dep lookahead c u adaptTime ermWindow w
        (localNBlk (c := c) (ermWindow := ermWindow) hC ha p r (localB dep r k))
      let U := (((b_ref + 1) * Bc - (lookahead : ℕ) : ℕ) : ℝ)
      ((w.speaker r).asked (localB dep r k) < (w.speaker r).out k)
        ∧ PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r k - zToR deltaHiZ
            ≤ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((b_ref + 1) * Bc - 1)
        ∧ ((st.lastPlayed r = none → localTgt (c := c) (ermWindow := ermWindow) hC ha p r k ≤ U)
            ∧ (∀ kL xL, st.lastPlayed r = some (kL, xL) → xL + 1 + u ≤ U →
                localTgt (c := c) (ermWindow := ermWindow) hC ha p r k ≤ U))
        ∧ (lookahead : ℕ) ≤ (b_ref + 1) * Bc := by
    intro k hk0 hgb
    have hm : mStart dep r p ≤ localB dep r k / 20 := by
      have : 20 * mStart dep r p ≤ localB dep r k := (Nat.le_div_iff_mul_le hBs).mpr hk0; omega
    have hsp := localNBlk_spec (c := c) (ermWindow := ermWindow) hC ha p r (localB dep r k)
    have hres := goodBlock_guard_and_target hC hw p (mem_speaker_block_div dep p r k) hsp.1 hsp.2
      hClk hm hgb
    have htgt_eq : localTgt (c := c) (ermWindow := ermWindow) hC ha p r k
        = unifiedAskedTarget dep lookahead c u adaptTime ermWindow dep.sender
          (localSt dep lookahead c u adaptTime ermWindow w
            (localNBlk (c := c) (ermWindow := ermWindow) hC ha p r (localB dep r k)))
          ((w.clock dep.sender).read ((w.speaker r).asked (localB dep r k))) r
          ((w.speaker r).block (localB dep r k)) ((w.speaker r).reported (localB dep r k)) k := by
      unfold localTgt unifiedStepAskedTargetAt; rw [local_host_eq_sender hC (w.host r)]
    have hla_le : (lookahead : ℕ) ≤ (bRefAt dep r p (localB dep r k) + 1) * Bc := by
      have hBc_ge : (33 / 10000) * dep.rate ≤ (Bc : ℝ) := (le_div_iff₀ hrate).mp hC.hcapDur_lo
      have : ((lookahead : ℕ) : ℝ) ≤ (Bc : ℝ) := by linarith [hC.hlookahead]
      exact (show (lookahead : ℕ) ≤ Bc by exact_mod_cast this).trans
        (Nat.le_mul_of_pos_left Bc (Nat.succ_pos _))
    rw [htgt_eq]; exact ⟨hres.1, hres.2.2.2.1, hres.2.2.2.2.2.2.1, hla_le⟩
  have hB_seg : ∀ (bg k_hi a a0 : ℕ) (x x0 : ℝ) (H_set : Finset ℕ),
      K0 ≤ k_hi → GoodBlock dep r p (localB dep r k_hi) → K0 ≤ bg * Bs → bg * Bs ≤ k_hi →
      GoodBlock dep r p bg → a0 ≤ a → a < k_hi → a0 < bg * Bs →
      (localPre (c := c) (ermWindow := ermWindow) hC ha p r k_hi).1 = some (a, x) →
      (localPost (c := c) (ermWindow := ermWindow) hC ha p r a).1 = some (a, x) →
      (((bRefAt dep r p (localB dep r k_hi) + 1) * Bc - (lookahead : ℕ) : ℕ) : ℝ) < x + (1 + u) →
      (∀ M, a0 < M → M ≤ a + 1 → ∃ a' x', a0 ≤ a' ∧ a' < M
          ∧ (localPre (c := c) (ermWindow := ermWindow) hC ha p r M).1 = some (a', x')
          ∧ x ≤ x' + (1 + u) * (((Finset.Ico M (a + 1)).filter fun j =>
              localG (c := c) (ermWindow := ermWindow) hC ha p r j
                (localCand (c := c) (ermWindow := ermWindow) hC ha p r j) = true).card : ℝ)) →
      (∀ k ∈ H_set, bg * Bs ≤ k ∧ k ≤ k_hi
          ∧ localG (c := c) (ermWindow := ermWindow) hC ha p r k
              (localCand (c := c) (ermWindow := ermWindow) hC ha p r k) = false) →
      (H_set.card : ℝ) ≤ zToR driftZ * ((k_hi - bg * Bs : ℕ) : ℝ) + Mhi := by
    intro bg k_hi a a0 x _ H_set hkhi0 hgb_hi hbg_K0 hMle hbg_gb _ ha_lt ha0_lt hpr_hi ha_post
      hU_xa ha0_M hH
    have hex_a' : ∃ a' x', a' < bg * Bs
        ∧ (localPre (c := c) (ermWindow := ermWindow) hC ha p r (bg * Bs)).1 = some (a', x')
        ∧ (((bRefAt dep r p (localB dep r k_hi) + 1) * Bc - (lookahead : ℕ) : ℕ) : ℝ)
            < x' + (1 + u) * (1 + (((Finset.Ico (bg * Bs) (k_hi + 1)).filter fun j =>
                localG (c := c) (ermWindow := ermWindow) hC ha p r j
                  (localCand (c := c) (ermWindow := ermWindow) hC ha p r j) = true).card : ℝ)) := by
      by_cases hM_a : bg * Bs ≤ a + 1
      · obtain ⟨a', x', _, ha'lt, hpreM, hx_le⟩ := ha0_M (bg * Bs) ha0_lt hM_a
        have hP_le : (((Finset.Ico (bg * Bs) (a + 1)).filter fun j =>
              localG (c := c) (ermWindow := ermWindow) hC ha p r j
                (localCand (c := c) (ermWindow := ermWindow) hC ha p r j) = true).card : ℝ)
            ≤ (((Finset.Ico (bg * Bs) (k_hi + 1)).filter fun j =>
              localG (c := c) (ermWindow := ermWindow) hC ha p r j
                (localCand (c := c) (ermWindow := ermWindow) hC ha p r j) = true).card : ℝ) := by
          exact_mod_cast Finset.card_le_card
            (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right (by omega)))
        have hm := mul_le_mul_of_nonneg_left hP_le (by linarith : 0 ≤ 1 + u)
        exact ⟨a', x', ha'lt, hpreM, by linarith⟩
      · have hpreM : (localPre (c := c) (ermWindow := ermWindow) hC ha p r (bg * Bs)).1
            = some (a, x) := by
          have haux : ∀ d, a + 1 + d ≤ bg * Bs →
              (localPre (c := c) (ermWindow := ermWindow) hC ha p r (a + 1 + d)).1
                = some (a, x) := by
            intro d; induction d with
            | zero => intro _; rw [add_zero, hpre_succ]; exact ha_post
            | succ d ihd =>
                intro hd
                rw [show a + 1 + (d + 1) = (a + 1 + d) + 1 by omega, hpre_succ, hpost_step]
                have hnf := (hpre_inv k_hi a x hpr_hi).2.2.2.2.2.2 (a + 1 + d) (by omega) (by omega)
                simp only [hnf, Bool.false_eq_true, ↓reduceIte]; exact ihd (by omega)
          have := haux (bg * Bs - (a + 1)) (by omega)
          rwa [show a + 1 + (bg * Bs - (a + 1)) = bg * Bs by omega] at this
        have hP_nn : (0 : ℝ) ≤ (1 + u) * (((Finset.Ico (bg * Bs) (k_hi + 1)).filter fun j =>
            localG (c := c) (ermWindow := ermWindow) hC ha p r j
              (localCand (c := c) (ermWindow := ermWindow) hC ha p r j) = true).card : ℝ) :=
          mul_nonneg (by linarith) (Nat.cast_nonneg _)
        exact ⟨a, x, by omega, hpreM, by linarith⟩
    obtain ⟨a', x', ha'lt, hpreM, hU_lt⟩ := hex_a'
    have hgbk := hgb_at k_hi hkhi0 hgb_hi
    set n₂ := (bRefAt dep r p (localB dep r k_hi) + 1) * Bc - 1
    have hcap_a' : PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ⌊x'⌋₊
        < PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (bg * Bs) := by
      have hga' := (hpre_inv (bg * Bs) a' x' hpreM).2.2.1
      have hca' := (hpre_inv (bg * Bs) a' x' hpreM).2.2.2.2.2.1
      rw [← hca'] at hga'; have hc1 := hcap_le a' hga'; rw [hca'] at hc1
      have hBa'_lt : localB dep r a' < bg := (Nat.div_lt_iff_lt_mul hBs).mpr ha'lt
      have hBbg : localB dep r (bg * Bs) = bg := Nat.mul_div_cancel bg hBs
      have hbg_nx := (hgb_at (bg * Bs) hbg_K0 (by rwa [hBbg])).1
      rw [hBbg] at hbg_nx
      exact lt_of_le_of_lt (hc1.trans ((w.speaker r).asked_mono hBa'_lt.le)) hbg_nx
    have hout_sub := (unifiedWorld_out_sub_bounds dep p (r := r) (j := bg * Bs) (k := k_hi) hMle).1
    change _ ≤ PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r k_hi
      - PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (bg * Bs) at hout_sub
    rw [← Nat.cast_sub hMle] at hout_sub
    have hcap_diff : Real.exp (-maxClockLogRate) * (((k_hi - bg * Bs : ℕ) : ℝ) / dep.rate)
        - zToR deltaHiZ ≤ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep n₂
          - PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ⌊x'⌋₊ := by
      linarith [hgbk.2.1]
    have hn_gap : Real.exp (-(2 * maxClockLogRate)) * ((k_hi - bg * Bs : ℕ) : ℝ)
        - zToR (zMulHi ekZ deltaHiZ) * dep.rate ≤ (n₂ : ℝ) - (⌊x'⌋₊ : ℝ) := by
      have hd_nn : 0 ≤ zToR deltaHiZ := div_nonneg
        (by exact_mod_cast (by decide +kernel : (0 : ℤ) ≤ deltaHiZ)) zScale_pos_real.le
      have hek_d : Real.exp maxClockLogRate * zToR deltaHiZ ≤ zToR (zMulHi ekZ deltaHiZ) :=
        (mul_le_mul_of_nonneg_right exp_emk_bounds.2.1 hd_nn).trans (zMulHi_ge _ _)
      by_cases hle : ⌊x'⌋₊ ≤ n₂
      · have hsub := (unifiedWorld_capture_sub_bounds dep p hle).2
        have h1 := mul_le_mul_of_nonneg_left (hcap_diff.trans hsub)
          (Real.exp_pos (-maxClockLogRate)).le
        rw [mul_sub, ← mul_assoc, ← Real.exp_add, show -maxClockLogRate + -maxClockLogRate
            = -(2 * maxClockLogRate) by ring, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, one_mul] at h1
        have h2 := mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by unfold maxClockLogRate; norm_num
            : -maxClockLogRate ≤ maxClockLogRate)) hd_nn
        have h3 := (le_div_iff₀ hrate).mp (by linarith :
          Real.exp (-(2 * maxClockLogRate)) * (((k_hi - bg * Bs : ℕ) : ℝ) / dep.rate)
            - zToR (zMulHi ekZ deltaHiZ) ≤ ((n₂ : ℝ) - (⌊x'⌋₊ : ℝ)) / dep.rate)
        rw [sub_mul, mul_div_assoc', div_mul_cancel₀ _ hrate.ne'] at h3; linarith
      · have hsub := (unifiedWorld_capture_sub_bounds dep p (le_of_not_ge hle)).1
        change Real.exp (-maxClockLogRate) * (((⌊x'⌋₊ : ℝ) - (n₂ : ℝ)) / dep.rate)
          ≤ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ⌊x'⌋₊
            - PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep n₂ at hsub
        have hsub' : Real.exp (-maxClockLogRate) * (((⌊x'⌋₊ : ℝ) - (n₂ : ℝ)) / dep.rate)
            ≤ zToR deltaHiZ
              - Real.exp (-maxClockLogRate) * (((k_hi - bg * Bs : ℕ) : ℝ) / dep.rate) := by
          linarith [hsub, hcap_diff]
        have h1 := mul_le_mul_of_nonneg_left hsub' (Real.exp_pos maxClockLogRate).le
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
          mul_sub, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h1
        have h3 := (div_le_iff₀ hrate).mp (h1.trans (by linarith :
          Real.exp maxClockLogRate * zToR deltaHiZ - ((k_hi - bg * Bs : ℕ) : ℝ) / dep.rate
            ≤ zToR (zMulHi ekZ deltaHiZ) - ((k_hi - bg * Bs : ℕ) : ℝ) / dep.rate))
        rw [sub_mul, div_mul_cancel₀ _ hrate.ne'] at h3
        have he2 := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr
          (by unfold maxClockLogRate; norm_num : -(2 * maxClockLogRate) ≤ 0))
          (Nat.cast_nonneg (k_hi - bg * Bs))
        linarith
    have hx'fl : x' < (⌊x'⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x'
    have hU_eq : ((((bRefAt dep r p (localB dep r k_hi) + 1) * Bc - (lookahead : ℕ) : ℕ) : ℝ))
        = (n₂ : ℝ) + 1 - ((lookahead : ℕ) : ℝ) := by
      rw [Nat.cast_sub hgbk.2.2.2, show (n₂ : ℝ) + 1
        = (((bRefAt dep r p (localB dep r k_hi) + 1) * Bc : ℕ) : ℝ) by
          dsimp only [n₂]; rw [Nat.cast_sub (Nat.mul_pos (Nat.succ_pos _) hB)]; push_cast; ring]
    set P_set := (Finset.Ico (bg * Bs) (k_hi + 1)).filter fun j =>
      localG (c := c) (ermWindow := ermWindow) hC ha p r j
        (localCand (c := c) (ermWindow := ermWindow) hC ha p r j) = true
    have hdisj : Disjoint H_set P_set := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      rw [Finset.mem_filter] at hk2; rw [(hH k hk1).2.2] at hk2; simp at hk2
    have hP_le : P_set.card + H_set.card ≤ k_hi - bg * Bs + 1 := by
      have hsub := Finset.card_le_card (Finset.union_subset
        (fun k hk => Finset.mem_Ico.mpr ⟨(hH k hk).1, by have := (hH k hk).2.1; omega⟩)
        (Finset.filter_subset _ _) : H_set ∪ P_set ⊆ Finset.Ico (bg * Bs) (k_hi + 1))
      rw [Finset.card_union_of_disjoint hdisj, Nat.card_Ico] at hsub; omega
    have hP_r : (P_set.card : ℝ) + (H_set.card : ℝ) ≤ ((k_hi - bg * Bs : ℕ) : ℝ) + 1 := by
      exact_mod_cast hP_le
    have hla_le : ((lookahead : ℕ) : ℝ) + 2 * (1 + u) ≤ zToR laOverRZ * dep.rate := by
      have h1 : ((lookahead : ℕ) : ℝ) + 2 * (1 + u) ≤ dep.rate / 7000 := by
        linarith [hC.hlookahead, hC.hu_le]
      have h2 : (1 / 7000 : ℝ) ≤ zToR laOverRZ := by unfold zToR laOverRZ zScale; norm_num
      have h3 := mul_le_mul_of_nonneg_right h2 hrate.le; linarith
    have h1u_pos : 0 < 1 + u := by linarith
    have hm1 := mul_le_mul_of_nonneg_left (show 1 + (P_set.card : ℝ)
        ≤ 2 + ((k_hi - bg * Bs : ℕ) : ℝ) - (H_set.card : ℝ) by linarith) h1u_pos.le
    rw [hU_eq] at hU_lt
    have hstep1 : (1 + u) * (H_set.card : ℝ)
        ≤ (1 + u - Real.exp (-(2 * maxClockLogRate))) * ((k_hi - bg * Bs : ℕ) : ℝ) + Mhi := by
      dsimp only [Mhi]; linarith
    have hdiv := (le_div_iff₀' h1u_pos).mpr hstep1
    rw [add_div, mul_div_right_comm] at hdiv
    have hMhi_div : Mhi / (1 + u) ≤ Mhi := div_le_self hMhi_nn (by linarith)
    have hdr_m := mul_le_mul_of_nonneg_right hdrift_ge (Nat.cast_nonneg (k_hi - bg * Bs))
    linarith
  induction K using Nat.strongRecOn with
  | ind K ih =>
      by_cases hne : (Shi K).Nonempty
      · set k_hi := (Shi K).max' hne
        have hkhi_m := Finset.mem_filter.mp (Finset.max'_mem (Shi K) hne)
        obtain ⟨hkhi0, hkhi_lt⟩ := Finset.mem_Ico.mp hkhi_m.1
        obtain ⟨hgb_hi, hg_hi, hU_hi⟩ := hkhi_m.2
        have hgbk := hgb_at k_hi hkhi0 hgb_hi
        have hpr_some : ∃ a x, (localPre (c := c) (ermWindow := ermWindow) hC ha p r k_hi).1
            = some (a, x) := by
          cases hpr : (localPre (c := c) (ermWindow := ermWindow) hC ha p r k_hi).1 with
          | none =>
              exfalso; have hc : localCand (c := c) (ermWindow := ermWindow) hC ha p r k_hi
                  = max 0 (localTgt (c := c) (ermWindow := ermWindow) hC ha p r k_hi) := by
                unfold localCand gapCand; rw [hpr]
              have hlp_none : (localSt dep lookahead c u adaptTime ermWindow w
                  (localNBlk (c := c) (ermWindow := ermWindow) hC ha p r
                    (localB dep r k_hi))).lastPlayed r = none := by
                cases hlp : (localSt dep lookahead c u adaptTime ermWindow w
                    (localNBlk (c := c) (ermWindow := ermWindow) hC ha p r
                      (localB dep r k_hi))).lastPlayed r with
                | none => rfl
                | some kx =>
                    obtain ⟨j', y', h1, _⟩ := localPre_posLE hC ha p r k_hi kx.1 kx.2 hlp
                    rw [hpr] at h1; cases h1
              linarith [max_le (Nat.cast_nonneg _) (hgbk.2.2.1.1 hlp_none)]
          | some ax => exact ⟨ax.1, ax.2, rfl⟩
        obtain ⟨a, x, hpr_hi⟩ := hpr_some
        have ha_lt := (hpre_inv k_hi a x hpr_hi).1
        have ha_post := (hpre_inv k_hi a x hpr_hi).2.2.2.2.1
        have hU_xa : (((bRefAt dep r p (localB dep r k_hi) + 1) * Bc - (lookahead : ℕ) : ℕ) : ℝ)
            < x + (1 + u) := by
          have hc_le : localCand (c := c) (ermWindow := ermWindow) hC ha p r k_hi
              ≤ max (x + 1 + u) (max 0
                (localTgt (c := c) (ermWindow := ermWindow) hC ha p r k_hi)) := by
            by_cases h1 : k_hi = a + 1
            · exact (gapCand_step_bounds hu0 hpr_hi h1).2.trans (le_max_left _ _)
            · unfold localCand gapCand; rw [hpr_hi]; dsimp only
              simp only [h1, ↓reduceIte]; exact le_rfl
          by_contra hge; push Not at hge
          have htgt_le_U : localTgt (c := c) (ermWindow := ermWindow) hC ha p r k_hi
              ≤ (((bRefAt dep r p (localB dep r k_hi) + 1) * Bc - (lookahead : ℕ) : ℕ) : ℝ) := by
            cases hlp : (localSt dep lookahead c u adaptTime ermWindow w
                (localNBlk (c := c) (ermWindow := ermWindow) hC ha p r
                  (localB dep r k_hi))).lastPlayed r with
            | none => exact hgbk.2.2.1.1 hlp
            | some kx =>
                obtain ⟨j', y', h1, hle⟩ := localPre_posLE hC ha p r k_hi kx.1 kx.2 hlp
                rw [hpr_hi] at h1
                have hy : y' = x := (Prod.mk.inj (Option.some.inj h1)).2.symm
                exact hgbk.2.2.1.2 kx.1 kx.2 hlp (by linarith)
          have hml := max_le (by linarith : x + 1 + u ≤ _) (max_le (Nat.cast_nonneg _) htgt_le_U)
          linarith
        obtain ⟨a0, x0, ha0_le, ha0_post, ha0_stop, ha0_M⟩ := hback a x ha_post
        by_cases hC_case : a0 < K0
        · set gblks := (Finset.Icc (20 * mStart dep r p) (localB dep r k_hi)).filter fun b =>
            GoodBlock dep r p b
          have hg_ne : gblks.Nonempty := ⟨localB dep r k_hi, Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hBs).mpr hkhi0, le_rfl⟩, hgb_hi⟩⟩
          set bg := gblks.min' hg_ne
          have hbg_m := Finset.mem_filter.mp (Finset.min'_mem gblks hg_ne)
          have hbg_K0 : K0 ≤ bg * Bs := Nat.mul_le_mul_right Bs (Finset.mem_Icc.mp hbg_m.1).1
          have hMle : bg * Bs ≤ k_hi := (Nat.mul_le_mul_right Bs
            (Finset.mem_Icc.mp hbg_m.1).2).trans (Nat.div_mul_le_self k_hi Bs)
          have hseg := hB_seg bg k_hi a a0 x x0 (Shi K) hkhi0 hgb_hi hbg_K0 hMle hbg_m.2
            ha0_le ha_lt (by omega) hpr_hi ha_post hU_xa ha0_M fun k hk => by
              have hle := Finset.le_max' (Shi K) k hk; rw [Finset.mem_filter, Finset.mem_Ico] at hk
              have hmem : localB dep r k ∈ gblks := Finset.mem_filter.mpr
                ⟨Finset.mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hBs).mpr hk.1.1,
                  Nat.div_le_div_right hle⟩, hk.2.1⟩
              exact ⟨(Nat.mul_le_mul_right Bs (Finset.min'_le gblks _ hmem)).trans
                (Nat.div_mul_le_self k Bs), hle, hk.2.2.1⟩
          have h1 := mul_le_mul_of_nonneg_left (show ((k_hi - bg * Bs : ℕ) : ℝ)
            ≤ ((K - K0 : ℕ) : ℝ) by exact_mod_cast (show k_hi - bg * Bs ≤ K - K0 by omega))
            hdrift_nn
          have h2 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (((Trans K).card + 1 : ℕ) : ℝ) by
            exact_mod_cast Nat.succ_pos _) hMhi_nn
          linarith
        · push Not at hC_case
          by_cases hB_case : ¬ SafeTarget dep r p (localB dep r a0)
          · set gblks := (Finset.Icc (localB dep r a0) (localB dep r k_hi)).filter fun b =>
              GoodBlock dep r p b
            have hg_ne : gblks.Nonempty := ⟨localB dep r k_hi, Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨Nat.div_le_div_right (by omega), le_rfl⟩, hgb_hi⟩⟩
            set bg := gblks.min' hg_ne
            have hbg_m := Finset.mem_filter.mp (Finset.min'_mem gblks hg_ne)
            have hbg_lo := (Finset.mem_Icc.mp hbg_m.1).1
            have hbg_hi := (Finset.mem_Icc.mp hbg_m.1).2
            have hbg_gt : localB dep r a0 < bg :=
              lt_of_le_of_ne hbg_lo (fun heq => hB_case (heq ▸ hbg_m.2.2.2.2))
            have hbg_K0 : K0 ≤ bg * Bs :=
              Nat.mul_le_mul_right Bs (le_trans ((Nat.le_div_iff_mul_le hBs).mpr hC_case) hbg_lo)
            have hMle : bg * Bs ≤ k_hi :=
              (Nat.mul_le_mul_right Bs hbg_hi).trans (Nat.div_mul_le_self k_hi Bs)
            have ha0_lt_bg : a0 < bg * Bs := by
              have h1 := ((mem_block_iff (w.speaker r) (localB dep r a0) a0).mp
                (mem_speaker_block_div dep p r a0)).2
              change a0 < (localB dep r a0 + 1) * Bs at h1
              exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right Bs hbg_gt)
            set K' := localB dep r a0 * Bs
            have hK'_lt : K' < K := by
              have h1 : K' ≤ a0 := Nat.div_mul_le_self a0 Bs; omega
            set H_tail := (Shi K).filter fun k => bg * Bs ≤ k
            have hcs : ((Shi K).card : ℝ) ≤ ((Shi K').card : ℝ) + (H_tail.card : ℝ) := by
              have hsub : Shi K ⊆ Shi K' ∪ H_tail := fun k hk => by
                rw [Finset.mem_union]; by_cases h1 : k < K'
                · left; rw [Finset.mem_filter, Finset.mem_Ico] at hk ⊢; exact ⟨⟨hk.1.1, h1⟩, hk.2⟩
                · right; rw [Finset.mem_filter]; refine ⟨hk, ?_⟩
                  have hle := Finset.le_max' (Shi K) k hk
                  have hmem : localB dep r k ∈ gblks := Finset.mem_filter.mpr
                    ⟨Finset.mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hBs).mpr (by omega),
                      Nat.div_le_div_right hle⟩, (Finset.mem_filter.mp hk).2.1⟩
                  exact (Nat.mul_le_mul_right Bs (Finset.min'_le gblks _ hmem)).trans
                    (Nat.div_mul_le_self k Bs)
              exact_mod_cast ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
            have hseg := hB_seg bg k_hi a a0 x x0 H_tail hkhi0 hgb_hi hbg_K0 hMle hbg_m.2
              ha0_le ha_lt ha0_lt_bg hpr_hi ha_post hU_xa ha0_M fun k hk => by
                rw [Finset.mem_filter] at hk
                exact ⟨hk.2, Finset.le_max' (Shi K) k hk.1, (Finset.mem_filter.mp hk.1).2.2.1⟩
            have hex_tr : ∃ b_s, localB dep r a0 ≤ b_s ∧ b_s < bg ∧ ¬ SafeTarget dep r p b_s
                ∧ SafeTarget dep r p (b_s + 1) := by
              set s_st := (Finset.Icc (localB dep r a0) bg).filter fun b => SafeTarget dep r p b
              have hs_ne : s_st.Nonempty := ⟨bg, Finset.mem_filter.mpr
                ⟨Finset.mem_Icc.mpr ⟨hbg_lo, le_rfl⟩, hbg_m.2.2.2.2⟩⟩
              set b1 := s_st.min' hs_ne
              have hb1_m := Finset.mem_filter.mp (Finset.min'_mem s_st hs_ne)
              have hb1_gt : localB dep r a0 < b1 := lt_of_le_of_ne (Finset.mem_Icc.mp hb1_m.1).1
                (fun heq => hB_case (heq ▸ hb1_m.2))
              refine ⟨b1 - 1, by omega, by have := (Finset.mem_Icc.mp hb1_m.1).2; omega, ?_,
                by rw [Nat.sub_add_cancel (by omega)]; exact hb1_m.2⟩
              intro hst
              have hmem : b1 - 1 ∈ s_st := Finset.mem_filter.mpr
                ⟨Finset.mem_Icc.mpr ⟨by omega,
                  by have := (Finset.mem_Icc.mp hb1_m.1).2; omega⟩, hst⟩
              have := Finset.min'_le s_st (b1 - 1) hmem; omega
            obtain ⟨b_s, hbs1, hbs2, hbs_n, hbs_s⟩ := hex_tr
            have htr_card : (Trans K').card + 1 ≤ (Trans K).card := by
              have hK'_div : K' / Bs = localB dep r a0 := Nat.mul_div_cancel _ hBs
              have hsub : insert b_s (Trans K') ⊆ Trans K := fun b hb => by
                rcases Finset.mem_insert.mp hb with rfl | hb'
                · rw [Finset.mem_filter, Finset.mem_Ico]
                  have h1 : 20 * mStart dep r p ≤ localB dep r a0 :=
                    (Nat.le_div_iff_mul_le hBs).mpr hC_case
                  have h2 : localB dep r k_hi ≤ K / Bs := Nat.div_le_div_right hkhi_lt.le
                  exact ⟨⟨by omega, by omega⟩, hbs_n, hbs_s⟩
                · exact Finset.filter_subset_filter _
                    (Finset.Ico_subset_Ico_right (Nat.div_le_div_right hK'_lt.le)) hb'
              have hnot : b_s ∉ Trans K' := fun hm => by
                rw [Finset.mem_filter, Finset.mem_Ico, hK'_div] at hm; omega
              have h1 := Finset.card_le_card hsub; rwa [Finset.card_insert_of_notMem hnot] at h1
            have hih := ih K' hK'_lt
            have hlen_le : ((K' - K0 : ℕ) : ℝ) + ((k_hi - bg * Bs : ℕ) : ℝ)
                ≤ ((K - K0 : ℕ) : ℝ) := by
              have hK'_le : K' ≤ bg * Bs := Nat.mul_le_mul_right Bs hbg_lo
              have hK'_K0 : K0 ≤ K' :=
                Nat.mul_le_mul_right Bs ((Nat.le_div_iff_mul_le hBs).mpr hC_case)
              exact_mod_cast (show (K' - K0) + (k_hi - bg * Bs) ≤ K - K0 by omega)
            have htr_r : (((Trans K').card + 1 : ℕ) : ℝ) + 1 ≤ (((Trans K).card + 1 : ℕ) : ℝ) := by
              exact_mod_cast (show (Trans K').card + 1 + 1 ≤ (Trans K).card + 1 by omega)
            have h1 := mul_le_mul_of_nonneg_left hlen_le hdrift_nn
            have h2 := mul_le_mul_of_nonneg_right htr_r hMhi_nn
            linarith
          · push Not at hB_case
            have hx0_stop : x0 = max 0 (localTgt (c := c) (ermWindow := ermWindow) hC ha p r a0)
                ∧ ((localPre (c := c) (ermWindow := ermWindow) hC ha p r a0).1 = none
                    ∨ ∃ j' y', (localPre (c := c) (ermWindow := ermWindow) hC ha p r a0).1
                        = some (j', y') ∧ y' + 1 + u ≤ x0) := by
              rcases ha0_stop with h1 | h2 | h3
              · exact absurd h1 (not_lt.mpr hC_case)
              · exact absurd hB_case h2
              · exact h3
            have hm0 : mStart dep r p ≤ localB dep r a0 / 20 := by
              have : 20 * mStart dep r p ≤ localB dep r a0 :=
                (Nat.le_div_iff_mul_le hBs).mpr hC_case
              omega
            have hsp0 :=
              localNBlk_spec (c := c) (ermWindow := ermWindow) hC ha p r (localB dep r a0)
            have hga0 := (hpost_inv a0 a0 x0 ha0_post).2.2.1
            have htgt0_eq : localTgt (c := c) (ermWindow := ermWindow) hC ha p r a0
                = unifiedAskedTarget dep lookahead c u adaptTime ermWindow dep.sender
                  (localSt dep lookahead c u adaptTime ermWindow w
                    (localNBlk (c := c) (ermWindow := ermWindow) hC ha p r (localB dep r a0)))
                  ((w.clock dep.sender).read ((w.speaker r).asked (localB dep r a0))) r
                  ((w.speaker r).block (localB dep r a0))
                  ((w.speaker r).reported (localB dep r a0)) a0 := by
              unfold localTgt unifiedStepAskedTargetAt; rw [local_host_eq_sender hC (w.host r)]
            have hjump0 : ∀ kL xL,
                (localSt dep lookahead c u adaptTime ermWindow w
                  (localNBlk (c := c) (ermWindow := ermWindow) hC ha p r
                    (localB dep r a0))).lastPlayed r = some (kL, xL) → xL + 1 + u ≤ x0 := by
              intro kL xL hlp
              obtain ⟨j', y', h1, hle⟩ := localPre_posLE hC ha p r a0 kL xL hlp
              rcases hx0_stop.2 with hnone | ⟨j2, y2, h2, hy2⟩
              · rw [hnone] at h1; cases h1
              · rw [h2] at h1
                have hy : y' = y2 := (Prod.mk.inj (Option.some.inj h1)).2.symm
                linarith
            have hcap0 := safeTarget_jump_cap_le hC hw p (mem_speaker_block_div dep p r a0)
              hsp0.1 hsp0.2 hClk hm0 hB_case hga0 (by rw [← htgt0_eq]; exact hx0_stop.1) hjump0
            set n₂ := (bRefAt dep r p (localB dep r k_hi) + 1) * Bc - 1
            have hout_sub := (unifiedWorld_out_sub_bounds dep p (r := r) (j := a0) (k := k_hi)
              (by omega)).1
            change _ ≤ PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r k_hi
              - PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r a0 at hout_sub
            have hcap_diff : Real.exp (-maxClockLogRate) * (((k_hi - a0 : ℕ) : ℝ) / dep.rate)
                  + Real.exp maxClockLogRate * (((lookahead : ℕ) + 3 : ℝ) / dep.rate)
                ≤ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep n₂
                  - PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ⌊x0⌋₊ := by
              rw [← Nat.cast_sub (by omega : a0 ≤ k_hi)] at hout_sub; linarith [hgbk.2.1]
            have hn_lt : ⌊x0⌋₊ ≤ n₂ := by
              by_contra hgt; push Not at hgt
              have hmono := (PathSample.captureAt_strictMono _ _ hreg dep).monotone hgt.le
              have hp1 : 0 ≤ Real.exp (-maxClockLogRate) * (((k_hi - a0 : ℕ) : ℝ) / dep.rate) := by
                positivity
              have hp2 : 0 < Real.exp maxClockLogRate * (((lookahead : ℕ) + 3 : ℝ) / dep.rate) := by
                positivity
              linarith
            have h1 := mul_le_mul_of_nonneg_left
              (hcap_diff.trans (unifiedWorld_capture_sub_bounds dep p hn_lt).2)
              (Real.exp_pos (-maxClockLogRate)).le
            rw [mul_add, ← mul_assoc, ← Real.exp_add, show -maxClockLogRate + -maxClockLogRate
                = -(2 * maxClockLogRate) by ring, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
              Real.exp_zero, one_mul, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
              Real.exp_zero, one_mul] at h1
            have hn_gap : Real.exp (-(2 * maxClockLogRate)) * ((k_hi - a0 : ℕ) : ℝ)
                + ((lookahead : ℕ) + 3 : ℝ) ≤ (n₂ : ℝ) - (⌊x0⌋₊ : ℝ) := by
              have hstep := (le_div_iff₀ hrate).mp h1
              rw [add_mul, mul_div_assoc', div_mul_cancel₀ _ hrate.ne',
                div_mul_cancel₀ _ hrate.ne'] at hstep; linarith
            have hx0_fl : x0 < (⌊x0⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x0
            have hU_eq : ((((bRefAt dep r p (localB dep r k_hi) + 1) * Bc
                  - (lookahead : ℕ) : ℕ) : ℝ)) = (n₂ : ℝ) + 1 - ((lookahead : ℕ) : ℝ) := by
              rw [Nat.cast_sub hgbk.2.2.2, show (n₂ : ℝ) + 1
                = (((bRefAt dep r p (localB dep r k_hi) + 1) * Bc : ℕ) : ℝ) by
                  dsimp only [n₂]
                  rw [Nat.cast_sub (Nat.mul_pos (Nat.succ_pos _) hB)]; push_cast; ring]
            obtain ⟨a', x', _, _, hpre_s, hx_le⟩ := ha0_M (a0 + 1) (Nat.lt_succ_self a0) (by omega)
            have hx'_eq : x' = x0 := by
              rw [hpre_succ, ha0_post] at hpre_s
              exact (Option.some.inj hpre_s |> Prod.mk.inj).2.symm
            rw [hx'_eq] at hx_le
            set H_tail := (Shi K).filter fun k => a0 + 1 ≤ k
            set P_all := (Finset.Ico (a0 + 1) (k_hi + 1)).filter fun j =>
              localG (c := c) (ermWindow := ermWindow) hC ha p r j
                (localCand (c := c) (ermWindow := ermWindow) hC ha p r j) = true
            have hdisj : Disjoint H_tail P_all := by
              rw [Finset.disjoint_left]; intro k hk1 hk2
              rw [Finset.mem_filter] at hk1 hk2
              rw [(Finset.mem_filter.mp hk1.1).2.2.1] at hk2; simp at hk2
            have hP_le : ((Finset.Ico (a0 + 1) (a + 1)).filter fun j =>
                  localG (c := c) (ermWindow := ermWindow) hC ha p r j
                    (localCand (c := c) (ermWindow := ermWindow) hC ha p r j) = true).card
                + H_tail.card ≤ k_hi - a0 := by
              have hP1 : ((Finset.Ico (a0 + 1) (a + 1)).filter fun j =>
                  localG (c := c) (ermWindow := ermWindow) hC ha p r j
                    (localCand (c := c) (ermWindow := ermWindow) hC ha p r j) = true).card
                  ≤ P_all.card := Finset.card_le_card (Finset.filter_subset_filter _
                (Finset.Ico_subset_Ico_right (show a + 1 ≤ k_hi + 1 by omega)))
              have hU := Finset.card_le_card (Finset.union_subset (fun k hk => by
                rw [Finset.mem_filter] at hk; rw [Finset.mem_Ico]
                exact ⟨hk.2, Nat.lt_succ_of_le (Finset.le_max' (Shi K) k hk.1)⟩)
                (Finset.filter_subset _ _) : H_tail ∪ P_all ⊆ Finset.Ico (a0 + 1) (k_hi + 1))
              rw [Finset.card_union_of_disjoint hdisj, Nat.card_Ico] at hU; omega
            have hP_r : (((Finset.Ico (a0 + 1) (a + 1)).filter fun j =>
                  localG (c := c) (ermWindow := ermWindow) hC ha p r j
                    (localCand (c := c) (ermWindow := ermWindow) hC ha p r j) = true).card : ℝ)
                + (H_tail.card : ℝ) ≤ ((k_hi - a0 : ℕ) : ℝ) := by exact_mod_cast hP_le
            have h1u_pos : 0 < 1 + u := by linarith
            rw [hU_eq] at hU_xa
            have hm1 := mul_le_mul_of_nonneg_left (show (((Finset.Ico (a0 + 1) (a + 1)).filter
                fun j => localG (c := c) (ermWindow := ermWindow) hC ha p r j
                  (localCand (c := c) (ermWindow := ermWindow) hC ha p r j) = true).card : ℝ)
                ≤ ((k_hi - a0 : ℕ) : ℝ) - (H_tail.card : ℝ) by linarith) h1u_pos.le
            have hstep_A : (1 + u) * (H_tail.card : ℝ)
                ≤ (1 + u - Real.exp (-(2 * maxClockLogRate))) * ((k_hi - a0 : ℕ) : ℝ) := by
              linarith [hC.hu_le]
            have hH_le : (H_tail.card : ℝ) ≤ zToR driftZ * ((k_hi - a0 : ℕ) : ℝ) := by
              have hdiv := (le_div_iff₀' h1u_pos).mpr hstep_A
              rw [mul_div_right_comm] at hdiv
              exact hdiv.trans (mul_le_mul_of_nonneg_right hdrift_ge (Nat.cast_nonneg _))
            have hcs : ((Shi K).card : ℝ) ≤ ((Shi a0).card : ℝ) + (H_tail.card : ℝ) := by
              have hsub : Shi K ⊆ Shi a0 ∪ H_tail := fun k hk => by
                rw [Finset.mem_union]; by_cases h1 : k < a0
                · left; rw [Finset.mem_filter, Finset.mem_Ico] at hk ⊢; exact ⟨⟨hk.1.1, h1⟩, hk.2⟩
                · right; rw [Finset.mem_filter]; refine ⟨hk, ?_⟩
                  have hne_a0 : k ≠ a0 := fun heq => by
                    subst heq; have h1' := (Finset.mem_filter.mp hk).2.2.1
                    rw [(hpost_inv k k x0 ha0_post).2.2.2.2.2.1, hga0] at h1'; simp at h1'
                  omega
              exact_mod_cast ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
            have hih := ih a0 (by omega)
            have htr_r : (((Trans a0).card + 1 : ℕ) : ℝ) ≤ (((Trans K).card + 1 : ℕ) : ℝ) := by
              have h1 : (Trans a0).card ≤ (Trans K).card := Finset.card_le_card
                (Finset.filter_subset_filter _
                  (Finset.Ico_subset_Ico_right (Nat.div_le_div_right (show a0 ≤ K by omega))))
              exact_mod_cast (show (Trans a0).card + 1 ≤ (Trans K).card + 1 by omega)
            have hlen_le : ((a0 - K0 : ℕ) : ℝ) + ((k_hi - a0 : ℕ) : ℝ)
                ≤ ((K - K0 : ℕ) : ℝ) := by
              exact_mod_cast (show (a0 - K0) + (k_hi - a0) ≤ K - K0 by omega)
            have hm_d := mul_le_mul_of_nonneg_left hlen_le hdrift_nn
            have hm_t := mul_le_mul_of_nonneg_right htr_r hMhi_nn
            linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        exact add_nonneg (mul_nonneg hdrift_nn (Nat.cast_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) hMhi_nn)

open Classical in
theorem local_muted_count_le {dep : Deployment H R} {lookahead : ℕ+} {c : Weights}
    {u adaptTime : ℝ} {ermWindow : ℕ} (hC : LocalPlayContract dep lookahead u)
    (hw : LocalWeightOk c) (ha : 0 < adaptTime)
    (p : UnifiedSpace H R) (r : Fin R) (hClk : ClkOk dep r p) (K : ℕ) :
    let w := unifiedWorld dep p; let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
    let Bs := dep.devBlockSize (some (dep.device r))
    let Mhi := (zToR (zMulHi ekZ deltaHiZ) + zToR laOverRZ) * dep.rate
    let bLo := 20 * mStart dep r p; let bHi := K / Bs + 1
    let mLo := mStart dep r p; let mHi := K / Bs / 20 + 1
    (((Finset.range K).filter fun k => σ.plays w lookahead r k = none).card : ℝ)
      ≤ ((bLo * Bs : ℕ) : ℝ) + 1 + Mhi
        + ((Bs + 1 : ℕ) : ℝ) * ((((Finset.Ico bLo bHi).filter fun b => ¬ NoXrun dep r p b).card : ℝ)
            + (((Finset.Ico bLo bHi).filter fun b => ¬ CapFrontier dep r p b).card : ℝ)
            + (((Finset.Ico bLo bHi).filter fun b => ¬ CapWinIntact dep r p (b / 20)).card : ℝ))
        + (((Bs + 1 : ℕ) : ℝ) + Mhi)
            * (((Finset.Ico bLo bHi).filter fun b => ¬ BlockSafe dep r p b).card : ℝ)
        + (((20 * (Bs + 1) : ℕ) : ℝ) + Mhi)
            * (((Finset.Ico mLo mHi).filter fun m => ¬ SuperSafe dep r p m).card : ℝ)
        + (zToR driftZ + 1 / dep.rate) * (K : ℝ) := by
  intro w σ Bs Mhi bLo bHi mLo mHi
  set Bc := dep.devBlockSize none; set K0 := bLo * Bs
  have hBs : 0 < Bs := dep.devBlockSize_pos (some (dep.device r))
  have hplays := (gapRun_props (c := c) (ermWindow := ermWindow) hC ha p r).2.2.1
  set Muted := (Finset.range K).filter fun k => σ.plays w lookahead r k = none
  set Sbad := (Finset.Ico K0 K).filter fun k => ¬ GoodBlock dep r p (localB dep r k)
  set Slo := (Finset.Ico K0 K).filter fun k => GoodBlock dep r p (localB dep r k)
    ∧ localG (c := c) (ermWindow := ermWindow) hC ha p r k
        (localCand (c := c) (ermWindow := ermWindow) hC ha p r k) = false
    ∧ localCand (c := c) (ermWindow := ermWindow) hC ha p r k
        < (bRefAt dep r p (localB dep r k) * Bc : ℝ) - 11 * dep.rate
  set Shi := (Finset.Ico K0 K).filter fun k => GoodBlock dep r p (localB dep r k)
    ∧ localG (c := c) (ermWindow := ermWindow) hC ha p r k
        (localCand (c := c) (ermWindow := ermWindow) hC ha p r k) = false
    ∧ (((bRefAt dep r p (localB dep r k) + 1) * Bc - (lookahead : ℕ) : ℕ) : ℝ)
        < localCand (c := c) (ermWindow := ermWindow) hC ha p r k
  have hcov : Muted ⊆ Finset.range K0 ∪ (Sbad ∪ (Slo ∪ Shi)) := fun k hk => by
    rw [Finset.mem_filter, Finset.mem_range] at hk
    by_cases h0 : k < K0
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr h0)
    · refine Finset.mem_union_right _ ?_
      have hk_ico : k ∈ Finset.Ico K0 K := Finset.mem_Ico.mpr ⟨by omega, hk.1⟩
      by_cases hgb : GoodBlock dep r p (localB dep r k)
      · refine Finset.mem_union_right _ ?_
        have hm : mStart dep r p ≤ localB dep r k / 20 := by
          have : bLo ≤ localB dep r k := (Nat.le_div_iff_mul_le hBs).mpr (by omega); omega
        have hsp := localNBlk_spec (c := c) (ermWindow := ermWindow) hC ha p r (localB dep r k)
        have hres := goodBlock_guard_and_target hC hw p (mem_speaker_block_div dep p r k) hsp.1
          hsp.2 hClk hm hgb
        have hgf : localG (c := c) (ermWindow := ermWindow) hC ha p r k
            (localCand (c := c) (ermWindow := ermWindow) hC ha p r k) = false := by
          by_contra hne; have hgt := Bool.eq_true_of_not_eq_false hne
          have hp := hplays k; simp only [hres.1, hgt, and_self, ↓reduceIte] at hp
          rw [hp] at hk; cases hk.2
        by_cases hlo : localCand (c := c) (ermWindow := ermWindow) hC ha p r k
            < (bRefAt dep r p (localB dep r k) * Bc : ℝ) - 11 * dep.rate
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk_ico, hgb, hgf, hlo⟩)
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk_ico, hgb, hgf, ?_⟩)
          by_contra hU; push Not at hlo hU
          have hgt := hres.2.2.2.2.2.2.2.1 _ hlo hU
          unfold localG at hgf; rw [hgt] at hgf; simp at hgf
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk_ico, hgb⟩)
  have hSbad_le : Sbad.card
      ≤ Bs * ((Finset.Ico bLo bHi).filter fun b => ¬ GoodBlock dep r p b).card := by
    have hsub : Sbad ⊆ ((Finset.Ico bLo bHi).filter fun b => ¬ GoodBlock dep r p b).biUnion
        fun b => Finset.Ico (b * Bs) ((b + 1) * Bs) := fun k hk => by
      rw [Finset.mem_filter, Finset.mem_Ico] at hk; rw [Finset.mem_biUnion]
      refine ⟨localB dep r k, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
        ⟨(Nat.le_div_iff_mul_le hBs).mpr hk.1.1,
          Nat.lt_succ_of_le (Nat.div_le_div_right hk.1.2.le)⟩, hk.2⟩, ?_⟩
      have h1 := (mem_block_iff (w.speaker r) (localB dep r k) k).mp
        (mem_speaker_block_div dep p r k)
      exact Finset.mem_Ico.mpr ⟨h1.1, h1.2⟩
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
    have h1 : ∀ b ∈ (Finset.Ico bLo bHi).filter fun b => ¬ GoodBlock dep r p b,
        (Finset.Ico (b * Bs) ((b + 1) * Bs)).card = Bs := fun b _ => by
      rw [Nat.card_Ico, Nat.succ_mul]; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_comm]
  have hbad_blks : ((Finset.Ico bLo bHi).filter fun b => ¬ GoodBlock dep r p b).card
      ≤ ((Finset.Ico bLo bHi).filter fun b => ¬ NoXrun dep r p b).card
        + ((Finset.Ico bLo bHi).filter fun b => ¬ CapFrontier dep r p b).card
        + ((Finset.Ico bLo bHi).filter fun b => ¬ CapWinIntact dep r p (b / 20)).card
        + ((Finset.Ico bLo bHi).filter fun b => ¬ BlockSafe dep r p b).card
        + 20 * ((Finset.Ico mLo mHi).filter fun m => ¬ SuperSafe dep r p m).card := by
    set S_sup := (Finset.Ico bLo bHi).filter fun b => ¬ SuperSafe dep r p (b / 20)
    have hsup_le : S_sup.card
        ≤ 20 * ((Finset.Ico mLo mHi).filter fun m => ¬ SuperSafe dep r p m).card := by
      have hsub : S_sup ⊆ ((Finset.Ico mLo mHi).filter fun m => ¬ SuperSafe dep r p m).biUnion
          fun m => Finset.Ico (20 * m) (20 * m + 20) := fun b hb => by
        rw [Finset.mem_filter, Finset.mem_Ico] at hb; rw [Finset.mem_biUnion]
        exact ⟨b / 20, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hb.2⟩,
          Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
      refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
      have h1 : ∀ m ∈ (Finset.Ico mLo mHi).filter fun m => ¬ SuperSafe dep r p m,
          (Finset.Ico (20 * m) (20 * m + 20)).card = 20 := fun m _ => by rw [Nat.card_Ico]; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsub : ((Finset.Ico bLo bHi).filter fun b => ¬ GoodBlock dep r p b)
        ⊆ ((Finset.Ico bLo bHi).filter fun b => ¬ NoXrun dep r p b)
          ∪ (((Finset.Ico bLo bHi).filter fun b => ¬ CapFrontier dep r p b)
            ∪ (((Finset.Ico bLo bHi).filter fun b => ¬ CapWinIntact dep r p (b / 20))
              ∪ (((Finset.Ico bLo bHi).filter fun b => ¬ BlockSafe dep r p b) ∪ S_sup))) := by
      intro b hb; rw [Finset.mem_filter] at hb
      by_cases h1 : NoXrun dep r p b
      · refine Finset.mem_union_right _ ?_; by_cases h2 : CapFrontier dep r p b
        · refine Finset.mem_union_right _ ?_; by_cases h3 : CapWinIntact dep r p (b / 20)
          · refine Finset.mem_union_right _ ?_; by_cases h4 : BlockSafe dep r p b
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb.1,
                fun h5 => hb.2 ⟨h1, h2, h3, h5, h4⟩⟩)
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb.1, h4⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb.1, h3⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb.1, h2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb.1, h1⟩)
    have hu := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _)) _))
    omega
  have htr_le : ((Finset.Ico bLo (K / Bs)).filter fun b =>
        ¬ SafeTarget dep r p b ∧ SafeTarget dep r p (b + 1)).card
      ≤ ((Finset.Ico bLo bHi).filter fun b => ¬ BlockSafe dep r p b).card
        + ((Finset.Ico mLo mHi).filter fun m => ¬ SuperSafe dep r p m).card := by
    set T1 := (Finset.Ico bLo (K / Bs)).filter fun b =>
      ¬ SafeTarget dep r p b ∧ SafeTarget dep r p (b + 1) ∧ ¬ BlockSafe dep r p b
    set T2 := (Finset.Ico bLo (K / Bs)).filter fun b =>
      ¬ SafeTarget dep r p b ∧ SafeTarget dep r p (b + 1) ∧ BlockSafe dep r p b
    have hsub : ((Finset.Ico bLo (K / Bs)).filter fun b =>
        ¬ SafeTarget dep r p b ∧ SafeTarget dep r p (b + 1)) ⊆ T1 ∪ T2 := fun b hb => by
      rw [Finset.mem_filter] at hb; rw [Finset.mem_union]
      by_cases hbs : BlockSafe dep r p b
      · exact Or.inr (Finset.mem_filter.mpr ⟨hb.1, hb.2.1, hb.2.2, hbs⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨hb.1, hb.2.1, hb.2.2, hbs⟩)
    have hT1 : T1.card ≤ ((Finset.Ico bLo bHi).filter fun b => ¬ BlockSafe dep r p b).card :=
      Finset.card_le_card fun b hb => by
        rw [Finset.mem_filter, Finset.mem_Ico] at hb ⊢; exact ⟨⟨hb.1.1, by omega⟩, hb.2.2.2⟩
    have hT2 : T2.card ≤ ((Finset.Ico mLo mHi).filter fun m => ¬ SuperSafe dep r p m).card := by
      refine Finset.card_le_card_of_injOn (fun b => b / 20) ?_ ?_
      · intro b hb; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hb ⊢
        dsimp only; exact ⟨⟨by omega, by omega⟩, fun hss => hb.2.1 ⟨hss, hb.2.2.2⟩⟩
      · intro b₁ hb₁ b₂ hb₂ heq
        have hb1m := Finset.mem_filter.mp (Finset.mem_coe.mp hb₁)
        have hb2m := Finset.mem_filter.mp (Finset.mem_coe.mp hb₂)
        have hm1 : b₁ % 20 = 19 := by
          have hne : b₁ / 20 ≠ (b₁ + 1) / 20 := fun h =>
            hb1m.2.1 ⟨h.symm ▸ hb1m.2.2.1.1, hb1m.2.2.2⟩
          omega
        have hm2 : b₂ % 20 = 19 := by
          have hne : b₂ / 20 ≠ (b₂ + 1) / 20 := fun h =>
            hb2m.2.1 ⟨h.symm ▸ hb2m.2.2.1.1, hb2m.2.2.2⟩
          omega
        dsimp only at heq; omega
    exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add hT1 hT2)
  have hcard_cov : Muted.card ≤ K0 + Sbad.card + Slo.card + Shi.card := by
    have h1 := (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _))
    rw [Finset.card_range] at h1; omega
  have hSlo := card_Slo_le (c := c) (ermWindow := ermWindow) hC hw ha p r hClk K
  have hShi := card_Shi_le (c := c) (ermWindow := ermWindow) hC hw ha p r hClk K
  have hMhi_nn : 0 ≤ Mhi := mul_nonneg (add_nonneg
    (div_nonneg (by exact_mod_cast (by decide +kernel : (0 : ℤ) ≤ zMulHi ekZ deltaHiZ))
      zScale_pos_real.le)
    (div_nonneg (by exact_mod_cast (by decide +kernel : (0 : ℤ) ≤ laOverRZ))
      zScale_pos_real.le)) dep.rate_pos.le
  have hdrift_nn : 0 ≤ zToR driftZ := div_nonneg
    (by exact_mod_cast (by decide +kernel : (0 : ℤ) ≤ driftZ)) zScale_pos_real.le
  have hK_le : ((K - K0 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K K0
  have hSbad_r : (Sbad.card : ℝ)
      ≤ (Bs : ℝ) * (((Finset.Ico bLo bHi).filter fun b => ¬ GoodBlock dep r p b).card : ℝ) := by
    exact_mod_cast hSbad_le
  have hbad_r : (((Finset.Ico bLo bHi).filter fun b => ¬ GoodBlock dep r p b).card : ℝ)
      ≤ (((Finset.Ico bLo bHi).filter fun b => ¬ NoXrun dep r p b).card : ℝ)
        + (((Finset.Ico bLo bHi).filter fun b => ¬ CapFrontier dep r p b).card : ℝ)
        + (((Finset.Ico bLo bHi).filter fun b => ¬ CapWinIntact dep r p (b / 20)).card : ℝ)
        + (((Finset.Ico bLo bHi).filter fun b => ¬ BlockSafe dep r p b).card : ℝ)
        + 20 * (((Finset.Ico mLo mHi).filter fun m => ¬ SuperSafe dep r p m).card : ℝ) := by
    exact_mod_cast hbad_blks
  have htr_r : (((Finset.Ico bLo (K / Bs)).filter fun b =>
        ¬ SafeTarget dep r p b ∧ SafeTarget dep r p (b + 1)).card : ℝ)
      ≤ (((Finset.Ico bLo bHi).filter fun b => ¬ BlockSafe dep r p b).card : ℝ)
        + (((Finset.Ico mLo mHi).filter fun m => ¬ SuperSafe dep r p m).card : ℝ) := by
    exact_mod_cast htr_le
  have hcov_r : (Muted.card : ℝ)
      ≤ (K0 : ℝ) + (Sbad.card : ℝ) + (Slo.card : ℝ) + (Shi.card : ℝ) := by
    exact_mod_cast hcard_cov
  have hm_tr := mul_le_mul_of_nonneg_right htr_r hMhi_nn
  have hm_bad := mul_le_mul_of_nonneg_left hbad_r (by positivity : (0 : ℝ) ≤ (Bs : ℝ) + 1)
  have hm_dr := mul_le_mul_of_nonneg_left hK_le hdrift_nn
  have hm_rt : ((K - K0 : ℕ) : ℝ) / dep.rate ≤ (1 / dep.rate) * (K : ℝ) := by
    rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hK_le dep.rate_pos.le
  push_cast at hShi ⊢; linarith

end DeterministicPlayout

end Unisono.Solutions.Adaptive.Unified
