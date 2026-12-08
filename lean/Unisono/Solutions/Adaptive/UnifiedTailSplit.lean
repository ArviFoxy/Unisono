/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedTailBound
public import Unisono.Solutions.Adaptive.UnifiedRoughnessBound
public import Unisono.Solutions.Adaptive.UnifiedRemotePlay

/-!
# Unified Realistic Hardware Contract and Estimation-Driven Tail-Split Cost Bounds

Replaces worst-case `L²` (`43² / 91²`) and phantom `(exp(2κ) - 1 + u) * rate` terms in
`UnifiedTailBound` with estimation- and control-driven bounds over one unified realistic hardware
contract covering local, remote, multi-host, and hybrid deployments simultaneously:

1. **`RealisticDeployContract` (`Section 1`):** one zero-leakage hardware contract (`44.1+ kHz`,
   `1–11 ms` blocks, `100 ms – 1 s` capture ring, `lookahead ≤ 32`, `exp(2κ) - 1 < u ≤ 1 / 100`,
   and network budget headroom implying `RemotePlayContract`), with concrete `48 kHz / 5 ms /
   500 ms ring` witnesses for local (`Unit, 1`), 2-host remote (`Fin 2, 1`), 3-host 2-speaker
   remote (`Fin 3, 2`), and 2-host hybrid (`Fin 2, 2`) deployments.
2. **Localized gap-only missed-sample & discontinuity bounds (`Section 2`):**
   `localized_sum_missedAt_le` eliminates the `(exp(2κ) - 1 + u) * K` term completely, charging
   only bad samples `B(K)` and closed bad excursions `E(K)` scaled by the good-sample latency cap
   `L_good` (not `L_hard`), while `L_hard` appears only in an `O(1)` boundary term that vanishes
   in `longRun`.
3. **Sample-lag-to-frame-latency bridge (`Section 3`):** connects per-sample playout lag bounds to
   `World.latency`, `World.syncCost`, `World.latencyCost`, and `World.trackingCost` within
   `3 * exp κ / dep.rate`.
4. **Master estimation-driven tail-split cost ceiling (`Section 4`):** polymorphic over ANY
   probability measure `μ` on `UnifiedSpace H R` (both full prior `unifiedMeasure` and any
   positive-mass slice `sliceMeasure S`) and arbitrary `Weights` (including natural all-6-nonzero
   weights and low-latency mode `c.tracking = 0 < c.latency`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

/-! ## Section 1: Unified Realistic Hardware Contract (`RealisticDeployContract`) -/

section RealisticContract

/-- **Unified zero-leakage realistic hardware contract (`RealisticDeployContract`):** depends
strictly on the known deployment `(dep, lookahead, u)` with zero environment parameters,
simultaneously covering local, remote, multi-host, and hybrid deployments on standard audio
hardware (`44.1+ kHz`, `1–11 ms` blocks, `100 ms – 1 s` capture ring, `lookahead ≤ 32`). -/
structure RealisticDeployContract (dep : Deployment H R) (lookahead : ℕ+) (u : ℝ) : Prop where
  hR : 0 < R
  hrate : 44100 ≤ dep.rate
  hcapDur_lo : 1 / 1000 ≤ (dep.devBlockSize none : ℝ) / dep.rate
  hcapDur_hi : (dep.devBlockSize none : ℝ) / dep.rate ≤ 11 / 1000
  houtDur_lo : ∀ r : Fin R, 1 / 1000 ≤ (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
  houtDur_hi : ∀ r : Fin R, (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate ≤ 11 / 1000
  hlead_lo : ∀ r : Fin R, 1 / 1000 ≤ dep.speakerLead r
  hlead_hi : ∀ r : Fin R, dep.speakerLead r ≤ 1 / 100
  hcapBuf_lo : 1 / 10 ≤ (dep.captureBuffer : ℝ) * ((dep.devBlockSize none : ℝ) / dep.rate)
  hcapBuf_hi : (dep.captureBuffer : ℝ) * ((dep.devBlockSize none : ℝ) / dep.rate) ≤ 1
  hlookahead_le_cap : (lookahead : ℕ) ≤ dep.devBlockSize none
  hlookahead_le_32 : (lookahead : ℕ) ≤ 32
  hu_gt_clk : Real.exp (2 * maxClockLogRate) - 1 < u
  hu_le : u ≤ 1 / 100
  messages_ge : 4 * (Nat.floor (dep.rate / (dep.devBlockSize none : ℝ) * physRateBound) + 1)
    + 4 * dep.captureBuffer + 64 ≤ dep.messages
  frames_ge : 3 * ((Nat.floor (dep.rate / (dep.devBlockSize none : ℝ) * physRateBound) + 1)
    + dep.captureBuffer + 4) * dep.devBlockSize none ≤ dep.frames

theorem RealisticDeployContract.hu_nonneg {dep : Deployment H R} {lookahead : ℕ+} {u : ℝ}
    (hC : RealisticDeployContract dep lookahead u) : 0 ≤ u := by
  have h1 : (1 : ℝ) ≤ Real.exp (2 * maxClockLogRate) :=
    Real.one_le_exp (by unfold maxClockLogRate; norm_num)
  linarith [hC.hu_gt_clk]

theorem RealisticDeployContract.hu_le_half {dep : Deployment H R} {lookahead : ℕ+} {u : ℝ}
    (hC : RealisticDeployContract dep lookahead u) : u ≤ 1 / 2 :=
  hC.hu_le.trans (by norm_num)

theorem RealisticDeployContract.capBuf_ge_two {dep : Deployment H R} {lookahead : ℕ+} {u : ℝ}
    (hC : RealisticDeployContract dep lookahead u) : 2 ≤ dep.captureBuffer := by
  have h1 := hC.hcapBuf_lo
  have h2 := hC.hcapDur_hi
  have hcb_pos : (0 : ℝ) ≤ (dep.captureBuffer : ℝ) := Nat.cast_nonneg _
  have hge : (2 : ℝ) ≤ (dep.captureBuffer : ℝ) := by nlinarith
  exact_mod_cast hge

/-- Every networked deployment satisfying `RealisticDeployContract` automatically satisfies
`RemotePlayContract` (activating `(6, 4)` MDS-FEC, ARQ headroom, and `≥ 4` control probes/s). -/
theorem RealisticDeployContract.toRemotePlayContract {dep : Deployment H R} {lookahead : ℕ+} {u : ℝ}
    (hC : RealisticDeployContract dep lookahead u) (hrem : ∃ r : Fin R, dep.host r ≠ dep.sender) :
    RemotePlayContract dep lookahead u where
  hasRemote := hrem
  speed_nonneg := hC.hu_nonneg
  speed_lt_one := lt_of_le_of_lt hC.hu_le (by norm_num)
  lookahead_le_capBlock := hC.hlookahead_le_cap
  capBuf_ge := hC.capBuf_ge_two
  capBuf_dur_le := hC.hcapBuf_hi.trans (by norm_num)
  messages_ge := hC.messages_ge
  frames_ge := hC.frames_ge

private theorem exp_two_maxClockLogRate_sub_one_lt_two_hundredth :
    Real.exp (2 * maxClockLogRate) - 1 < 1 / 200 := by
  rw [show 2 * maxClockLogRate = (1 / 1000 : ℝ) by unfold maxClockLogRate; norm_num]
  have hbd := Real.exp_bound (x := (1 / 1000 : ℝ)) (n := 2) (by norm_num) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat] at hbd
  have habs := (abs_le.mp hbd).2; norm_num at habs; linarith

private theorem floor_48k_240_eq :
    Nat.floor ((48000 : ℝ) / ((240 : ℕ) : ℝ) * physRateBound) = 200 := by
  change Nat.floor ((48000 : ℝ) / ((240 : ℕ) : ℝ) * (10006 / 10000)) = 200
  rw [Nat.floor_eq_iff (by norm_num)]; exact ⟨by norm_num, by norm_num⟩

/-- Realistic `48 kHz / 240-frame (5 ms) / 500 ms capture ring` single-host local deployment. -/
def local48kDep : Deployment Unit 1 where
  rate := 48000
  rate_pos := by norm_num
  sender := ()
  host := fun _ => ()
  hosts_covered := fun h => Or.inl (Subsingleton.elim h ())
  device := fun r => r
  device_idem := fun _ => rfl
  device_host := fun _ => rfl
  devBlockSize := fun _ => 240
  devBlockSize_pos := fun _ => by decide
  speakerLead := fun _ => 1 / 200
  speakerLead_pos := fun _ => by norm_num
  captureBuffer := 100
  captureBuffer_pos := by decide
  messages := 2000
  messages_pos := by decide
  frames := 240000
  frames_pos := by decide

/-- Realistic `48 kHz / 240-frame (5 ms) / 500 ms capture ring` 2-host remote deployment. -/
def remote2Host48kDep : Deployment (Fin 2) 1 where
  rate := 48000
  rate_pos := by norm_num
  sender := 0
  host := fun _ => 1
  hosts_covered := fun h => by fin_cases h; exact Or.inl rfl; exact Or.inr ⟨0, rfl⟩
  device := fun r => r
  device_idem := fun _ => rfl
  device_host := fun _ => rfl
  devBlockSize := fun _ => 240
  devBlockSize_pos := fun _ => by decide
  speakerLead := fun _ => 1 / 200
  speakerLead_pos := fun _ => by norm_num
  captureBuffer := 100
  captureBuffer_pos := by decide
  messages := 2000
  messages_pos := by decide
  frames := 240000
  frames_pos := by decide

/-- Realistic `48 kHz / 240-frame (5 ms) / 500 ms capture ring` 3-host 2-remote-speaker deployment
(sender `0`, speakers on distinct remote hosts `1` and `2`). -/
def remote3Host2Spk48kDep : Deployment (Fin 3) 2 where
  rate := 48000
  rate_pos := by norm_num
  sender := 0
  host := fun r => if r = 0 then 1 else 2
  hosts_covered := fun h => by
    fin_cases h
    · exact Or.inl rfl
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inr ⟨1, rfl⟩
  device := fun r => r
  device_idem := fun _ => rfl
  device_host := fun _ => rfl
  devBlockSize := fun _ => 240
  devBlockSize_pos := fun _ => by decide
  speakerLead := fun _ => 1 / 200
  speakerLead_pos := fun _ => by norm_num
  captureBuffer := 100
  captureBuffer_pos := by decide
  messages := 2000
  messages_pos := by decide
  frames := 240000
  frames_pos := by decide

/-- Realistic `48 kHz / 240-frame (5 ms) / 500 ms capture ring` 2-host hybrid deployment
(sender `0` drives local speaker `0`, remote host `1` drives remote speaker `1`). -/
def hybrid2Host2Spk48kDep : Deployment (Fin 2) 2 where
  rate := 48000
  rate_pos := by norm_num
  sender := 0
  host := fun r => if r = 0 then 0 else 1
  hosts_covered := fun h => by
    fin_cases h
    · exact Or.inl rfl
    · exact Or.inr ⟨1, rfl⟩
  device := fun r => r
  device_idem := fun _ => rfl
  device_host := fun _ => rfl
  devBlockSize := fun _ => 240
  devBlockSize_pos := fun _ => by decide
  speakerLead := fun _ => 1 / 200
  speakerLead_pos := fun _ => by norm_num
  captureBuffer := 100
  captureBuffer_pos := by decide
  messages := 2000
  messages_pos := by decide
  frames := 240000
  frames_pos := by decide

private theorem realistic48k_of_params {dep : Deployment H R} (hR : 0 < R)
    (hr : dep.rate = 48000) (hbs : ∀ x, dep.devBlockSize x = 240)
    (hl : ∀ r, dep.speakerLead r = 1 / 200) (hcb : dep.captureBuffer = 100)
    (hm : dep.messages = 2000) (hf : dep.frames = 240000) :
    RealisticDeployContract dep ⟨8, by decide⟩ (1 / 200) := by
  refine ⟨hR, by rw [hr]; norm_num, by rw [hr, hbs]; norm_num, by rw [hr, hbs]; norm_num,
    fun r => by rw [hr, hbs]; norm_num, fun r => by rw [hr, hbs]; norm_num,
    fun r => by rw [hl]; norm_num, fun r => by rw [hl]; norm_num,
    by rw [hr, hbs, hcb]; norm_num, by rw [hr, hbs, hcb]; norm_num,
    by rw [hbs]; decide, by decide, exp_two_maxClockLogRate_sub_one_lt_two_hundredth,
    by norm_num, ?_, ?_⟩
  · rw [hr, hbs, hcb, hm, floor_48k_240_eq]; omega
  · rw [hr, hbs, hcb, hf, floor_48k_240_eq]; omega

theorem local48kDep_realistic :
    RealisticDeployContract local48kDep ⟨8, by decide⟩ (1 / 200) :=
  realistic48k_of_params (by decide) rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl

theorem remote2Host48kDep_realistic :
    RealisticDeployContract remote2Host48kDep ⟨8, by decide⟩ (1 / 200) :=
  realistic48k_of_params (by decide) rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl

theorem remote3Host2Spk48kDep_realistic :
    RealisticDeployContract remote3Host2Spk48kDep ⟨8, by decide⟩ (1 / 200) :=
  realistic48k_of_params (by decide) rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl

theorem hybrid2Host2Spk48kDep_realistic :
    RealisticDeployContract hybrid2Host2Spk48kDep ⟨8, by decide⟩ (1 / 200) :=
  realistic48k_of_params (by decide) rfl (fun _ => rfl) (fun _ => rfl) rfl rfl rfl

end RealisticContract

/-! ## Section 2: Localized Gap-Only Missed-Sample and Discontinuity Bounds -/

section LocalizedMissedAndDisc

private theorem missedAt_gap_le_one {plays : ℕ → Option ℝ} {j k : ℕ} {x y : ℝ}
    (hjk : j + 1 < k) (hxy : x + 1 ≤ y)
    (hfg : Nat.findGreatest (fun i => (plays i).isSome) (k - 1) = j)
    (hx : plays j = some x) (hy : plays k = some y) :
    (missedAt plays k : ℝ) ≤ (y - x) - 1 := by
  have hex : ∃ i < k, (plays i).isSome := ⟨j, by omega, by simp [hx]⟩
  unfold missedAt; rw [hy]; dsimp only; rw [ite_eq_left hex, hfg, hx]; dsimp only
  have hb0 : ⌊1 - (y - x)⌋.toNat = 0 :=
    Int.toNat_eq_zero.mpr (Int.floor_le_iff.mpr (by norm_num; linarith))
  rw [hb0, add_zero]
  by_cases hp : 0 ≤ ⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)
  · have hcast : ((⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat : ℝ)
        = (⌊y - x - 1⌋ : ℝ) - ((k - 1 - j : ℕ) : ℝ) := by
      have h := Int.toNat_of_nonneg hp
      have hc : (((⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat : ℤ) : ℝ)
          = ((⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)) : ℝ) := by exact_mod_cast h
      simpa only [Int.cast_natCast, Int.cast_sub] using hc
    rw [hcast]
    have hfl : (⌊y - x - 1⌋ : ℝ) ≤ y - x - 1 := Int.floor_le _
    have hnn : (0 : ℝ) ≤ ((k - 1 - j : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · have hf0 : (⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat = 0 :=
      Int.toNat_eq_zero.mpr (by omega)
    rw [hf0]; simp; linarith

private theorem findGreatest_eq_of_tail {plays : ℕ → Option ℝ} {kₘ K : ℕ} {xₘ : ℝ}
    (hmK : kₘ < K) (hxm : plays kₘ = some xₘ) (htail : ∀ j, kₘ < j → j < K → plays j = none) :
    Nat.findGreatest (fun j => (plays j).isSome) (K - 1) = kₘ := by
  refine le_antisymm ?_ (Nat.le_findGreatest (by omega) (by simp [hxm]))
  by_contra hgt; push Not at hgt
  have hle : Nat.findGreatest (fun j => (plays j).isSome) (K - 1) ≤ K - 1 :=
    Nat.findGreatest_le (K - 1)
  have hspec := Nat.findGreatest_spec (P := fun j => (plays j).isSome) (n := K - 1)
    (m := kₘ) (by omega) (by simp [hxm])
  have hnone := htail (Nat.findGreatest (fun j => (plays j).isSome) (K - 1)) hgt (by omega)
  rw [hnone] at hspec; simp at hspec

private theorem step_missedAt_add_le {plays : ℕ → Option ℝ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hadj : ∀ k x y, plays k = some x → plays (k + 1) = some y → |y - x - 1| ≤ u)
    (hgap_step : ∀ j k x y, j + 1 < k → plays j = some x → plays k = some y → x + 1 ≤ y)
    {kₘ K : ℕ} {xₘ y : ℝ} (hmK : kₘ < K) (hxm : plays kₘ = some xₘ)
    (htail : ∀ j, kₘ < j → j < K → plays j = none) (hK : plays K = some y) :
    (missedAt plays K : ℝ) ≤ (y - xₘ) - (1 - u) := by
  have hfg := findGreatest_eq_of_tail hmK hxm htail
  by_cases hcont : kₘ + 1 = K
  · have hstep := hadj kₘ xₘ y hxm (hcont ▸ hK)
    have hm0 := hcont ▸ missedAt_eq_zero_of_continuous_withinStep hu1 hxm (hcont ▸ hK) hstep
    rw [hm0, Nat.cast_zero]; linarith [(abs_le.mp hstep).1]
  · have hlt : kₘ + 1 < K := by omega
    have h1 := missedAt_gap_le_one hlt (hgap_step kₘ K xₘ y hlt hxm hK) hfg hxm hK
    linarith

private theorem localized_missedAt_pot {plays : ℕ → Option ℝ} {Good : ℕ → Prop} [DecidablePred Good]
    {u A C_good C_hard : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hA1 : 1 ≤ A)
    (hCg : 0 ≤ C_good) (hCh : 0 ≤ C_hard)
    (hadj : ∀ k x y, plays k = some x → plays (k + 1) = some y → |y - x - 1| ≤ u)
    (hgap_step : ∀ j k x y, j + 1 < k → plays j = some x → plays k = some y → x + 1 ≤ y)
    (hgood_play : ∀ k, Good k → ∃ x, plays k = some x)
    (hjump_good : ∀ g k x_g x_k, g < k → Good g → Good k → plays g = some x_g →
      plays k = some x_k → x_k - x_g ≤ A * ((k : ℝ) - (g : ℝ)) + C_good)
    (hjump_all : ∀ j k x_j x_k, j ≤ k → plays j = some x_j → plays k = some x_k →
      x_k - x_j ≤ A * ((k : ℝ) - (j : ℝ)) + C_hard) :
    ∀ K : ℕ,
      let B := ((Finset.range K).filter fun k => ¬ Good k).card
      let E := ((Finset.range K).filter fun k => Good k ∧ 0 < k ∧ ¬ Good (k - 1)).card
      let α := A - 1 + u
      let S := ∑ k ∈ Finset.range K, (missedAt plays k : ℝ)
      ((∀ k < K, ¬ Good k) ∧ B = K
        ∧ (((∀ k < K, plays k = none) ∧ S = (K : ℝ))
          ∨ ∃ k₁ kₘ x₁ xₘ Nplay Nnone, k₁ ≤ kₘ ∧ kₘ < K ∧ plays k₁ = some x₁ ∧ plays kₘ = some xₘ
              ∧ (∀ j, kₘ < j → j < K → plays j = none) ∧ Nplay + Nnone + 1 = K
              ∧ S ≤ (Nnone : ℝ) + (xₘ - x₁) - (1 - u) * (Nplay : ℝ)))
      ∨ ∃ g kₘ x_g xₘ Nplay_t Nnone_t,
          g ≤ kₘ ∧ kₘ < K ∧ Good g ∧ (∀ j, g < j → j < K → ¬ Good j)
          ∧ plays g = some x_g ∧ plays kₘ = some xₘ ∧ (∀ j, kₘ < j → j < K → plays j = none)
          ∧ Nplay_t + Nnone_t = K - 1 - g ∧ K - 1 - g ≤ B
          ∧ S ≤ (2 + 2 * α) * ((B - (K - 1 - g) : ℕ) : ℝ) + C_good * (E : ℝ) + C_hard
                + (Nnone_t : ℝ) + (xₘ - x_g) - (1 - u) * (Nplay_t : ℝ) := by
  have hα0 : 0 ≤ A - 1 + u := by linarith
  intro K
  induction K with
  | zero =>
      left; exact ⟨fun _ h => by omega, by simp, Or.inl ⟨fun _ h => by omega, by simp⟩⟩
  | succ K ih =>
      set α := A - 1 + u
      have hB_succ : ((Finset.range (K + 1)).filter fun k => ¬ Good k).card
          = ((Finset.range K).filter fun k => ¬ Good k).card + if ¬ Good K then 1 else 0 := by
        by_cases h : Good K <;> simp [Finset.range_add_one, Finset.filter_insert, h]
      have hE_succ : ((Finset.range (K + 1)).filter fun k => Good k ∧ 0 < k ∧ ¬ Good (k - 1)).card
          = ((Finset.range K).filter fun k => Good k ∧ 0 < k ∧ ¬ Good (k - 1)).card
            + if Good K ∧ 0 < K ∧ ¬ Good (K - 1) then 1 else 0 := by
        by_cases h : Good K ∧ 0 < K ∧ ¬ Good (K - 1) <;>
          simp [Finset.range_add_one, Finset.filter_insert, h]
      set B := ((Finset.range K).filter fun k => ¬ Good k).card
      set E := ((Finset.range K).filter fun k => Good k ∧ 0 < k ∧ ¬ Good (k - 1)).card
      set S := ∑ k ∈ Finset.range K, (missedAt plays k : ℝ)
      rcases ih with ⟨hnoG, hBK, hC1⟩ | ⟨g, kₘ, x_g, xₘ, Np, Nn, hgm, hmK, hGg, hnoGt, hxg, hxm,
          htail, hcnt, hleB, hpot⟩
      · by_cases hGK : Good K
        · -- Transition Case 1 -> Case 2 at `g' = K`
          right
          obtain ⟨y, hK⟩ := hgood_play K hGK
          have hB1 : ((Finset.range (K + 1)).filter fun k => ¬ Good k).card = K := by
            rw [hB_succ, ite_eq_right (not_not.mpr hGK), add_zero, hBK]
          refine ⟨K, K, y, y, 0, 0, le_rfl, Nat.lt_succ_self K, hGK, fun _ h1 h2 => by omega,
            hK, hK, fun _ h1 h2 => by omega, by omega, by omega, ?_⟩
          have hE_le : (0 : ℝ) ≤ C_good * (((Finset.range (K + 1)).filter
              fun k => Good k ∧ 0 < k ∧ ¬ Good (k - 1)).card : ℝ) :=
            mul_nonneg hCg (Nat.cast_nonneg _)
          rw [Finset.sum_range_succ, hB1]
          simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.sub_zero, Nat.cast_zero, sub_self,
            mul_zero, add_zero, sub_zero]
          rcases hC1 with ⟨hallNone, hSK⟩ | ⟨k₁, kₘ, x₁, xₘ, Np, Nn, h1m, hmK, hx1, hxm, htail,
              hcnt, hpot⟩
          · have hm0 : missedAt plays K = 0 := by
              unfold missedAt; rw [hK]; dsimp only
              have hno : ¬ ∃ j < K, (plays j).isSome := by
                rintro ⟨j, hj, hjs⟩; rw [hallNone j hj] at hjs; simp at hjs
              simp [hno]
            rw [hm0, Nat.cast_zero, add_zero]; change S ≤ _; rw [hSK]
            have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
            nlinarith
          · have hm_le := step_missedAt_add_le hu0 hu1 hadj hgap_step hmK hxm htail hK
            have hjmp := hjump_all k₁ K x₁ y (by omega) hx1 hK
            have hsubK : (K : ℝ) - (k₁ : ℝ) ≤ (K : ℝ) := by
              have : (0 : ℝ) ≤ (k₁ : ℝ) := Nat.cast_nonneg _; linarith
            have hcntR : (Np : ℝ) + (Nn : ℝ) + 1 = (K : ℝ) := by exact_mod_cast hcnt
            have hNn_le : (Nn : ℝ) ≤ (K : ℝ) := by
              have : (0 : ℝ) ≤ (Np : ℝ) := Nat.cast_nonneg _; linarith
            have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
            change S + (missedAt plays K : ℝ) ≤ _
            nlinarith
        · -- Stay in Case 1 (`¬ Good K`)
          left
          have hnoG' : ∀ k < K + 1, ¬ Good k := fun k hk => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
            · exact hnoG k hlt
            · exact hGK
          have hB1 : ((Finset.range (K + 1)).filter fun k => ¬ Good k).card = K + 1 := by
            rw [hB_succ, ite_eq_left hGK, hBK]
          refine ⟨hnoG', hB1, ?_⟩
          rcases hC1 with ⟨hallNone, hSK⟩ | ⟨k₁, kₘ, x₁, xₘ, Np, Nn, h1m, hmK, hx1, hxm, htail,
              hcnt, hpot⟩
          · cases hK : plays K with
            | none =>
                left; refine ⟨fun k hk => ?_, ?_⟩
                · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
                  · exact hallNone k hlt
                  · exact hK
                · rw [Finset.sum_range_succ]; change S + (missedAt plays K : ℝ) = _
                  rw [hSK, show missedAt plays K = 1 by simp [missedAt, hK]]; push_cast; ring
            | some y =>
                right
                have hm0 : missedAt plays K = 0 := by
                  unfold missedAt; rw [hK]; dsimp only
                  have hno : ¬ ∃ j < K, (plays j).isSome := by
                    rintro ⟨j, hj, hjs⟩; rw [hallNone j hj] at hjs; simp at hjs
                  simp [hno]
                refine ⟨K, K, y, y, 0, K, le_rfl, Nat.lt_succ_self K, hK, hK,
                  fun _ h1 h2 => by omega, by omega, ?_⟩
                rw [Finset.sum_range_succ]; change S + (missedAt plays K : ℝ) ≤ _
                rw [hSK, hm0]; simp
          · right
            cases hK : plays K with
            | none =>
                refine ⟨k₁, kₘ, x₁, xₘ, Np, Nn + 1, h1m, by omega, hx1, hxm, fun j h1 h2 => ?_,
                  by omega, ?_⟩
                · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | rfl
                  · exact htail j h1 hlt
                  · exact hK
                · rw [Finset.sum_range_succ]; change S + (missedAt plays K : ℝ) ≤ _
                  rw [show missedAt plays K = 1 by simp [missedAt, hK]]; push_cast; linarith
            | some y =>
                have hm_le := step_missedAt_add_le hu0 hu1 hadj hgap_step hmK hxm htail hK
                refine ⟨k₁, K, x₁, y, Np + 1, Nn, by omega, Nat.lt_succ_self K, hx1, hK,
                  fun _ h1 h2 => by omega, by omega, ?_⟩
                rw [Finset.sum_range_succ]; change S + (missedAt plays K : ℝ) ≤ _
                push_cast; linarith
      · -- From Case 2 (last `Good` is `g < K`)
        right
        by_cases hGK : Good K
        · -- Close bad excursion (or continue `Good` run) at `g' = K`
          obtain ⟨y, hK⟩ := hgood_play K hGK
          have hB1 : ((Finset.range (K + 1)).filter fun k => ¬ Good k).card = B := by
            rw [hB_succ, ite_eq_right (not_not.mpr hGK), add_zero]
          refine ⟨K, K, y, y, 0, 0, le_rfl, Nat.lt_succ_self K, hGK, fun _ h1 h2 => by omega,
            hK, hK, fun _ h1 h2 => by omega, by omega, by omega, ?_⟩
          rw [Finset.sum_range_succ, hB1]
          simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.sub_zero, Nat.cast_zero, sub_self,
            mul_zero, add_zero, sub_zero]
          by_cases hcont : g + 1 = K
          · have hkm_eq : kₘ = g := by omega
            have hNp0 : Np = 0 := by omega
            have hNn0 : Nn = 0 := by omega
            have hx_eq : xₘ = x_g := by
              rw [hkm_eq] at hxm; rw [hxg] at hxm; exact (Option.some.inj hxm).symm
            have hstep := hadj g x_g y hxg (hcont ▸ hK)
            have hm0 := hcont ▸ missedAt_eq_zero_of_continuous_withinStep hu1 hxg (hcont ▸ hK) hstep
            have hE_eq : ((Finset.range (K + 1)).filter
                fun k => Good k ∧ 0 < k ∧ ¬ Good (k - 1)).card = E := by
              rw [hE_succ, ite_eq_right (fun h => h.2.2 (by rwa [show K - 1 = g by omega])),
                add_zero]
            have hsub0 : K - 1 - g = 0 := by omega
            rw [hE_eq, hm0, Nat.cast_zero, add_zero]
            rw [hsub0, Nat.sub_zero, hNp0, hNn0, hx_eq] at hpot
            simp only [Nat.cast_zero, sub_self, mul_zero, add_zero, sub_zero] at hpot
            exact hpot
          · have hglt : g + 1 < K := by omega
            have hE1 : ((Finset.range (K + 1)).filter
                fun k => Good k ∧ 0 < k ∧ ¬ Good (k - 1)).card = E + 1 := by
              rw [hE_succ, ite_eq_left ⟨hGK, by omega, hnoGt (K - 1) (by omega) (by omega)⟩]
            have hm_le := step_missedAt_add_le hu0 hu1 hadj hgap_step hmK hxm htail hK
            have hjmp := hjump_good g K x_g y (by omega) hGg hGK hxg hK
            set t := K - 1 - g
            have ht1 : 1 ≤ t := by omega
            have hKg : (K : ℝ) - (g : ℝ) = (t : ℝ) + 1 := by
              have h1 : t + g + 1 = K := by omega
              have h2 : ((t + g + 1 : ℕ) : ℝ) = (K : ℝ) := by exact_mod_cast h1
              push_cast at h2; linarith
            have hBsplit : ((B - t : ℕ) : ℝ) + (t : ℝ) = (B : ℝ) := by
              have h1 : (B - t) + t = B := Nat.sub_add_cancel hleB
              have h2 : (((B - t) + t : ℕ) : ℝ) = (B : ℝ) := by exact_mod_cast h1
              push_cast at h2; linarith
            have hcntR : (Np : ℝ) + (Nn : ℝ) = (t : ℝ) := by exact_mod_cast hcnt
            have ht1R : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
            have hNn0 : (0 : ℝ) ≤ (Nn : ℝ) := Nat.cast_nonneg _
            have hNp0 : (0 : ℝ) ≤ (Np : ℝ) := Nat.cast_nonneg _
            rw [hE1]; push_cast
            change S + (missedAt plays K : ℝ) ≤ _
            nlinarith
        · -- Extend bad tail (`¬ Good K`)
          have hB1 : ((Finset.range (K + 1)).filter fun k => ¬ Good k).card = B + 1 := by
            rw [hB_succ, ite_eq_left hGK]
          have hE1 : ((Finset.range (K + 1)).filter
              fun k => Good k ∧ 0 < k ∧ ¬ Good (k - 1)).card = E := by
            rw [hE_succ, ite_eq_right (fun h => hGK h.1), add_zero]
          have hnoGt' : ∀ j, g < j → j < K + 1 → ¬ Good j := fun j h1 h2 => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | rfl
            · exact hnoGt j h1 hlt
            · exact hGK
          have hsub_eq : B + 1 - (K + 1 - 1 - g) = B - (K - 1 - g) := by omega
          cases hK : plays K with
          | none =>
              refine ⟨g, kₘ, x_g, xₘ, Np, Nn + 1, hgm, by omega, hGg, hnoGt', hxg, hxm,
                fun j h1 h2 => ?_, by omega, by rw [hB1]; omega, ?_⟩
              · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | rfl
                · exact htail j h1 hlt
                · exact hK
              · rw [Finset.sum_range_succ, hB1, hE1, hsub_eq]
                change S + (missedAt plays K : ℝ) ≤ _
                rw [show missedAt plays K = 1 by simp [missedAt, hK]]; push_cast; linarith
          | some y =>
              have hm_le := step_missedAt_add_le hu0 hu1 hadj hgap_step hmK hxm htail hK
              refine ⟨g, K, x_g, y, Np + 1, Nn, by omega, Nat.lt_succ_self K, hGg, hnoGt', hxg, hK,
                fun _ h1 h2 => by omega, by omega, by rw [hB1]; omega, ?_⟩
              rw [Finset.sum_range_succ, hB1, hE1, hsub_eq]
              change S + (missedAt plays K : ℝ) ≤ _
              push_cast; linarith

/-- **Exact localized gap-only missed-sample bound (`localized_sum_missedAt_le`):**
eliminates the `(exp(2κ) - 1 + u) * K` term completely, charging only bad samples `B(K)` and
closed bad excursions `E(K)` scaled by the good-sample jump constant `C_good` (not `C_hard`),
with `2 * C_hard` as an `O(1)` boundary term independent of `K`. -/
theorem localized_sum_missedAt_le {plays : ℕ → Option ℝ} {Good : ℕ → Prop} [DecidablePred Good]
    {u A C_good C_hard : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hA1 : 1 ≤ A)
    (hCg : 0 ≤ C_good) (hCh : 0 ≤ C_hard)
    (hadj : ∀ k x y, plays k = some x → plays (k + 1) = some y → |y - x - 1| ≤ u)
    (hgap_step : ∀ j k x y, j + 1 < k → plays j = some x → plays k = some y → x + 1 ≤ y)
    (hgood_play : ∀ k, Good k → ∃ x, plays k = some x)
    (hjump_good : ∀ g k x_g x_k, g < k → Good g → Good k → plays g = some x_g →
      plays k = some x_k → x_k - x_g ≤ A * ((k : ℝ) - (g : ℝ)) + C_good)
    (hjump_all : ∀ j k x_j x_k, j ≤ k → plays j = some x_j → plays k = some x_k →
      x_k - x_j ≤ A * ((k : ℝ) - (j : ℝ)) + C_hard)
    (K : ℕ) :
    let B := ((Finset.range K).filter fun k => ¬ Good k).card
    let E := ((Finset.range K).filter fun k => Good k ∧ 0 < k ∧ ¬ Good (k - 1)).card
    (∑ k ∈ Finset.range K, (missedAt plays k : ℝ))
      ≤ (2 + 2 * (A - 1 + u)) * (B : ℝ) + C_good * (E : ℝ) + 2 * C_hard := by
  intro B E
  have hα0 : 0 ≤ A - 1 + u := by linarith
  have hE0 : 0 ≤ C_good * (E : ℝ) := mul_nonneg hCg (Nat.cast_nonneg _)
  rcases localized_missedAt_pot hu0 hu1 hA1 hCg hCh hadj hgap_step hgood_play hjump_good hjump_all
      K with ⟨_, hBK, hC1⟩ | ⟨g, kₘ, x_g, xₘ, Np, Nn, hgm, hmK, _, _, hxg, hxm, _, hcnt, hleB,
        hpot⟩
  · dsimp only [B]
    rw [hBK]
    rcases hC1 with ⟨_, hSK⟩ | ⟨k₁, kₘ, x₁, xₘ, Np, Nn, h1m, hmK, hx1, hxm, _, hcnt, hpot⟩
    · rw [hSK]; have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _; nlinarith
    · have hjmp := hjump_all k₁ kₘ x₁ xₘ h1m hx1 hxm
      have hkm : (kₘ : ℝ) - (k₁ : ℝ) ≤ (K : ℝ) := by
        have h1 : (kₘ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hmK.le
        have h2 : (0 : ℝ) ≤ (k₁ : ℝ) := Nat.cast_nonneg _
        linarith
      have hcntR : (Np : ℝ) + (Nn : ℝ) + 1 = (K : ℝ) := by exact_mod_cast hcnt
      have hNn_le : (Nn : ℝ) ≤ (K : ℝ) := by
        have : (0 : ℝ) ≤ (Np : ℝ) := Nat.cast_nonneg _; linarith
      have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
      nlinarith
  · set t := K - 1 - g
    have hBsplit : ((B - t : ℕ) : ℝ) + (t : ℝ) = (B : ℝ) := by
      have h1 : (B - t) + t = B := Nat.sub_add_cancel hleB
      have h2 : (((B - t) + t : ℕ) : ℝ) = (B : ℝ) := by exact_mod_cast h1
      push_cast at h2; linarith
    have hjmp := hjump_all g kₘ x_g xₘ hgm hxg hxm
    have hkm_le : (kₘ : ℝ) - (g : ℝ) ≤ (t : ℝ) := by
      have h1 : kₘ ≤ t + g := by omega
      have h2 : (kₘ : ℝ) ≤ ((t + g : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2; linarith
    have hcntR : (Np : ℝ) + (Nn : ℝ) = (t : ℝ) := by exact_mod_cast hcnt
    have hNn0 : (0 : ℝ) ≤ (Nn : ℝ) := Nat.cast_nonneg _
    have hNp0 : (0 : ℝ) ≤ (Np : ℝ) := Nat.cast_nonneg _
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
    change (∑ k ∈ Finset.range K, (missedAt plays k : ℝ)) ≤ _
    nlinarith

/-- On any continuous step `k` where both `Good k` and `Good (k + 1)` hold, `discontinuityAt = 0`.
-/
theorem discontinuityAt_eq_zero_of_good {plays : ℕ → Option ℝ} {Good : ℕ → Prop} {u : ℝ}
    (hu1 : u < 1)
    (hadj : ∀ k x y, plays k = some x → plays (k + 1) = some y → |y - x - 1| ≤ u)
    (hgood_play : ∀ k, Good k → ∃ x, plays k = some x)
    {k : ℕ} (hk : Good k) (hk1 : Good (k + 1)) :
    discontinuityAt plays k = 0 := by
  obtain ⟨x, hx⟩ := hgood_play k hk
  obtain ⟨y, hy⟩ := hgood_play (k + 1) hk1
  have hstep := abs_le.mp (hadj k x y hx hy)
  have hcont : PlaysContinuously plays k := ⟨x, y, hx, hy, by linarith, by linarith⟩
  unfold discontinuityAt; simp [hcont]

/-- Localized discontinuity sum bound: at most `B(K) + E(K) + 1` discontinuities in `[0, K)`. -/
theorem localized_sum_discontinuityAt_le {plays : ℕ → Option ℝ} {Good : ℕ → Prop}
    [DecidablePred Good] {u : ℝ} (hu1 : u < 1)
    (hadj : ∀ k x y, plays k = some x → plays (k + 1) = some y → |y - x - 1| ≤ u)
    (hgood_play : ∀ k, Good k → ∃ x, plays k = some x) (K : ℕ) :
    let B := ((Finset.range K).filter fun k => ¬ Good k).card
    let E := ((Finset.range K).filter fun k => Good k ∧ 0 < k ∧ ¬ Good (k - 1)).card
    (∑ k ∈ Finset.range K, discontinuityAt plays k) ≤ B + E + 1 := by
  intro B E
  have hle_ind : ∀ k ∈ Finset.range K, discontinuityAt plays k
      ≤ (if ¬ Good k then 1 else 0) + (if Good k ∧ ¬ Good (k + 1) then 1 else 0) := fun k _ => by
    by_cases hk : Good k
    · by_cases hk1 : Good (k + 1)
      · rw [discontinuityAt_eq_zero_of_good hu1 hadj hgood_play hk hk1]; simp
      · simp only [hk, not_true_eq_false, ↓reduceIte, hk1, not_false_eq_true, and_self, zero_add]
        unfold discontinuityAt; split_ifs <;> omega
    · simp only [hk, not_false_eq_true, ↓reduceIte, false_and, add_zero]
      unfold discontinuityAt; split_ifs <;> omega
  have hsum_split : (∑ k ∈ Finset.range K, discontinuityAt plays k)
      ≤ B + ((Finset.range K).filter fun k => Good k ∧ ¬ Good (k + 1)).card := by
    calc (∑ k ∈ Finset.range K, discontinuityAt plays k)
        ≤ ∑ k ∈ Finset.range K, ((if ¬ Good k then 1 else 0)
            + (if Good k ∧ ¬ Good (k + 1) then 1 else 0)) := Finset.sum_le_sum hle_ind
      _ = B + ((Finset.range K).filter fun k => Good k ∧ ¬ Good (k + 1)).card := by
          rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]; simp [B]
  -- Every `Good k ∧ ¬ Good (k + 1)` starts a bad excursion; at most `E + 1` can occur in `[0, K)`!
  -- Wait: even simpler! Every `k` with `Good k ∧ ¬ Good (k + 1)` has `k + 1` in `¬ Good`:
  -- if `k + 1 < K` then `k + 1 ∈ B`, else `k = K - 1` (at most 1)!
  -- Even better: `S_drop := {k < K | Good k ∧ ¬ Good (k + 1)}` has `S_drop.card ≤ E + 1`!
  have hdrop_le : ∀ n : ℕ,
      ((Finset.range n).filter fun k => Good k ∧ ¬ Good (k + 1)).card
        ≤ ((Finset.range n).filter fun k => Good k ∧ 0 < k ∧ ¬ Good (k - 1)).card + 1 := by
    intro n
    cases n with
    | zero => simp
    | succ m =>
        let g : ℕ → ℤ := fun k => if Good k then 1 else 0
        have htele : ∑ k ∈ Finset.range m, (g k - g (k + 1)) = g 0 - g m := by
          have h := Finset.sum_range_sub g m
          have hneg : ∑ k ∈ Finset.range m, (g k - g (k + 1))
              = -(∑ k ∈ Finset.range m, (g (k + 1) - g k)) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
          linarith
        have hterm : ∀ k ∈ Finset.range m,
            g k - g (k + 1) = (if Good k ∧ ¬ Good (k + 1) then (1 : ℤ) else 0)
              - (if ¬ Good k ∧ Good (k + 1) then (1 : ℤ) else 0) := fun k _ => by
          dsimp only [g]; by_cases h1 : Good k <;> by_cases h2 : Good (k + 1) <;> simp [h1, h2]
        have hsum_eq : (((Finset.range m).filter fun k => Good k ∧ ¬ Good (k + 1)).card : ℤ)
            - (((Finset.range m).filter fun k => ¬ Good k ∧ Good (k + 1)).card : ℤ)
            = g 0 - g m := by
          rw [← htele, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
            Finset.sum_boole, Finset.sum_boole]
        have hE_eq : ((Finset.range m).filter fun k => ¬ Good k ∧ Good (k + 1)).card
            = ((Finset.range (m + 1)).filter fun k => Good k ∧ 0 < k ∧ ¬ Good (k - 1)).card := by
          refine Finset.card_bij (fun k _ => k + 1) (fun k hk => ?_) (fun _ _ _ _ h => by omega)
            (fun j hj => ?_)
          · simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
            exact ⟨by omega, hk.2.2, by omega, by simpa using hk.2.1⟩
          · simp only [Finset.mem_filter, Finset.mem_range] at hj
            exact ⟨j - 1, (by
              simp only [Finset.mem_filter, Finset.mem_range]
              exact ⟨by omega, hj.2.2.2, by rw [Nat.sub_add_cancel hj.2.2.1]; exact hj.2.1⟩),
              by omega⟩
        have hD_succ : ((Finset.range (m + 1)).filter fun k => Good k ∧ ¬ Good (k + 1)).card
            = ((Finset.range m).filter fun k => Good k ∧ ¬ Good (k + 1)).card
              + if Good m ∧ ¬ Good (m + 1) then 1 else 0 := by
          by_cases h : Good m ∧ ¬ Good (m + 1) <;>
            simp [Finset.range_add_one, Finset.filter_insert, h]
        have h_int : (((Finset.range (m + 1)).filter fun k => Good k ∧ ¬ Good (k + 1)).card : ℤ)
            ≤ (((Finset.range (m + 1)).filter
                fun k => Good k ∧ 0 < k ∧ ¬ Good (k - 1)).card : ℤ) + 1 := by
          rw [hD_succ, ← hE_eq]
          dsimp only [g] at hsum_eq
          by_cases h0 : Good 0 <;> by_cases hm : Good m <;> by_cases hm1 : Good (m + 1) <;>
            simp only [h0, hm, hm1, not_true_eq_false, not_false_eq_true, and_true, and_false,
              ↓reduceIte, Nat.cast_add, Nat.cast_one, Nat.cast_zero] at hsum_eq ⊢ <;> omega
        exact_mod_cast h_int
  exact hsum_split.trans (by have := hdrop_le K; omega)

/-- **Closed-form jump-size bound on `UnifiedWorld`:** for any played samples `j ≤ k` with
`plays j = some x_j` and `plays k = some x_k`, `x_k - x_j` is bounded by
`exp(2κ) * (k - j) + dep.rate * exp κ * (lag(j) + s₀)`! -/
theorem unifiedWorld_played_pos_sub_le [DecidableEq H] (dep : Deployment H R) (p : UnifiedSpace H R)
    (r : Fin R) {j k : ℕ} (hjk : j ≤ k) {x_j x_k L_j : ℝ}
    (hxj_nn : 0 ≤ x_j) (hLj_nn : -(Real.exp maxClockLogRate / dep.rate) ≤ L_j)
    (hlag_j : ((unifiedWorld dep p).speaker r).out j - (unifiedWorld dep p).captured x_j ≤ L_j)
    (hlag_k : -(Real.exp maxClockLogRate / dep.rate)
      ≤ ((unifiedWorld dep p).speaker r).out k - (unifiedWorld dep p).captured x_k) :
    x_k - x_j ≤ Real.exp (2 * maxClockLogRate) * ((k : ℝ) - (j : ℝ))
      + dep.rate * Real.exp maxClockLogRate * (L_j + Real.exp maxClockLogRate / dep.rate) := by
  set w := unifiedWorld dep p
  have hrate := dep.rate_pos
  have hek := Real.exp_pos maxClockLogRate
  rcases le_total x_k x_j with hle | hle
  · have h1 : 0 ≤ Real.exp (2 * maxClockLogRate) * ((k : ℝ) - (j : ℝ)) :=
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (by exact_mod_cast hjk))
    have hLnn : 0 ≤ L_j + Real.exp maxClockLogRate / dep.rate := by linarith
    have h2 : 0 ≤ dep.rate * Real.exp maxClockLogRate
        * (L_j + Real.exp maxClockLogRate / dep.rate) :=
      mul_nonneg (mul_nonneg hrate.le hek.le) hLnn
    linarith
  · have hcap_diff : Real.exp (-maxClockLogRate) * ((x_k - x_j) / dep.rate)
        ≤ w.captured x_k - w.captured x_j :=
      (unifiedWorld_captured_sub_bounds dep p hxj_nn hle).1
    have hout_diff : (w.speaker r).out k - (w.speaker r).out j
        ≤ Real.exp maxClockLogRate * (((k : ℝ) - (j : ℝ)) / dep.rate) :=
      (unifiedWorld_out_sub_bounds dep p r hjk).2
    have hcap_le : w.captured x_k - w.captured x_j
        ≤ ((w.speaker r).out k - (w.speaker r).out j)
          + (L_j + Real.exp maxClockLogRate / dep.rate) := by linarith
    have hcomb := hcap_diff.trans (hcap_le.trans (add_le_add hout_diff le_rfl))
    have hmul := mul_le_mul_of_nonneg_left hcomb (mul_pos hrate hek).le
    have hinv : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
      rw [← Real.exp_add]; simp
    have h2k : Real.exp maxClockLogRate * Real.exp maxClockLogRate
        = Real.exp (2 * maxClockLogRate) := by
      rw [← Real.exp_add]; ring_nf
    have hlhs : dep.rate * Real.exp maxClockLogRate
          * (Real.exp (-maxClockLogRate) * ((x_k - x_j) / dep.rate)) = x_k - x_j := by
      calc dep.rate * Real.exp maxClockLogRate
            * (Real.exp (-maxClockLogRate) * ((x_k - x_j) / dep.rate))
          = (Real.exp maxClockLogRate * Real.exp (-maxClockLogRate))
            * (dep.rate * ((x_k - x_j) / dep.rate)) := by ring
        _ = 1 * (x_k - x_j) := by rw [hinv, mul_div_cancel₀ _ hrate.ne']
        _ = x_k - x_j := one_mul _
    have hrhs : dep.rate * Real.exp maxClockLogRate
          * (Real.exp maxClockLogRate * (((k : ℝ) - (j : ℝ)) / dep.rate)
            + (L_j + Real.exp maxClockLogRate / dep.rate))
        = Real.exp (2 * maxClockLogRate) * ((k : ℝ) - (j : ℝ))
          + dep.rate * Real.exp maxClockLogRate * (L_j + Real.exp maxClockLogRate / dep.rate) := by
      calc dep.rate * Real.exp maxClockLogRate
            * (Real.exp maxClockLogRate * (((k : ℝ) - (j : ℝ)) / dep.rate)
              + (L_j + Real.exp maxClockLogRate / dep.rate))
          = (Real.exp maxClockLogRate * Real.exp maxClockLogRate)
              * (dep.rate * (((k : ℝ) - (j : ℝ)) / dep.rate))
            + dep.rate * Real.exp maxClockLogRate
              * (L_j + Real.exp maxClockLogRate / dep.rate) := by
              ring
        _ = Real.exp (2 * maxClockLogRate) * ((k : ℝ) - (j : ℝ))
            + dep.rate * Real.exp maxClockLogRate
              * (L_j + Real.exp maxClockLogRate / dep.rate) := by
              rw [h2k, mul_div_cancel₀ _ hrate.ne']
    linarith

end LocalizedMissedAndDisc

/-! ## Section 3: Sample-Lag-to-Frame-Latency Bridge -/

section FrameLatencyBridge

/-- **Sample-lag-to-frame-latency bridge (`unifiedWorld_latency_sub_sampleLag_le`):**
whenever speaker `r` plays frame `n` with latency `l`, there exists a covering output sample `k`
with `plays r k = some x` (`0 ≤ x`, `x ≤ n < x + 2`) such that
`|l - ((w.speaker r).out k - w.captured x)| ≤ 3 * Real.exp maxClockLogRate / dep.rate`. -/
theorem unifiedWorld_latency_sub_sampleLag_le [DecidableEq H] (dep : Deployment H R)
    (p : UnifiedSpace H R)
    {plays : Fin R → ℕ → Option ℝ} (hcausal : ∀ r k x, plays r k = some x → 0 ≤ x)
    (r : Fin R) (n : ℕ) {l : ℝ} (hl : (unifiedWorld dep p).latency plays r n = some l) :
    ∃ k x, Covers (plays r) k n ∧ plays r k = some x
      ∧ |l - (((unifiedWorld dep p).speaker r).out k - (unifiedWorld dep p).captured x)|
          ≤ 3 * Real.exp maxClockLogRate / dep.rate := by
  classical
  set w := unifiedWorld dep p
  unfold World.latency World.playTime Spec.playTime at hl
  rw [Option.map_eq_some_iff] at hl
  obtain ⟨t_p, htp, rfl⟩ := hl
  by_cases hex : ∃ k, Covers (plays r) k n
  · rw [dite_eq_left hex] at htp
    set k := Nat.find hex
    have hcov : Covers (plays r) k n := Nat.find_spec hex
    obtain ⟨x, y, hx, hy, hxy, hy2, hxn, hny⟩ := hcov
    change (match plays r k, plays r (k + 1) with
      | some x, some y => some ((w.speaker r).out k +
          ((n : ℝ) - x) / (y - x) * ((w.speaker r).out (k + 1) - (w.speaker r).out k))
      | _, _ => none) = some t_p at htp
    rw [hx, hy] at htp; simp only [Option.some.injEq] at htp
    have hx0 : 0 ≤ x := hcausal r k x hx
    have hfrac_lo : 0 ≤ ((n : ℝ) - x) / (y - x) := div_nonneg (by linarith) (by linarith)
    have hfrac_hi : ((n : ℝ) - x) / (y - x) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hout_sub := unifiedWorld_out_sub_bounds dep p r (Nat.le_succ k)
    have hout_nn : 0 ≤ (w.speaker r).out (k + 1) - (w.speaker r).out k :=
      sub_nonneg.mpr ((w.speaker r).out_strictMono (Nat.lt_succ_self k)).le
    have hout_hi : (w.speaker r).out (k + 1) - (w.speaker r).out k
        ≤ Real.exp maxClockLogRate / dep.rate := by
      have h1 := hout_sub.2
      change (w.speaker r).out (k + 1) - (w.speaker r).out k
        ≤ Real.exp maxClockLogRate * ((((k + 1 : ℕ) : ℝ) - (k : ℝ)) / dep.rate) at h1
      rw [show (((k + 1 : ℕ) : ℝ) - (k : ℝ)) / dep.rate = 1 / dep.rate by push_cast; ring] at h1
      linarith [show Real.exp maxClockLogRate * (1 / dep.rate)
        = Real.exp maxClockLogRate / dep.rate by ring]
    have htp_diff_lo : 0 ≤ t_p - (w.speaker r).out k := by
      rw [← htp]; nlinarith
    have htp_diff_hi : t_p - (w.speaker r).out k ≤ Real.exp maxClockLogRate / dep.rate := by
      rw [← htp]; nlinarith
    have hcap_n : w.captured (n : ℝ) = w.source.capture n := by
      unfold World.captured; simp
    have hcap_lo : 0 ≤ w.source.capture n - w.captured x := by
      rw [← hcap_n]
      have h1 := (unifiedWorld_captured_sub_bounds dep p hx0 hxn).1
      have hnn : 0 ≤ Real.exp (-maxClockLogRate) * (((n : ℝ) - x) / dep.rate) :=
        mul_nonneg (Real.exp_pos _).le (div_nonneg (by linarith) dep.rate_pos.le)
      linarith
    have hcap_hi : w.source.capture n - w.captured x ≤ 2 * Real.exp maxClockLogRate / dep.rate := by
      rw [← hcap_n]
      have h1 := (unifiedWorld_captured_sub_bounds dep p hx0 hxn).2
      have h2 : (n : ℝ) - x ≤ 2 := by linarith
      have h3 : Real.exp maxClockLogRate * (((n : ℝ) - x) / dep.rate)
          ≤ Real.exp maxClockLogRate * (2 / dep.rate) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 dep.rate_pos.le)
          (Real.exp_pos _).le
      linarith [h1.trans h3, show Real.exp maxClockLogRate * (2 / dep.rate)
        = 2 * Real.exp maxClockLogRate / dep.rate by ring]
    have hs0 : 0 ≤ Real.exp maxClockLogRate / dep.rate :=
      div_nonneg (Real.exp_pos _).le dep.rate_pos.le
    have h2s : 2 * Real.exp maxClockLogRate / dep.rate
        = 2 * (Real.exp maxClockLogRate / dep.rate) := by ring
    have h3s : 3 * Real.exp maxClockLogRate / dep.rate
        = 3 * (Real.exp maxClockLogRate / dep.rate) := by ring
    refine ⟨k, x, ⟨x, y, hx, hy, hxy, hy2, hxn, hny⟩, hx, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith
  · rw [dite_eq_right hex] at htp; cases htp

/-- Pointwise `syncCost` bound when every pair of speakers playing frame `n` agrees within `ε_s`.
-/
theorem world_syncCost_le_of_pair_le (w : World H R) (plays : Fin R → ℕ → Option ℝ) (n : ℕ)
    {ε_s : ℝ}
    (hpair : ∀ r₁ r₂ l₁ l₂, w.latency plays r₁ n = some l₁ → w.latency plays r₂ n = some l₂ →
      |l₁ - l₂| ≤ ε_s) :
    w.syncCost plays n ≤ ENNReal.ofReal (((R - 1 : ℕ) : ℝ) / (2 * (R : ℝ)) * ε_s ^ 2) := by
  by_cases hR0 : R = 0
  · subst hR0; simp [World.syncCost]
  unfold World.syncCost
  have hpc : ∀ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2),
      w.pairCost plays p.1 p.2 n ≤ ENNReal.ofReal (ε_s ^ 2) := fun q _ => by
    unfold World.pairCost
    cases h1 : w.playTime plays q.1 n with
    | none => exact zero_le
    | some t₁ =>
        cases h2 : w.playTime plays q.2 n with
        | none => exact zero_le
        | some t₂ =>
            dsimp only
            have hl1 : w.latency plays q.1 n = some (t₁ - w.source.capture n) := by
              unfold World.latency; rw [h1]; rfl
            have hl2 : w.latency plays q.2 n = some (t₂ - w.source.capture n) := by
              unfold World.latency; rw [h2]; rfl
            have hdiff := hpair q.1 q.2 _ _ hl1 hl2
            rw [show (t₁ - w.source.capture n) - (t₂ - w.source.capture n) = t₁ - t₂ by ring]
              at hdiff
            exact ENNReal.ofReal_le_ofReal (by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2)
  have hcard : (Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2)).card
      = R * (R - 1) / 2 := by
    have hsym : 2 * (Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2)).card
        = R * (R - 1) := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2))
          (Finset.univ.filter (fun p : Fin R × Fin R => p.2 < p.1)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
      have hcard_sw : (Finset.univ.filter (fun p : Fin R × Fin R => p.2 < p.1)).card
          = (Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2)).card := by
        refine Finset.card_bij (fun p _ => Prod.swap p) (fun p hp => ?_)
          (fun _ _ _ _ h => Prod.swap_injective h) (fun q hq => ⟨Prod.swap q, ?_, by simp⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
      have hunion : (Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2))
            ∪ (Finset.univ.filter (fun p : Fin R × Fin R => p.2 < p.1))
          = Finset.univ.filter (fun p : Fin R × Fin R => p.1 ≠ p.2) := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.elim ne_of_lt ne_of_gt, ne_iff_lt_or_gt.mp⟩
      have hoff : (Finset.univ.filter (fun p : Fin R × Fin R => p.1 ≠ p.2)).card
          + (Finset.univ.filter (fun p : Fin R × Fin R => p.1 = p.2)).card = R * R := by
        have hdisj2 : Disjoint
            (Finset.univ.filter (fun p : Fin R × Fin R => p.1 ≠ p.2))
            (Finset.univ.filter (fun p : Fin R × Fin R => p.1 = p.2)) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
        have hu2 : (Finset.univ.filter (fun p : Fin R × Fin R => p.1 ≠ p.2))
              ∪ (Finset.univ.filter (fun p : Fin R × Fin R => p.1 = p.2))
            = (Finset.univ : Finset (Fin R × Fin R)) := by
          ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun _ => trivial, fun _ => ne_or_eq p.1 p.2⟩
        rw [← Finset.card_union_of_disjoint hdisj2, hu2]; simp
      have hdiag : (Finset.univ.filter (fun p : Fin R × Fin R => p.1 = p.2)).card = R := by
        refine (Finset.card_bij (fun (r : Fin R) _ => (r, r)) (fun _ _ => by simp)
          (fun _ _ _ _ h => (Prod.mk.inj h).1) (fun p hp => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp⟩)).symm.trans (by simp)
      have huc := Finset.card_union_of_disjoint hdisj
      rw [hunion, hcard_sw] at huc
      cases R with
      | zero => exact absurd rfl hR0
      | succ m =>
          have hmul_eq : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
          simp only [Nat.add_sub_cancel] at ⊢
          omega
    omega
  calc ((R : ℝ≥0∞) ^ 2)⁻¹ * ∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2),
          w.pairCost plays p.1 p.2 n
      ≤ ((R : ℝ≥0∞) ^ 2)⁻¹ * ∑ _p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2),
          ENNReal.ofReal (ε_s ^ 2) := mul_le_mul_right (Finset.sum_le_sum hpc) _
    _ = ((R : ℝ≥0∞) ^ 2)⁻¹ * ((((R * (R - 1) / 2 : ℕ) : ℝ≥0∞)) * ENNReal.ofReal (ε_s ^ 2)) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ = ENNReal.ofReal (((R - 1 : ℕ) : ℝ) / (2 * (R : ℝ)) * ε_s ^ 2) := by
        have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hR0)
        have hcast : ((R * (R - 1) / 2 : ℕ) : ℝ) = (R : ℝ) * ((R - 1 : ℕ) : ℝ) / 2 := by
          have hev : 2 ∣ R * (R - 1) := by
            rcases Nat.even_or_odd R with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · exact ⟨k * (k + k - 1), by ring⟩
            · refine ⟨(2 * k + 1) * k, ?_⟩
              rw [show 2 * k + 1 - 1 = 2 * k by omega]; ring
          have hmul : ((R * (R - 1) / 2 : ℕ) : ℝ) * 2 = (R : ℝ) * ((R - 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.div_mul_cancel hev
          linarith
        rw [← ENNReal.ofReal_natCast (R * (R - 1) / 2), hcast,
          ← ENNReal.ofReal_mul (by positivity),
          show ((R : ℝ≥0∞) ^ 2)⁻¹ = ENNReal.ofReal (((R : ℝ) ^ 2)⁻¹) by
            rw [← ENNReal.ofReal_natCast R, ← ENNReal.ofReal_pow hRpos.le,
              ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hRpos)],
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp [hRpos.ne']

/-- Pointwise `latencyCost` bound when every speaker playing frame `n` has latency `≤ L_g`. -/
theorem world_latencyCost_le_of_le (w : World H R) (plays : Fin R → ℕ → Option ℝ) (n : ℕ)
    {L_g : ℝ} (hl : ∀ r l, w.latency plays r n = some l → l ≤ L_g) :
    w.latencyCost plays n ≤ ENNReal.ofReal L_g := by
  by_cases hR0 : R = 0
  · subst hR0; simp [World.latencyCost]
  have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR0
  unfold World.latencyCost
  calc (R : ℝ≥0∞)⁻¹ * ∑ r, w.latencyAt plays r n
      ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, ENNReal.ofReal L_g := by
        refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
        unfold World.latencyAt; cases h : w.latency plays r n with
        | none => exact zero_le
        | some l => exact ENNReal.ofReal_le_ofReal (hl r l h)
    _ = ENNReal.ofReal L_g := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, ENNReal.inv_mul_cancel hRne (ENNReal.natCast_ne_top R), one_mul]

/-- Pointwise `trackingCost` bound when every speaker playing frame `n` tracks `w.target n`
within `ε_t`. -/
theorem world_trackingCost_le_of_le (w : World H R) (plays : Fin R → ℕ → Option ℝ) (n : ℕ)
    {ε_t : ℝ} (ht : ∀ r l, w.latency plays r n = some l → |l - w.target n| ≤ ε_t) :
    w.trackingCost plays n ≤ ENNReal.ofReal (ε_t ^ 2) := by
  by_cases hR0 : R = 0
  · subst hR0; simp [World.trackingCost]
  have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR0
  unfold World.trackingCost
  calc (R : ℝ≥0∞)⁻¹ * ∑ r, w.trackingAt plays r n
      ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, ENNReal.ofReal (ε_t ^ 2) := by
        refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
        unfold World.trackingAt; cases h : w.latency plays r n with
        | none => exact zero_le
        | some l =>
            exact ENNReal.ofReal_le_ofReal (by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ht r l h) 2)
    _ = ENNReal.ofReal (ε_t ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, ENNReal.inv_mul_cancel hRne (ENNReal.natCast_ne_top R), one_mul]

end FrameLatencyBridge

/-! ## Section 4: Master Estimation-Driven Tail-Split Long-Run Cost Bounds -/

section TailSplitLongRun

variable [DecidableEq H]

private theorem longRun_const_zero_ts (C : ℝ≥0∞) (hC : C ≠ ⊤) :
    longRun (fun _ => C) = 0 :=
  le_antisymm (longRun_le_of_nat_bound (fun _ _ _ => le_rfl) (C := C) hC fun _ => by simp) zero_le

private theorem longRun_linear_le_ts (B C : ℝ≥0∞) (hC : C ≠ ⊤) :
    longRun (fun T => B * ENNReal.ofReal T + C) ≤ B := by
  calc longRun (fun T => B * ENNReal.ofReal T + C)
      ≤ longRun (fun T => B * ENNReal.ofReal T) + longRun (fun _ => C) := longRun_add_le _ _
    _ = longRun (fun T => B * ENNReal.ofReal T) := by rw [longRun_const_zero_ts C hC, add_zero]
    _ ≤ B := by
        unfold longRun
        refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
        have hTpos : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.mpr hT).ne'
        rw [mul_div_assoc, ENNReal.div_self hTpos ENNReal.ofReal_ne_top, mul_one]

private theorem unifiedWorld_out_tendsto_atTop_ts (dep : Deployment H R) (p : UnifiedSpace H R)
    (r : Fin R) : Tendsto ((unifiedWorld dep p).speaker r).out atTop atTop := by
  set c := Real.exp (-maxClockLogRate) / dep.rate
  have hc : 0 < c := div_pos (Real.exp_pos _) dep.rate_pos
  have hlin : Tendsto (fun k : ℕ => c * (k : ℝ) + ((unifiedWorld dep p).speaker r).out 0)
      atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono (fun k : ℕ => ?_) hlin
  have h := (unifiedWorld_out_sub_bounds dep p r (Nat.zero_le k)).1
  simp only [Nat.cast_zero, sub_zero] at h
  have hrw : Real.exp (-maxClockLogRate) * ((k : ℝ) / dep.rate) = c * (k : ℝ) := by
    dsimp only [c]; ring
  linarith

private theorem accruedFrames_ones_le_ts (dep : Deployment H R) (p : UnifiedSpace H R)
    {T : Time} (hT : 0 ≤ T) :
    (unifiedWorld dep p).accruedFrames (fun _ => (1 : ℝ≥0∞)) T
      ≤ ENNReal.ofReal T + ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate) := by
  set w := unifiedWorld dep p
  have hcap0 : w.source.capture 0 = 0 := unifiedWorld_capture_zero dep p
  have hstep_le : ∀ n, w.source.capture (n + 1) - w.source.capture n
      ≤ Real.exp maxClockLogRate / dep.rate := fun n => by
    have h := (unifiedWorld_capture_sub_bounds dep p (Nat.le_succ n)).2
    have h1 : (((n + 1 : ℕ) : ℝ) - (n : ℝ)) / dep.rate = 1 / dep.rate := by push_cast; ring
    change w.source.capture (n + 1) - w.source.capture n ≤ _ at h
    rw [h1] at h; linarith [show Real.exp maxClockLogRate * (1 / dep.rate)
      = Real.exp maxClockLogRate / dep.rate by ring]
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N,
      (if w.source.capture n < T then
          (1 : ℝ≥0∞) * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
        else 0)
      ≤ ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate) := fun N => by
    have hstep_nn : ∀ n, 0 ≤ w.source.capture (n + 1) - w.source.capture n := fun n =>
      sub_nonneg.mpr (w.source.capture_strictMono (Nat.lt_succ_self n)).le
    by_cases hex : ∃ n < N, w.source.capture n < T
    · set K := Nat.findGreatest (fun n => w.source.capture n < T) (N - 1) + 1
      have hKN : K ≤ N := by
        obtain ⟨n0, hn0, _⟩ := hex
        have := Nat.findGreatest_le (P := fun n => w.source.capture n < T) (N - 1); omega
      have hK_lt : w.source.capture (K - 1) < T := by
        obtain ⟨n0, hn0, hlt⟩ := hex
        simpa [K] using Nat.findGreatest_spec (P := fun n => w.source.capture n < T)
          (n := N - 1) (m := n0) (by omega) hlt
      have hge_not : ∀ n < N, K ≤ n → ¬ (w.source.capture n < T) := fun n hn hKn =>
        Nat.findGreatest_is_greatest (P := fun n => w.source.capture n < T) (n := N - 1)
          (by omega) (by omega)
      have hsum_le : ∑ n ∈ Finset.range N,
            (if w.source.capture n < T then
                (1 : ℝ≥0∞) * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
              else 0)
          ≤ ∑ n ∈ Finset.range K,
              ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) := by
        calc _ ≤ ∑ n ∈ Finset.range N,
                if n < K then ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
                else 0 := Finset.sum_le_sum fun n hn => by
              by_cases hlt : n < K
              · rw [ite_eq_left hlt]; split_ifs <;> simp
              · rw [ite_eq_right hlt, ite_eq_right (hge_not n (Finset.mem_range.mp hn) (by omega))]
          _ = ∑ n ∈ Finset.range K,
                ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) := by
              rw [← Finset.sum_filter]
              congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_range]; omega
      have htele : ∑ n ∈ Finset.range K,
            ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
          = ENNReal.ofReal (w.source.capture K) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => hstep_nn n,
          Finset.sum_range_sub (fun n => w.source.capture n) K, hcap0, sub_zero]
      refine hsum_le.trans (htele ▸ ENNReal.ofReal_le_ofReal ?_)
      have hKm1 : K - 1 + 1 = K := by dsimp only [K]; omega
      have hs := hstep_le (K - 1); rw [hKm1] at hs; linarith
    · have h0 : ∀ n ∈ Finset.range N,
          (if w.source.capture n < T then
            (1 : ℝ≥0∞) * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
          else 0) = 0 := fun n hn =>
        ite_eq_right fun hlt => hex ⟨n, Finset.mem_range.mp hn, hlt⟩
      rw [Finset.sum_eq_zero h0]; exact zero_le
  unfold World.accruedFrames
  rw [ENNReal.tsum_eq_iSup_nat]
  exact (iSup_le hpart).trans_eq
    (ENNReal.ofReal_add hT (div_nonneg (Real.exp_pos _).le dep.rate_pos.le))

/-- Pointwise measurable frame-cost tail-split bound (`accruedFrames_tailSplit_pt_le`). -/
theorem accruedFrames_tailSplit_pt_le (dep : Deployment H R)
    (F : UnifiedSpace H R → ℕ → ℝ≥0∞) (GoodF : UnifiedSpace H R → ℕ → Prop)
    [∀ p, DecidablePred (GoodF p)]
    (T_extra : UnifiedSpace H R → ℕ → ℝ≥0∞)
    {ε_good F_hard : ℝ} (hFh : 0 ≤ F_hard)
    (hgood : ∀ p n, GoodF p n → F p n ≤ ENNReal.ofReal ε_good)
    (hbad : ∀ p n, ¬ GoodF p n → F p n ≤ ENNReal.ofReal F_hard + T_extra p n)
    (p : UnifiedSpace H R) {T : Time} (hT : 0 ≤ T) :
    let s₀ := Real.exp maxClockLogRate / dep.rate
    (unifiedWorld dep p).accruedFrames (F p) T
      ≤ ENNReal.ofReal ε_good * (ENNReal.ofReal T + ENNReal.ofReal s₀)
        + ENNReal.ofReal (F_hard * s₀)
            * (∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T ∧ ¬ GoodF p n
                then (1 : ℝ≥0∞) else 0)
        + (unifiedWorld dep p).accruedFrames (T_extra p) T := by
  intro s₀
  set w := unifiedWorld dep p
  have hdt_le : ∀ n, ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
      ≤ ENNReal.ofReal s₀ := fun n => ENNReal.ofReal_le_ofReal (by
    have h := (unifiedWorld_capture_sub_bounds dep p (Nat.le_succ n)).2
    have h1 : (((n + 1 : ℕ) : ℝ) - (n : ℝ)) / dep.rate = 1 / dep.rate := by push_cast; ring
    change w.source.capture (n + 1) - w.source.capture n ≤ _ at h
    rw [h1] at h; dsimp only [s₀]
    linarith [show Real.exp maxClockLogRate * (1 / dep.rate)
      = Real.exp maxClockLogRate / dep.rate by ring])
  have hterm : ∀ n,
      (if w.source.capture n < T then
          F p n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
      ≤ ENNReal.ofReal ε_good * (if w.source.capture n < T then
          (1 : ℝ≥0∞) * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
        + ENNReal.ofReal (F_hard * s₀) * (if w.source.capture n < T ∧ ¬ GoodF p n
            then (1 : ℝ≥0∞) else 0)
        + (if w.source.capture n < T then
            T_extra p n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
          else 0) := fun n => by
    by_cases hlt : w.source.capture n < T
    · by_cases hg : GoodF p n
      · simp only [hlt, hg, not_true_eq_false, and_false, ↓reduceIte, mul_zero, one_mul, add_zero]
        exact (mul_le_mul_left (hgood p n hg) _).trans (le_add_right le_rfl)
      · simp only [hlt, hg, not_false_eq_true, and_self, ↓reduceIte, mul_one, one_mul]
        have h1 := mul_le_mul_left (hbad p n hg)
          (ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n))
        rw [add_mul] at h1
        have h2 : ENNReal.ofReal F_hard
              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
            ≤ ENNReal.ofReal (F_hard * s₀) := by
          rw [ENNReal.ofReal_mul hFh]; exact mul_le_mul_right (hdt_le n) _
        exact h1.trans (le_trans (add_le_add_left h2 _)
          (add_le_add_left (le_add_left le_rfl) _))
    · simp [hlt]
  calc w.accruedFrames (F p) T
      ≤ (∑' n, (ENNReal.ofReal ε_good * (if w.source.capture n < T then
            (1 : ℝ≥0∞) * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
          + ENNReal.ofReal (F_hard * s₀)
              * (if w.source.capture n < T ∧ ¬ GoodF p n then (1 : ℝ≥0∞) else 0)))
        + w.accruedFrames (T_extra p) T := by
          unfold World.accruedFrames; rw [← tsum_add]; exact tsum_le_tsum hterm
    _ = ENNReal.ofReal ε_good * w.accruedFrames (fun _ => 1) T
        + ENNReal.ofReal (F_hard * s₀)
            * (∑' n, if w.source.capture n < T ∧ ¬ GoodF p n then (1 : ℝ≥0∞) else 0)
        + w.accruedFrames (T_extra p) T := by
          unfold World.accruedFrames
          rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ _ := by gcongr; exact accruedFrames_ones_le_ts dep p hT

/-- **Master estimation-driven frame-cost tail-split bound (`accruedFrames_tailSplit_longRun_le`):**
polymorphic over ANY probability measure `μ` on `UnifiedSpace H R` (full prior or any positive-mass
slice!). Splits any frame cost `F` into good frames (`≤ ε_good`) and bad frames
(`≤ F_hard + T_extra`) with rate-cancelling tail `F_hard * (exp κ / dep.rate) * r_bad + E_extra`. -/
theorem accruedFrames_tailSplit_longRun_le (dep : Deployment H R)
    (μ : Measure (UnifiedSpace H R)) [IsProbabilityMeasure μ]
    (F : UnifiedSpace H R → ℕ → ℝ≥0∞) (GoodF : UnifiedSpace H R → ℕ → Prop)
    [∀ p, DecidablePred (GoodF p)]
    (T_extra : UnifiedSpace H R → ℕ → ℝ≥0∞)
    {ε_good F_hard r_bad : ℝ} (hFh : 0 ≤ F_hard)
    {E_extra : ℝ≥0∞}
    (hgood : ∀ p n, GoodF p n → F p n ≤ ENNReal.ofReal ε_good)
    (hbad : ∀ p n, ¬ GoodF p n → F p n ≤ ENNReal.ofReal F_hard + T_extra p n)
    (hm_bad : ∀ T : Time, Measurable fun p : UnifiedSpace H R =>
      ∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T ∧ ¬ GoodF p n then (1 : ℝ≥0∞) else 0)
    (hbad_rate : longRun (fun T => ∫⁻ p,
        ∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T ∧ ¬ GoodF p n then (1 : ℝ≥0∞) else 0
        ∂μ) ≤ ENNReal.ofReal r_bad)
    (hextra_rate : longRun (fun T => ∫⁻ p,
        (unifiedWorld dep p).accruedFrames (T_extra p) T ∂μ) ≤ E_extra) :
    longRun (fun T => ∫⁻ p, (unifiedWorld dep p).accruedFrames (F p) T ∂μ)
      ≤ ENNReal.ofReal ε_good
        + ENNReal.ofReal (F_hard * (Real.exp maxClockLogRate / dep.rate) * r_bad)
        + E_extra := by
  set s₀ := Real.exp maxClockLogRate / dep.rate
  have hs0 : 0 ≤ s₀ := div_nonneg (Real.exp_pos _).le dep.rate_pos.le
  have hint_le : ∀ T : Time, 0 ≤ T →
      ∫⁻ p, (unifiedWorld dep p).accruedFrames (F p) T ∂μ
        ≤ (ENNReal.ofReal ε_good * ENNReal.ofReal T + ENNReal.ofReal ε_good * ENNReal.ofReal s₀)
          + ENNReal.ofReal (F_hard * s₀) * ∫⁻ p, (∑' n, if (unifiedWorld dep p).source.capture n < T
              ∧ ¬ GoodF p n then (1 : ℝ≥0∞) else 0) ∂μ
          + ∫⁻ p, (unifiedWorld dep p).accruedFrames (T_extra p) T ∂μ := fun T hT => by
    have h1 := lintegral_mono (μ := μ) fun p =>
      accruedFrames_tailSplit_pt_le dep F GoodF T_extra hFh hgood hbad p hT
    have hm1 : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal ε_good * (ENNReal.ofReal T + ENNReal.ofReal s₀)
          + ENNReal.ofReal (F_hard * s₀)
              * (∑' n, if (unifiedWorld dep p).source.capture n < T ∧ ¬ GoodF p n
                  then (1 : ℝ≥0∞) else 0) :=
      measurable_const.add (measurable_const.mul (hm_bad T))
    refine h1.trans_eq ?_
    rw [lintegral_add_left hm1, lintegral_add_left measurable_const, lintegral_const, measure_univ,
      mul_one, lintegral_const_mul _ (hm_bad T), mul_add]
  have hlr_ev : longRun (fun T => ∫⁻ p, (unifiedWorld dep p).accruedFrames (F p) T ∂μ)
      ≤ longRun (fun T =>
          (ENNReal.ofReal ε_good * ENNReal.ofReal T + ENNReal.ofReal ε_good * ENNReal.ofReal s₀)
          + ENNReal.ofReal (F_hard * s₀) * ∫⁻ p, (∑' n, if (unifiedWorld dep p).source.capture n < T
              ∧ ¬ GoodF p n then (1 : ℝ≥0∞) else 0) ∂μ
          + ∫⁻ p, (unifiedWorld dep p).accruedFrames (T_extra p) T ∂μ) := by
    unfold longRun
    refine Filter.limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
    exact ENNReal.div_le_div_right (hint_le T hT) _
  have h1 := longRun_linear_le_ts (ENNReal.ofReal ε_good)
    (ENNReal.ofReal ε_good * ENNReal.ofReal s₀)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have h2 : longRun (fun T => ENNReal.ofReal (F_hard * s₀) * ∫⁻ p,
        (∑' n, if (unifiedWorld dep p).source.capture n < T ∧ ¬ GoodF p n
          then (1 : ℝ≥0∞) else 0) ∂μ)
      ≤ ENNReal.ofReal (F_hard * s₀ * r_bad) := by
    calc _ ≤ ENNReal.ofReal (F_hard * s₀) * longRun (fun T => ∫⁻ p,
              (∑' n, if (unifiedWorld dep p).source.capture n < T ∧ ¬ GoodF p n
                then (1 : ℝ≥0∞) else 0) ∂μ) :=
          longRun_const_mul_le ENNReal.ofReal_ne_top _
      _ ≤ ENNReal.ofReal (F_hard * s₀) * ENNReal.ofReal r_bad := mul_le_mul_right hbad_rate _
      _ = ENNReal.ofReal (F_hard * s₀ * r_bad) :=
          (ENNReal.ofReal_mul (mul_nonneg hFh hs0)).symm
  exact hlr_ev.trans ((longRun_add_le _ _).trans (add_le_add
    ((longRun_add_le _ _).trans (add_le_add h1 h2)) hextra_rate))

/-- Pointwise measurable localized gap-only missed-sample bound
(`unifiedSolution_localized_missed_pt_le`). -/
theorem unifiedSolution_localized_missed_pt_le (dep : Deployment H R)
    (hR : 0 < R) (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2)
    {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ)
    (Good : UnifiedSpace H R → Fin R → ℕ → Prop) [∀ p r, DecidablePred (Good p r)]
    {L_good : ℝ} (hLg : 0 ≤ L_good)
    (hgood_play : ∀ p r k, Good p r k →
      let w := unifiedWorld dep p
      let plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
      ∃ x, plays r k = some x ∧ (w.speaker r).out k - w.captured x ≤ L_good)
    (p : UnifiedSpace H R) (T : Time) :
    let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
    let s₀ := Real.exp maxClockLogRate / dep.rate
    let M_b := 2 + 2 * (Real.exp (2 * maxClockLogRate) - 1 + u)
    let C_good := dep.rate * Real.exp maxClockLogRate * (L_good + s₀)
    let C_hard := dep.rate * Real.exp maxClockLogRate
      * (unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow + s₀)
    (unifiedWorld dep p).accruedOutputs
        (fun r k => (missedAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
      ≤ ENNReal.ofReal M_b * (unifiedWorld dep p).accruedOutputs
          (fun r k => if ¬ Good p r k then (1 : ℝ≥0∞) else 0) T
        + ENNReal.ofReal C_good * (unifiedWorld dep p).accruedOutputs
          (fun r k => if Good p r k ∧ 0 < k ∧ ¬ Good p r (k - 1) then (1 : ℝ≥0∞) else 0) T
        + ENNReal.ofReal (2 * C_hard) := by
  intro σ s₀ M_b C_good C_hard
  set A := Real.exp (2 * maxClockLogRate)
  set L_hard := unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
  have hu1 : u < 1 := by linarith
  have hA1 : 1 ≤ A := Real.one_le_exp (by unfold maxClockLogRate; norm_num)
  have hs0 : 0 ≤ s₀ := div_nonneg (Real.exp_pos _).le dep.rate_pos.le
  have hLh : 0 ≤ L_hard := (unifiedHardLatencyCap_pos dep lookahead c u ha ermWindow).le
  have hCg : 0 ≤ C_good := mul_nonneg (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le) (by linarith)
  have hCh : 0 ≤ C_hard := mul_nonneg (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le) (by linarith)
  have hMb : 0 ≤ M_b := by dsimp only [M_b]; linarith
  set w := unifiedWorld dep p
  set plays := σ.plays w lookahead
  have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hr_le : ∀ r : Fin R,
      (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
      ≤ ENNReal.ofReal M_b
          * (∑' k, if (w.speaker r).out k < T then
              (if ¬ Good p r k then (1 : ℝ≥0∞) else 0) else 0)
        + ENNReal.ofReal C_good
          * (∑' k, if (w.speaker r).out k < T then
              (if Good p r k ∧ 0 < k ∧ ¬ Good p r (k - 1) then (1 : ℝ≥0∞) else 0) else 0)
        + ENNReal.ofReal (2 * C_hard) := fun r => by
    have hex_ge : ∃ K : ℕ, ∀ k ≥ K, ¬ ((w.speaker r).out k < T) := by
      obtain ⟨K, hK⟩ := (tendsto_atTop.mp (unifiedWorld_out_tendsto_atTop_ts dep p r)
        T).exists_forall_of_atTop
      exact ⟨K, fun k hk => not_lt.mpr (hK k hk)⟩
    classical
    let K := Nat.find hex_ge
    have hK_spec : ∀ k ≥ K, ¬ ((w.speaker r).out k < T) := Nat.find_spec hex_ge
    have hK_lt : ∀ k < K, (w.speaker r).out k < T := fun k hk => by
      by_contra hge
      have hmin : K ≤ k := Nat.find_min' hex_ge fun m hm =>
        not_lt.mpr ((not_lt.mp hge).trans ((w.speaker r).out_strictMono.monotone hm))
      omega
    have htsum_eq : ∀ f : ℕ → ℝ≥0∞,
        (∑' k, if (w.speaker r).out k < T then f k else 0) = ∑ k ∈ Finset.range K, f k :=
      fun f => by
        rw [tsum_eq_sum (s := Finset.range K) fun k hk =>
          ite_eq_right (hK_spec k (Nat.le_of_not_lt (Finset.mem_range.not.mp hk)))]
        exact Finset.sum_congr rfl fun k hk => ite_eq_left (hK_lt k (Finset.mem_range.mp hk))
    rw [htsum_eq, htsum_eq, htsum_eq]
    have hloc := localized_sum_missedAt_le (plays := plays r) (Good := Good p r)
      hu0 hu1 hA1 hCg hCh
      (fun k x y hx hy => unifiedSolution_adj_step dep lookahead c hu0 adaptTime ermWindow w
        lookahead r hx hy)
      (fun j k x y hlt hx hy => unifiedSolution_plays_gap_step dep lookahead c hu0 hu adaptTime
        ermWindow w lookahead r hlt hx hy)
      (fun k hk => let ⟨x, hx, _⟩ := hgood_play p r k hk; ⟨x, hx⟩)
      (fun g k xg xk hgk hGg _ hxg hxk => by
        obtain ⟨xg', hxg', hlag_g⟩ := hgood_play p r g hGg
        change plays r g = some xg' at hxg'
        rw [hxg] at hxg'; obtain rfl := Option.some.inj hxg'
        obtain ⟨_, hlag_k, _, _⟩ :=
          unifiedSolution_played_sample_lag_bounds dep lookahead c u ha ermWindow p r hxk
        exact unifiedWorld_played_pos_sub_le dep p r hgk.le
          (codedSolution_plays_nonneg _ _ _ r g hxg) (by linarith) hlag_g hlag_k)
      (fun j k xj xk hjk hxj hxk => by
        obtain ⟨hxj0, _, _, hlag_j⟩ :=
          unifiedSolution_played_sample_lag_bounds dep lookahead c u ha ermWindow p r hxj
        obtain ⟨_, hlag_k, _, _⟩ :=
          unifiedSolution_played_sample_lag_bounds dep lookahead c u ha ermWindow p r hxk
        exact unifiedWorld_played_pos_sub_le dep p r hjk hxj0 (by linarith) hlag_j hlag_k) K
    have hB_cast : (∑ k ∈ Finset.range K, if ¬ Good p r k then (1 : ℝ≥0∞) else 0)
        = ENNReal.ofReal (((Finset.range K).filter fun k => ¬ Good p r k).card : ℝ) := by
      rw [Finset.sum_boole, ENNReal.ofReal_natCast]
    have hE_cast : (∑ k ∈ Finset.range K,
          if Good p r k ∧ 0 < k ∧ ¬ Good p r (k - 1) then (1 : ℝ≥0∞) else 0)
        = ENNReal.ofReal (((Finset.range K).filter
            fun k => Good p r k ∧ 0 < k ∧ ¬ Good p r (k - 1)).card : ℝ) := by
      rw [Finset.sum_boole, ENNReal.ofReal_natCast]
    have hlhs_cast : (∑ k ∈ Finset.range K, (missedAt (plays r) k : ℝ≥0∞))
        = ENNReal.ofReal (∑ k ∈ Finset.range K, (missedAt (plays r) k : ℝ)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Nat.cast_nonneg _]
      exact Finset.sum_congr rfl fun _ _ => (ENNReal.ofReal_natCast _).symm
    rw [hlhs_cast, hB_cast, hE_cast, ← ENNReal.ofReal_mul hMb, ← ENNReal.ofReal_mul hCg,
      ← ENNReal.ofReal_add (mul_nonneg hMb (Nat.cast_nonneg _))
        (mul_nonneg hCg (Nat.cast_nonneg _)),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hMb (Nat.cast_nonneg _))
        (mul_nonneg hCg (Nat.cast_nonneg _))) (by linarith)]
    exact ENNReal.ofReal_le_ofReal hloc
  unfold World.accruedOutputs
  calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∑' k,
          (if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
      ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (ENNReal.ofReal M_b
            * (∑' k, if (w.speaker r).out k < T then
                (if ¬ Good p r k then (1 : ℝ≥0∞) else 0) else 0)
          + ENNReal.ofReal C_good
            * (∑' k, if (w.speaker r).out k < T then
                (if Good p r k ∧ 0 < k ∧ ¬ Good p r (k - 1) then (1 : ℝ≥0∞) else 0) else 0)
          + ENNReal.ofReal (2 * C_hard)) :=
            mul_le_mul_right (Finset.sum_le_sum fun r _ => hr_le r) _
    _ = ENNReal.ofReal M_b * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∑' k,
            if (w.speaker r).out k < T then (if ¬ Good p r k then (1 : ℝ≥0∞) else 0) else 0)
        + ENNReal.ofReal C_good * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∑' k,
            if (w.speaker r).out k < T then
              (if Good p r k ∧ 0 < k ∧ ¬ Good p r (k - 1) then (1 : ℝ≥0∞) else 0) else 0)
        + ENNReal.ofReal (2 * C_hard) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_add, mul_add, ← mul_assoc ((R : ℝ≥0∞)⁻¹), ← mul_assoc ((R : ℝ≥0∞)⁻¹),
          ← mul_assoc ((R : ℝ≥0∞)⁻¹), ENNReal.inv_mul_cancel hRne (ENNReal.natCast_ne_top R),
          one_mul, mul_comm ((R : ℝ≥0∞)⁻¹) (ENNReal.ofReal M_b),
          mul_comm ((R : ℝ≥0∞)⁻¹) (ENNReal.ofReal C_good), mul_assoc, mul_assoc]

/-- **Master localized gap-only missed-sample long-run bound
(`unifiedSolution_localized_missed_longRun_le`):** polymorphic over ANY probability measure `μ`
on `UnifiedSpace H R`, completely eliminating the `(exp(2κ) - 1 + u) * dep.rate` phantom term! -/
theorem unifiedSolution_localized_missed_longRun_le (dep : Deployment H R)
    (hR : 0 < R) (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2)
    {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ)
    (μ : Measure (UnifiedSpace H R)) [IsProbabilityMeasure μ]
    (Good : UnifiedSpace H R → Fin R → ℕ → Prop) [∀ p r, DecidablePred (Good p r)]
    {L_good β_rate γ_rate : ℝ} (hLg : 0 ≤ L_good) (hβ : 0 ≤ β_rate) (hγ : 0 ≤ γ_rate)
    (hgood_play : ∀ p r k, Good p r k →
      let w := unifiedWorld dep p
      let plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
      ∃ x, plays r k = some x ∧ (w.speaker r).out k - w.captured x ≤ L_good)
    (hm_B : ∀ T : Time, Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedOutputs (fun r k => if ¬ Good p r k then (1 : ℝ≥0∞) else 0) T)
    (hB_rate : longRun (fun T => ∫⁻ p, (unifiedWorld dep p).accruedOutputs
        (fun r k => if ¬ Good p r k then (1 : ℝ≥0∞) else 0) T ∂μ) ≤ ENNReal.ofReal β_rate)
    (hE_rate : longRun (fun T => ∫⁻ p, (unifiedWorld dep p).accruedOutputs
        (fun r k => if Good p r k ∧ 0 < k ∧ ¬ Good p r (k - 1) then (1 : ℝ≥0∞) else 0) T ∂μ)
        ≤ ENNReal.ofReal γ_rate) :
    let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
    longRun (fun T => ∫⁻ p, (unifiedWorld dep p).accruedOutputs
        (fun r k => (missedAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T ∂μ)
      ≤ ENNReal.ofReal ((2 + 2 * (Real.exp (2 * maxClockLogRate) - 1 + u)) * β_rate
          + dep.rate * Real.exp maxClockLogRate
              * (L_good + Real.exp maxClockLogRate / dep.rate) * γ_rate) := by
  intro σ
  set A := Real.exp (2 * maxClockLogRate)
  set s₀ := Real.exp maxClockLogRate / dep.rate
  set C_good := dep.rate * Real.exp maxClockLogRate * (L_good + s₀)
  set C_hard := dep.rate * Real.exp maxClockLogRate
    * (unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow + s₀)
  set M_b := 2 + 2 * (A - 1 + u)
  have hA1 : 1 ≤ A := Real.one_le_exp (by unfold maxClockLogRate; norm_num)
  have hs0 : 0 ≤ s₀ := div_nonneg (Real.exp_pos _).le dep.rate_pos.le
  have hCg : 0 ≤ C_good := mul_nonneg (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le) (by linarith)
  have hMb : 0 ≤ M_b := by dsimp only [M_b]; linarith
  have hint : ∀ T : Time, ∫⁻ p, (unifiedWorld dep p).accruedOutputs
        (fun r k => (missedAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T ∂μ
      ≤ ENNReal.ofReal M_b * ∫⁻ p, (unifiedWorld dep p).accruedOutputs
          (fun r k => if ¬ Good p r k then (1 : ℝ≥0∞) else 0) T ∂μ
        + ENNReal.ofReal C_good * ∫⁻ p, (unifiedWorld dep p).accruedOutputs
          (fun r k => if Good p r k ∧ 0 < k ∧ ¬ Good p r (k - 1) then (1 : ℝ≥0∞) else 0) T ∂μ
        + ENNReal.ofReal (2 * C_hard) := fun T => by
    refine (lintegral_mono (μ := μ) fun p =>
      unifiedSolution_localized_missed_pt_le dep hR lookahead c hu0 hu ha ermWindow Good hLg
        hgood_play p T).trans_eq ?_
    have hm_Mb : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal M_b * (unifiedWorld dep p).accruedOutputs
          (fun r k => if ¬ Good p r k then (1 : ℝ≥0∞) else 0) T :=
      measurable_const.mul (hm_B T)
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_add_left hm_Mb, lintegral_const_mul _ (hm_B T),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc longRun (fun T => ∫⁻ p, (unifiedWorld dep p).accruedOutputs
          (fun r k => (missedAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T ∂μ)
      ≤ longRun (fun T =>
          ENNReal.ofReal M_b * ∫⁻ p, (unifiedWorld dep p).accruedOutputs
            (fun r k => if ¬ Good p r k then (1 : ℝ≥0∞) else 0) T ∂μ
          + ENNReal.ofReal C_good * ∫⁻ p, (unifiedWorld dep p).accruedOutputs
            (fun r k => if Good p r k ∧ 0 < k ∧ ¬ Good p r (k - 1) then (1 : ℝ≥0∞) else 0) T ∂μ
          + ENNReal.ofReal (2 * C_hard)) :=
        Filter.limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right (hint T) _)
          (by isBoundedDefault) (by isBoundedDefault)
    _ ≤ ENNReal.ofReal M_b * ENNReal.ofReal β_rate
          + ENNReal.ofReal C_good * ENNReal.ofReal γ_rate + 0 := by
        refine (longRun_add_le _ _).trans (add_le_add ((longRun_add_le _ _).trans (add_le_add
          ((longRun_const_mul_le ENNReal.ofReal_ne_top _).trans (mul_le_mul_right hB_rate _))
          ((longRun_const_mul_le ENNReal.ofReal_ne_top _).trans (mul_le_mul_right hE_rate _))))
          (longRun_const_zero_ts _ ENNReal.ofReal_ne_top).le)
    _ = ENNReal.ofReal (M_b * β_rate + C_good * γ_rate) := by
        rw [add_zero, ← ENNReal.ofReal_mul hMb, ← ENNReal.ofReal_mul hCg,
          ← ENNReal.ofReal_add (mul_nonneg hMb hβ) (mul_nonneg hCg hγ)]

private theorem measurable_tsum_nat_ts {α : Type} [MeasurableSpace α]
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) :
    Measurable fun a => ∑' n, f n a := by
  have heq : (fun a => ∑' n, f n a) = fun a => ⨆ N : ℕ, ∑ n ∈ Finset.range N, f n a :=
    funext fun a => ENNReal.tsum_eq_iSup_nat
  rw [heq]
  exact Measurable.iSup fun N => Finset.measurable_sum (Finset.range N) fun n _ => hf n

/-- Automatic measurability of `accruedOutputs` for any measurable world-event predicate. -/
theorem measurable_accruedOutputs_indicator (dep : Deployment H R)
    (P : UnifiedSpace H R → Fin R → ℕ → Prop) [∀ p r, DecidablePred (P p r)]
    (hP : ∀ r k, MeasurableSet {p : UnifiedSpace H R | P p r k}) (T : Time) :
    Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedOutputs (fun r k => if P p r k then (1 : ℝ≥0∞) else 0) T := by
  unfold World.accruedOutputs
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
  refine measurable_tsum_nat_ts fun k => ?_
  refine Measurable.ite (measurableSet_lt ((unifiedWorld_measurableWorld dep).out r k)
    measurable_const) ?_ measurable_const
  exact Measurable.ite (hP r k) measurable_const measurable_const

/-- Automatic measurability of bad-frame counters for any measurable world-event predicate. -/
theorem measurable_badFrames_indicator (dep : Deployment H R)
    (P : UnifiedSpace H R → ℕ → Prop) [∀ p, DecidablePred (P p)]
    (hP : ∀ n, MeasurableSet {p : UnifiedSpace H R | P p n}) (T : Time) :
    Measurable fun p : UnifiedSpace H R =>
      ∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T ∧ P p n
        then (1 : ℝ≥0∞) else 0 := by
  refine measurable_tsum_nat_ts fun n => ?_
  have hs : MeasurableSet {p : UnifiedSpace H R |
      (unifiedWorld dep p).source.capture n < T ∧ P p n} :=
    (measurableSet_lt ((unifiedWorld_measurableWorld dep).capture n) measurable_const).inter (hP n)
  exact Measurable.ite hs measurable_const measurable_const

/-- Pointwise hard latency bounds for `unifiedSolution` on `UnifiedWorld` (combining sample lag
bounds with the frame-latency bridge). -/
theorem unifiedSolution_frame_latency_hard_bounds (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ)
    (p : UnifiedSpace H R) (r : Fin R) (n : ℕ) {l : ℝ}
    (hl : (unifiedWorld dep p).latency
      ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays (unifiedWorld dep p) lookahead)
      r n = some l) :
    -(4 * Real.exp maxClockLogRate / dep.rate) ≤ l
      ∧ l ≤ unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
            + 3 * Real.exp maxClockLogRate / dep.rate := by
  set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
  obtain ⟨k, x, _, hxk, hdiff⟩ := unifiedWorld_latency_sub_sampleLag_le dep p
    (fun r' k' x' hx' => codedSolution_plays_nonneg σ (unifiedWorld dep p) lookahead r' k' hx')
    r n hl
  obtain ⟨_, hlo, _, hhi⟩ :=
    unifiedSolution_played_sample_lag_bounds dep lookahead c u ha ermWindow p r hxk
  have hd := abs_le.mp hdiff
  have h1 : 3 * Real.exp maxClockLogRate / dep.rate + Real.exp maxClockLogRate / dep.rate
      = 4 * Real.exp maxClockLogRate / dep.rate := by ring
  exact ⟨by linarith, by linarith⟩

/-- Unconditional hard `syncCost` bound for `unifiedSolution` on `UnifiedWorld`. -/
theorem unifiedSolution_syncCost_hard_le (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ)
    (p : UnifiedSpace H R) (n : ℕ) :
    (unifiedWorld dep p).syncCost
      ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays (unifiedWorld dep p) lookahead)
      n
      ≤ ENNReal.ofReal (((R - 1 : ℕ) : ℝ) / (2 * (R : ℝ))
          * (unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
              + 7 * Real.exp maxClockLogRate / dep.rate) ^ 2) := by
  refine world_syncCost_le_of_pair_le _ _ n fun r₁ r₂ l₁ l₂ h1 h2 => ?_
  have hb1 := unifiedSolution_frame_latency_hard_bounds dep lookahead c u ha ermWindow p r₁ n h1
  have hb2 := unifiedSolution_frame_latency_hard_bounds dep lookahead c u ha ermWindow p r₂ n h2
  have h7 : 3 * Real.exp maxClockLogRate / dep.rate + 4 * Real.exp maxClockLogRate / dep.rate
      = 7 * Real.exp maxClockLogRate / dep.rate := by ring
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Unconditional hard `latencyCost` bound for `unifiedSolution` on `UnifiedWorld`. -/
theorem unifiedSolution_latencyCost_hard_le (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) {adaptTime : ℝ} (ha : 0 ≤ adaptTime) (ermWindow : ℕ)
    (p : UnifiedSpace H R) (n : ℕ) :
    (unifiedWorld dep p).latencyCost
      ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays (unifiedWorld dep p) lookahead)
      n
      ≤ ENNReal.ofReal (unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow
          + 3 * Real.exp maxClockLogRate / dep.rate) :=
  world_latencyCost_le_of_le _ _ n fun r _ hl =>
    (unifiedSolution_frame_latency_hard_bounds dep lookahead c u ha ermWindow p r n hl).2

/-- Pointwise measurable localized discontinuity bound for `unifiedSolution`. -/
theorem unifiedSolution_localized_disc_pt_le (dep : Deployment H R)
    (hR : 0 < R) (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (adaptTime : ℝ) (ermWindow : ℕ)
    (Good : UnifiedSpace H R → Fin R → ℕ → Prop) [∀ p r, DecidablePred (Good p r)]
    (hgood_play : ∀ p r k, Good p r k →
      ∃ x, (unifiedSolution dep lookahead c u adaptTime ermWindow).plays
        (unifiedWorld dep p) lookahead r k = some x)
    (p : UnifiedSpace H R) (T : Time) :
    let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
    (unifiedWorld dep p).accruedOutputs
        (fun r k => (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
      ≤ (unifiedWorld dep p).accruedOutputs
          (fun r k => if ¬ Good p r k then (1 : ℝ≥0∞) else 0) T
        + (unifiedWorld dep p).accruedOutputs
          (fun r k => if Good p r k ∧ 0 < k ∧ ¬ Good p r (k - 1) then (1 : ℝ≥0∞) else 0) T
        + 1 := by
  intro σ
  set w := unifiedWorld dep p
  set plays := σ.plays w lookahead
  have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hr_le : ∀ r : Fin R,
      (∑' k, if (w.speaker r).out k < T then (discontinuityAt (plays r) k : ℝ≥0∞) else 0)
      ≤ (∑' k, if (w.speaker r).out k < T then (if ¬ Good p r k then (1 : ℝ≥0∞) else 0) else 0)
        + (∑' k, if (w.speaker r).out k < T then
            (if Good p r k ∧ 0 < k ∧ ¬ Good p r (k - 1) then (1 : ℝ≥0∞) else 0) else 0)
        + 1 := fun r => by
    have hex_ge : ∃ K : ℕ, ∀ k ≥ K, ¬ ((w.speaker r).out k < T) := by
      obtain ⟨K, hK⟩ :=
        (tendsto_atTop.mp (unifiedWorld_out_tendsto_atTop_ts dep p r) T).exists_forall_of_atTop
      exact ⟨K, fun k hk => not_lt.mpr (hK k hk)⟩
    classical
    let K := Nat.find hex_ge
    have hK_spec : ∀ k ≥ K, ¬ ((w.speaker r).out k < T) := Nat.find_spec hex_ge
    have hK_lt : ∀ k < K, (w.speaker r).out k < T := fun k hk => by
      by_contra hge
      have hmin : K ≤ k := Nat.find_min' hex_ge fun m hm =>
        not_lt.mpr ((not_lt.mp hge).trans ((w.speaker r).out_strictMono.monotone hm))
      omega
    have htsum_eq : ∀ f : ℕ → ℝ≥0∞,
        (∑' k, if (w.speaker r).out k < T then f k else 0) = ∑ k ∈ Finset.range K, f k :=
      fun f => by
        rw [tsum_eq_sum (s := Finset.range K) fun k hk =>
          ite_eq_right (hK_spec k (Nat.le_of_not_lt (Finset.mem_range.not.mp hk)))]
        exact Finset.sum_congr rfl fun k hk => ite_eq_left (hK_lt k (Finset.mem_range.mp hk))
    rw [htsum_eq, htsum_eq, htsum_eq]
    have hloc := localized_sum_discontinuityAt_le (plays := plays r) (Good := Good p r) hu1
      (fun k x y hx hy => unifiedSolution_adj_step dep lookahead c hu0 adaptTime ermWindow w
        lookahead r hx hy)
      (fun k hk => hgood_play p r k hk) K
    have hlhs : (∑ k ∈ Finset.range K, (discontinuityAt (plays r) k : ℝ≥0∞))
        = ((∑ k ∈ Finset.range K, discontinuityAt (plays r) k : ℕ) : ℝ≥0∞) := by
      push_cast; rfl
    have hB : (∑ k ∈ Finset.range K, if ¬ Good p r k then (1 : ℝ≥0∞) else 0)
        = (((Finset.range K).filter fun k => ¬ Good p r k).card : ℝ≥0∞) := by
      rw [Finset.sum_boole]
    have hE : (∑ k ∈ Finset.range K,
          if Good p r k ∧ 0 < k ∧ ¬ Good p r (k - 1) then (1 : ℝ≥0∞) else 0)
        = (((Finset.range K).filter
            fun k => Good p r k ∧ 0 < k ∧ ¬ Good p r (k - 1)).card : ℝ≥0∞) := by
      rw [Finset.sum_boole]
    rw [hlhs, hB, hE]
    exact_mod_cast hloc
  unfold World.accruedOutputs
  calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∑' k,
          (if (w.speaker r).out k < T then (discontinuityAt (plays r) k : ℝ≥0∞) else 0)
      ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          ((∑' k, if (w.speaker r).out k < T then (if ¬ Good p r k then (1 : ℝ≥0∞) else 0) else 0)
          + (∑' k, if (w.speaker r).out k < T then
              (if Good p r k ∧ 0 < k ∧ ¬ Good p r (k - 1) then (1 : ℝ≥0∞) else 0) else 0)
          + 1) := mul_le_mul_right (Finset.sum_le_sum fun r _ => hr_le r) _
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, mul_add, mul_add,
          ENNReal.inv_mul_cancel hRne (ENNReal.natCast_ne_top R)]

/-- **Localized discontinuity long-run bound (`unifiedSolution_localized_disc_longRun_le`):**
polymorphic over ANY probability measure `μ` on `UnifiedSpace H R`. -/
theorem unifiedSolution_localized_disc_longRun_le (dep : Deployment H R)
    (hR : 0 < R) (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (adaptTime : ℝ) (ermWindow : ℕ)
    (μ : Measure (UnifiedSpace H R)) [IsProbabilityMeasure μ]
    (Good : UnifiedSpace H R → Fin R → ℕ → Prop) [∀ p r, DecidablePred (Good p r)]
    {β_rate γ_rate : ℝ} (hβ : 0 ≤ β_rate) (hγ : 0 ≤ γ_rate)
    (hgood_play : ∀ p r k, Good p r k →
      ∃ x, (unifiedSolution dep lookahead c u adaptTime ermWindow).plays
        (unifiedWorld dep p) lookahead r k = some x)
    (hm_B : ∀ T : Time, Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedOutputs (fun r k => if ¬ Good p r k then (1 : ℝ≥0∞) else 0) T)
    (hB_rate : longRun (fun T => ∫⁻ p, (unifiedWorld dep p).accruedOutputs
        (fun r k => if ¬ Good p r k then (1 : ℝ≥0∞) else 0) T ∂μ) ≤ ENNReal.ofReal β_rate)
    (hE_rate : longRun (fun T => ∫⁻ p, (unifiedWorld dep p).accruedOutputs
        (fun r k => if Good p r k ∧ 0 < k ∧ ¬ Good p r (k - 1) then (1 : ℝ≥0∞) else 0) T ∂μ)
        ≤ ENNReal.ofReal γ_rate) :
    let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
    longRun (fun T => ∫⁻ p, (unifiedWorld dep p).accruedOutputs
        (fun r k => (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T ∂μ)
      ≤ ENNReal.ofReal (β_rate + γ_rate) := by
  intro σ
  have hint : ∀ T : Time, ∫⁻ p, (unifiedWorld dep p).accruedOutputs
        (fun r k => (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T ∂μ
      ≤ ∫⁻ p, (unifiedWorld dep p).accruedOutputs
          (fun r k => if ¬ Good p r k then (1 : ℝ≥0∞) else 0) T ∂μ
        + ∫⁻ p, (unifiedWorld dep p).accruedOutputs
          (fun r k => if Good p r k ∧ 0 < k ∧ ¬ Good p r (k - 1) then (1 : ℝ≥0∞) else 0) T ∂μ
        + 1 := fun T => by
    refine (lintegral_mono (μ := μ) fun p =>
      unifiedSolution_localized_disc_pt_le dep hR lookahead c hu0 hu1 adaptTime ermWindow Good
        hgood_play p T).trans_eq ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, one_mul,
      lintegral_add_left (hm_B T)]
  calc _ ≤ longRun (fun T => ∫⁻ p, (unifiedWorld dep p).accruedOutputs
            (fun r k => if ¬ Good p r k then (1 : ℝ≥0∞) else 0) T ∂μ
          + ∫⁻ p, (unifiedWorld dep p).accruedOutputs
            (fun r k => if Good p r k ∧ 0 < k ∧ ¬ Good p r (k - 1) then (1 : ℝ≥0∞) else 0) T ∂μ
          + 1) := Filter.limsup_le_limsup
            (Eventually.of_forall fun T => ENNReal.div_le_div_right (hint T) _)
            (by isBoundedDefault) (by isBoundedDefault)
    _ ≤ ENNReal.ofReal β_rate + ENNReal.ofReal γ_rate + 0 :=
        (longRun_add_le _ _).trans (add_le_add ((longRun_add_le _ _).trans
          (add_le_add hB_rate hE_rate)) (longRun_const_zero_ts 1 ENNReal.one_ne_top).le)
    _ = ENNReal.ofReal (β_rate + γ_rate) := by rw [add_zero, ENNReal.ofReal_add hβ hγ]

omit [DecidableEq H] in
private theorem unifiedContPaceCap_nonneg (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {u : ℝ} (hu0 : 0 ≤ u) (adaptTime : ℝ) (ermWindow : ℕ) :
    0 ≤ unifiedContPaceCap dep lookahead c u adaptTime ermWindow := by
  dsimp only [unifiedContPaceCap]
  set up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
  have hg : 0 ≤ up.base.gain ∧ 0 ≤ up.base.gainE := by
    dsimp only [up, paramsOfDeployment, deriveUnifiedParams,
      UnifiedConfig.ofDeployment, deriveLqrGains]
    set tw := (c.sync : ℝ) + (c.tracking : ℝ)
    set a2 := if 0 < (c.roughness : ℝ) ∧ 0 < tw ∧ 0 < dep.rate
      then Real.sqrt (tw / (c.roughness : ℝ)) / (dep.rate * dep.rate)
      else if 0 < (c.roughness : ℝ) ∧ 0 < dep.rate
      then if 0 < (c.latency : ℝ)
        then min 1 ((c.latency : ℝ) / ((c.roughness : ℝ) * dep.rate * dep.rate))
        else 1 / (dep.rate * dep.rate)
      else 1
    have hrp : 0 < dep.rate := dep.rate_pos
    have hcr_nn : 0 ≤ (c.roughness : ℝ) := c.roughness.coe_nonneg
    have hcl_nn : 0 ≤ (c.latency : ℝ) := c.latency.coe_nonneg
    have ha2 : 0 ≤ a2 := by dsimp only [a2]; split_ifs <;> positivity
    set y0 := (a2 + Real.sqrt (a2 * a2 + 16)) / 2
    have hy0 : 0 ≤ y0 := by dsimp only [y0]; positivity
    have hs0 : Real.sqrt (a2 * y0) ≤ y0 := by
      have ha2_le_y0 : a2 ≤ y0 := by
        have : a2 ≤ Real.sqrt (a2 * a2 + 16) := by
          calc a2 = Real.sqrt (a2 ^ 2) := (Real.sqrt_sq ha2).symm
            _ ≤ Real.sqrt (a2 * a2 + 16) := Real.sqrt_le_sqrt (by nlinarith)
        dsimp only [y0]; linarith
      calc Real.sqrt (a2 * y0) ≤ Real.sqrt (y0 ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = y0 := Real.sqrt_sq hy0
    have hd0 : 0 ≤ (y0 - Real.sqrt (a2 * y0)) / 2 := by linarith
    exact ⟨mul_nonneg hd0 (Real.sqrt_nonneg _), mul_nonneg ha2 hd0⟩
  exact add_nonneg (mul_nonneg hg.2 (add_nonneg (add_nonneg dep.rate_pos.le zero_le_one)
    (mul_nonneg (Nat.cast_nonneg _) hu0))) (mul_nonneg hg.1 hu0)

omit [DecidableEq H] in
private theorem measurable_maxDevWanderLipSq (dep : Deployment H R) :
    Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)) := by
  unfold maxDevWanderLipSq devWanderLip hostWanderLip ownDevWanderLip
    PathSample.hostWanderAmp PathSample.hostWanderTime
    PathSample.devWanderAmp PathSample.devWanderTime PathSample.logNorm
  refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum Finset.univ fun r _ => ?_)
  have hmh : ∀ h : H, Measurable fun θ : HyperSpace H R =>
      ∑ k : Fin 2, 2 * Real.exp (Real.log (1 / 200000) + (2 / 5) * θ (.hostWanderAmpG h k))
        / Real.exp ((if k = 0 then Real.log 300 else Real.log 1200)
          + (2 / 5) * θ (.hostWanderTimeG h k)) := fun h =>
    Finset.measurable_sum Finset.univ fun k _ => by fun_prop
  have hmd : ∀ x : Option (Fin R), Measurable fun θ : HyperSpace H R =>
      ∑ k : Fin 2, 2 * Real.exp (Real.log (1 / 200000) + (2 / 5) * θ (.devWanderAmpG x k))
        / Real.exp ((if k = 0 then Real.log 300 else Real.log 1200)
          + (2 / 5) * θ (.devWanderTimeG x k)) := fun x =>
    Finset.measurable_sum Finset.univ fun k _ => by fun_prop
  exact (((hmh _).add (hmd _)).add ((hmh _).add (hmd _))).pow_const 2

/-- Tight roughness rate parameterized by a hyperparameter-measure wander bound `W_lip` and
localized bad-sample / excursion rates `β_rate`, `γ_rate`. -/
def unifiedSliceRoughRate (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (ermWindow : ℕ) (W_lip β_rate γ_rate : ℝ) : ℝ :=
  let cp := unifiedContPaceCap dep lookahead c u adaptTime ermWindow
  let rOut := dep.rate * Real.exp maxClockLogRate
  let c1 := 2 * dep.rate * Real.exp (5 * maxClockLogRate) * cp ^ 2
  let c2 := 200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate) / dep.rate
  (c1 + c2 * W_lip) * rOut + unifiedJumpRoughCap dep u * (β_rate + γ_rate)

/-- **Master 6-component estimation-driven tail-split `avgExpectedCost` bound
(`unifiedSolution_tailSplit_avgExpectedCost_le`):** polymorphic over ANY product probability
measure `μ = ν.prod dynMeasure` (including BOTH full prior `unifiedMeasure` and ANY positive-mass
slice `sliceMeasure E`) and ANY weight vector `c : Weights`. Uses ZERO measurability of `plays`:
all six objective terms are bounded pointwise by world-event-measurable envelopes before
integrating! -/
theorem unifiedSolution_tailSplit_avgExpectedCost_le [Fintype H]
    (dep : Deployment H R) (hR : 0 < R) (lookahead : ℕ+) (c : Weights)
    {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2)
    {adaptTime : ℝ} (hAT : 0 < adaptTime) (ermWindow : ℕ)
    (ν : Measure (HyperSpace H R)) [IsProbabilityMeasure ν]
    -- Wander Lipschitz moment on `ν`
    {W_lip : ℝ} (hW : 0 ≤ W_lip)
    (hW_int : ∫⁻ θ : HyperSpace H R,
        ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)) ∂ν ≤ ENNReal.ofReal W_lip)
    -- Output-sample good predicate (missed, discontinuities, roughness jumps)
    (GoodO : UnifiedSpace H R → Fin R → ℕ → Prop) [∀ p r, DecidablePred (GoodO p r)]
    {L_good β_rate γ_rate : ℝ} (hLg : 0 ≤ L_good) (hβ : 0 ≤ β_rate) (hγ : 0 ≤ γ_rate)
    (hgoodO_play : ∀ p r k, GoodO p r k →
      let w := unifiedWorld dep p
      let plays := (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead
      ∃ x, plays r k = some x ∧ (w.speaker r).out k - w.captured x ≤ L_good)
    (hm_BO : ∀ T : Time, Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedOutputs (fun r k => if ¬ GoodO p r k then (1 : ℝ≥0∞) else 0) T)
    (hm_EO : ∀ T : Time, Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedOutputs
        (fun r k => if GoodO p r k ∧ 0 < k ∧ ¬ GoodO p r (k - 1) then (1 : ℝ≥0∞) else 0) T)
    (hBO_rate : longRun (fun T => ∫⁻ p, (unifiedWorld dep p).accruedOutputs
        (fun r k => if ¬ GoodO p r k then (1 : ℝ≥0∞) else 0) T ∂(ν.prod dynMeasure))
        ≤ ENNReal.ofReal β_rate)
    (hEO_rate : longRun (fun T => ∫⁻ p, (unifiedWorld dep p).accruedOutputs
        (fun r k => if GoodO p r k ∧ 0 < k ∧ ¬ GoodO p r (k - 1) then (1 : ℝ≥0∞) else 0) T
        ∂(ν.prod dynMeasure)) ≤ ENNReal.ofReal γ_rate)
    -- Frame-level sync tail-split
    (GoodSync : UnifiedSpace H R → ℕ → Prop) [∀ p, DecidablePred (GoodSync p)]
    {ε_sync F_sync r_sync : ℝ} (hεs : 0 ≤ ε_sync) (hFs : 0 ≤ F_sync) (hrs : 0 ≤ r_sync)
    (hgood_sync : ∀ p n, GoodSync p n →
      (unifiedWorld dep p).syncCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n ≤ ENNReal.ofReal ε_sync)
    (hbad_sync : ∀ p n, ¬ GoodSync p n →
      (unifiedWorld dep p).syncCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n ≤ ENNReal.ofReal F_sync)
    (hm_sync : ∀ T : Time, Measurable fun p : UnifiedSpace H R =>
      ∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T ∧ ¬ GoodSync p n
        then (1 : ℝ≥0∞) else 0)
    (hrate_sync : longRun (fun T => ∫⁻ p,
        ∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T ∧ ¬ GoodSync p n
          then (1 : ℝ≥0∞) else 0 ∂(ν.prod dynMeasure)) ≤ ENNReal.ofReal r_sync)
    -- Frame-level latency tail-split
    (GoodLat : UnifiedSpace H R → ℕ → Prop) [∀ p, DecidablePred (GoodLat p)]
    {ε_lat F_lat r_lat : ℝ} (hεl : 0 ≤ ε_lat) (hFl : 0 ≤ F_lat) (hrl : 0 ≤ r_lat)
    (hgood_lat : ∀ p n, GoodLat p n →
      (unifiedWorld dep p).latencyCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n ≤ ENNReal.ofReal ε_lat)
    (hbad_lat : ∀ p n, ¬ GoodLat p n →
      (unifiedWorld dep p).latencyCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n ≤ ENNReal.ofReal F_lat)
    (hm_lat : ∀ T : Time, Measurable fun p : UnifiedSpace H R =>
      ∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T ∧ ¬ GoodLat p n
        then (1 : ℝ≥0∞) else 0)
    (hrate_lat : longRun (fun T => ∫⁻ p,
        ∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T ∧ ¬ GoodLat p n
          then (1 : ℝ≥0∞) else 0 ∂(ν.prod dynMeasure)) ≤ ENNReal.ofReal r_lat)
    -- Frame-level tracking tail-split (with optional extra tail term `T_trk` for unbounded targets)
    (GoodTrk : UnifiedSpace H R → ℕ → Prop) [∀ p, DecidablePred (GoodTrk p)]
    (T_trk : UnifiedSpace H R → ℕ → ℝ≥0∞)
    {ε_trk F_trk r_trk : ℝ} (hεt : 0 ≤ ε_trk) (hFt : 0 ≤ F_trk) (hrt : 0 ≤ r_trk)
    {E_trk : ℝ≥0∞}
    (hgood_trk : ∀ p n, GoodTrk p n →
      (unifiedWorld dep p).trackingCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n ≤ ENNReal.ofReal ε_trk)
    (hbad_trk : ∀ p n, ¬ GoodTrk p n →
      (unifiedWorld dep p).trackingCost
        ((unifiedSolution dep lookahead c u adaptTime ermWindow).plays
          (unifiedWorld dep p) lookahead) n ≤ ENNReal.ofReal F_trk + T_trk p n)
    (hm_trk : ∀ T : Time, Measurable fun p : UnifiedSpace H R =>
      ∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T ∧ ¬ GoodTrk p n
        then (1 : ℝ≥0∞) else 0)
    (hm_Ttrk : ∀ T : Time, Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedFrames (T_trk p) T)
    (hrate_trk : longRun (fun T => ∫⁻ p,
        ∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T ∧ ¬ GoodTrk p n
          then (1 : ℝ≥0∞) else 0 ∂(ν.prod dynMeasure)) ≤ ENNReal.ofReal r_trk)
    (hextra_trk : longRun (fun T => ∫⁻ p,
        (unifiedWorld dep p).accruedFrames (T_trk p) T ∂(ν.prod dynMeasure)) ≤ E_trk) :
    let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
    let s₀ := Real.exp maxClockLogRate / dep.rate
    let M_b := 2 + 2 * (Real.exp (2 * maxClockLogRate) - 1 + u)
    let C_good := dep.rate * Real.exp maxClockLogRate * (L_good + s₀)
    σ.avgExpectedCost (ν.prod dynMeasure) (unifiedWorld dep) lookahead c
      ≤ (c.sync : ℝ≥0∞) * ENNReal.ofReal (ε_sync + F_sync * s₀ * r_sync)
        + (c.latency : ℝ≥0∞) * ENNReal.ofReal (ε_lat + F_lat * s₀ * r_lat)
        + (c.tracking : ℝ≥0∞) * (ENNReal.ofReal (ε_trk + F_trk * s₀ * r_trk) + E_trk)
        + (c.roughness : ℝ≥0∞) * ENNReal.ofReal
            (unifiedSliceRoughRate dep lookahead c u adaptTime ermWindow W_lip β_rate γ_rate)
        + (c.missed : ℝ≥0∞) * ENNReal.ofReal (M_b * β_rate + C_good * γ_rate)
        + (c.discontinuities : ℝ≥0∞) * ENNReal.ofReal (β_rate + γ_rate) := by
  intro σ s₀ M_b C_good
  set μ : Measure (UnifiedSpace H R) := ν.prod dynMeasure
  have : IsProbabilityMeasure μ := Measure.prod.instIsProbabilityMeasure ν dynMeasure
  have hu1 : u < 1 := by linarith
  have ha : 0 ≤ adaptTime := hAT.le
  have hs0 : 0 ≤ s₀ := div_nonneg (Real.exp_pos _).le dep.rate_pos.le
  have hA1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
    Real.one_le_exp (by unfold maxClockLogRate; norm_num)
  have hMb : 0 ≤ M_b := by dsimp only [M_b]; linarith
  have hCg : 0 ≤ C_good := mul_nonneg (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le) (by linarith)
  set C_hard := dep.rate * Real.exp maxClockLogRate
    * (unifiedHardLatencyCap dep lookahead c u adaptTime ermWindow + s₀)
  -- Setup roughness pointwise measurable envelope
  set rOut := dep.rate * Real.exp maxClockLogRate
  set cp := unifiedContPaceCap dep lookahead c u adaptTime ermWindow
  set c1 : ℝ := 2 * dep.rate * Real.exp (5 * maxClockLogRate) * cp ^ 2
  set c2 : ℝ := 200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate) / dep.rate
  set cJ : ℝ := unifiedJumpRoughCap dep u
  have hrOut_nn : 0 ≤ rOut := mul_nonneg dep.rate_pos.le (Real.exp_pos _).le
  have hcp_nn : 0 ≤ cp := unifiedContPaceCap_nonneg dep lookahead c hu0 adaptTime ermWindow
  have hc1_nn : 0 ≤ c1 := by have hrp := dep.rate_pos; dsimp only [c1]; positivity
  have hc2_nn : 0 ≤ c2 := by have hrp := dep.rate_pos; dsimp only [c2]; positivity
  have hcJ_nn : 0 ≤ cJ := by
    dsimp only [cJ]; unfold unifiedJumpRoughCap
    exact mul_nonneg (mul_nonneg (sq_nonneg _) dep.rate_pos.le) (Real.exp_pos _).le
  set gOut : Time → DynSpace H R → ℝ≥0∞ := fun T ω =>
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (max 0 T
      + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
  have hgOut_m : ∀ T, Measurable (gOut T) := fun T => by
    dsimp only [gOut]
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
    change Measurable fun ω : DynSpace H R => ENNReal.ofReal (rOut * (max 0 T
      + max 0 (-((1 / 4 : ℝ) * ω (.devStartG (dep.device r))))) + 1)
    fun_prop
  have hgOut_ge : ∀ T, 0 ≤ T → ∀ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T ≤ gOut T p.2 := fun T hT p => by
    unfold World.accruedOutputs; dsimp only [gOut]; gcongr with r _
    simpa [max_eq_right hT] using unifiedWorld_outCount_le dep p r hT
  have hlip_m := measurable_maxDevWanderLipSq dep
  -- Six explicitly measurable envelopes `G1..G6`
  let badO : Time → UnifiedSpace H R → ℝ≥0∞ := fun T p =>
    (unifiedWorld dep p).accruedOutputs (fun r k => if ¬ GoodO p r k then (1 : ℝ≥0∞) else 0) T
  let excO : Time → UnifiedSpace H R → ℝ≥0∞ := fun T p =>
    (unifiedWorld dep p).accruedOutputs
      (fun r k => if GoodO p r k ∧ 0 < k ∧ ¬ GoodO p r (k - 1) then (1 : ℝ≥0∞) else 0) T
  let G1 : Time → UnifiedSpace H R → ℝ≥0∞ := fun T p =>
    ENNReal.ofReal ε_sync * (ENNReal.ofReal T + ENNReal.ofReal s₀)
      + ENNReal.ofReal (F_sync * s₀)
          * (∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T ∧ ¬ GoodSync p n
              then (1 : ℝ≥0∞) else 0)
  let G2 : Time → UnifiedSpace H R → ℝ≥0∞ := fun T p =>
    ENNReal.ofReal ε_lat * (ENNReal.ofReal T + ENNReal.ofReal s₀)
      + ENNReal.ofReal (F_lat * s₀)
          * (∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T ∧ ¬ GoodLat p n
              then (1 : ℝ≥0∞) else 0)
  let G3 : Time → UnifiedSpace H R → ℝ≥0∞ := fun T p =>
    ENNReal.ofReal ε_trk * (ENNReal.ofReal T + ENNReal.ofReal s₀)
      + ENNReal.ofReal (F_trk * s₀)
          * (∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T ∧ ¬ GoodTrk p n
              then (1 : ℝ≥0∞) else 0)
      + (unifiedWorld dep p).accruedFrames (T_trk p) T
  let G4 : Time → UnifiedSpace H R → ℝ≥0∞ := fun T p =>
    (ENNReal.ofReal c1 + ENNReal.ofReal c2
        * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))) * gOut T p.2
      + ENNReal.ofReal cJ * badO T p + ENNReal.ofReal cJ * excO T p + ENNReal.ofReal (2 * cJ)
  let G5 : Time → UnifiedSpace H R → ℝ≥0∞ := fun T p =>
    ENNReal.ofReal M_b * badO T p + ENNReal.ofReal C_good * excO T p + ENNReal.ofReal (2 * C_hard)
  let G6 : Time → UnifiedSpace H R → ℝ≥0∞ := fun T p => badO T p + excO T p + 1
  -- Pointwise bounds for each of the 6 components on `0 ≤ T`
  have hG1_pt : ∀ T, 0 ≤ T → ∀ p,
      (unifiedWorld dep p).accruedFrames ((unifiedWorld dep p).syncCost
        (σ.plays (unifiedWorld dep p) lookahead)) T ≤ G1 T p := fun T hT p => by
    have h := accruedFrames_tailSplit_pt_le dep (fun p n => (unifiedWorld dep p).syncCost
        (σ.plays (unifiedWorld dep p) lookahead) n) GoodSync (fun _ _ => 0) hFs
      hgood_sync (fun p n hn => by simpa using hbad_sync p n hn) p hT
    simpa [G1, World.accruedFrames] using h
  have hG2_pt : ∀ T, 0 ≤ T → ∀ p,
      (unifiedWorld dep p).accruedFrames ((unifiedWorld dep p).latencyCost
        (σ.plays (unifiedWorld dep p) lookahead)) T ≤ G2 T p := fun T hT p => by
    have h := accruedFrames_tailSplit_pt_le dep (fun p n => (unifiedWorld dep p).latencyCost
        (σ.plays (unifiedWorld dep p) lookahead) n) GoodLat (fun _ _ => 0) hFl
      hgood_lat (fun p n hn => by simpa using hbad_lat p n hn) p hT
    simpa [G2, World.accruedFrames] using h
  have hG3_pt : ∀ T, 0 ≤ T → ∀ p,
      (unifiedWorld dep p).accruedFrames ((unifiedWorld dep p).trackingCost
        (σ.plays (unifiedWorld dep p) lookahead)) T ≤ G3 T p := fun T hT p =>
    accruedFrames_tailSplit_pt_le dep (fun p n => (unifiedWorld dep p).trackingCost
        (σ.plays (unifiedWorld dep p) lookahead) n) GoodTrk T_trk hFt
      hgood_trk hbad_trk p hT
  have hG6_pt : ∀ T p,
      (unifiedWorld dep p).accruedOutputs
        (fun r k => (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
      ≤ G6 T p := fun T p =>
    unifiedSolution_localized_disc_pt_le dep hR lookahead c hu0 hu1 adaptTime ermWindow GoodO
      (fun p r k hk => let ⟨x, hx, _⟩ := hgoodO_play p r k hk; ⟨x, hx⟩) p T
  have hG5_pt : ∀ T p,
      (unifiedWorld dep p).accruedOutputs
        (fun r k => (missedAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
      ≤ G5 T p := fun T p =>
    unifiedSolution_localized_missed_pt_le dep hR lookahead c hu0 hu ha ermWindow GoodO hLg
      hgoodO_play p T
  have hG4_pt : ∀ T, 0 ≤ T → ∀ p,
      (unifiedWorld dep p).accruedOutputs
        ((unifiedWorld dep p).roughnessCost (σ.plays (unifiedWorld dep p) lookahead)) T
      ≤ G4 T p := fun T hT p => by
    set w := unifiedWorld dep p
    set plays := σ.plays w lookahead
    have hsplit := unifiedWorld_accruedOutputs_roughness_split_le dep p hu0 hu1
      (unifiedSolution_withinStep dep lookahead c hu0 adaptTime ermWindow w lookahead)
      (fun r k x y hx hy => by
        have hstep := abs_le.mp (unifiedSolution_adj_step dep lookahead c hu0 adaptTime ermWindow
          w lookahead r hx hy)
        exact ⟨by linarith, by linarith⟩)
      (fun r k x hx => codedSolution_plays_nonneg σ w lookahead r k hx) T
    have hpc_le : w.accruedOutputs (paceChangeSq plays) T
        ≤ ENNReal.ofReal (cp ^ 2) * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
      unfold World.accruedOutputs
      rw [← mul_assoc, mul_comm (ENNReal.ofReal (cp ^ 2)), mul_assoc]
      gcongr; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ => ?_
      rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun k => ?_
      split_ifs
      · rw [mul_one]; unfold paceChangeSq
        cases hx : plays r k with
        | none => exact zero_le
        | some x =>
          cases hy : plays r (k + 1) with
          | none => exact zero_le
          | some y =>
            cases hz : plays r (k + 2) with
            | none => exact zero_le
            | some z =>
              refine ENNReal.ofReal_le_ofReal ?_
              rw [← sq_abs ((z - y) - (y - x))]
              exact pow_le_pow_left₀ (abs_nonneg _)
                (unifiedSolution_cont_paceChange_le dep lookahead c hu0 hAT ermWindow p r
                  hx hy hz) 2
      · simp
    have h1 : ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
          * w.accruedOutputs (paceChangeSq plays) T
        ≤ ENNReal.ofReal c1 * gOut T p.2 := by
      calc _ ≤ ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
              * (ENNReal.ofReal (cp ^ 2) * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T) := by gcongr
        _ = ENNReal.ofReal c1 * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
              have hrp := dep.rate_pos
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal c1 * gOut T p.2 := by gcongr; exact hgOut_ge T hT p
    have h2 : ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate)
            * maxDevWanderLipSq dep (extractHyper p.1) / dep.rate)
          * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
        ≤ ENNReal.ofReal c2 * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
            * gOut T p.2 := by
      have heq : 200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate)
            * maxDevWanderLipSq dep (extractHyper p.1) / dep.rate
          = c2 * maxDevWanderLipSq dep (extractHyper p.1) := by dsimp only [c2]; ring
      rw [heq, ENNReal.ofReal_mul hc2_nn]
      gcongr; exact hgOut_ge T hT p
    have h3 : ENNReal.ofReal cJ
          * (w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T + 1)
        ≤ ENNReal.ofReal cJ * badO T p + ENNReal.ofReal cJ * excO T p
          + ENNReal.ofReal (2 * cJ) := by
      have hdisc := hG6_pt T p
      have hstep : w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T + 1
          ≤ badO T p + excO T p + 2 := by
        calc _ ≤ (badO T p + excO T p + 1) + 1 := add_le_add_left hdisc 1
          _ = badO T p + excO T p + 2 := by rw [add_assoc]; norm_num
      calc _ ≤ ENNReal.ofReal cJ * (badO T p + excO T p + 2) := mul_le_mul_right hstep _
        _ = ENNReal.ofReal cJ * badO T p + ENNReal.ofReal cJ * excO T p
              + ENNReal.ofReal (2 * cJ) := by
              rw [mul_add, mul_add, show ENNReal.ofReal cJ * 2 = ENNReal.ofReal (2 * cJ) by
                rw [mul_comm, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]]
    calc w.accruedOutputs (w.roughnessCost plays) T
        ≤ ENNReal.ofReal c1 * gOut T p.2
          + ENNReal.ofReal c2 * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))
            * gOut T p.2
          + (ENNReal.ofReal cJ * badO T p + ENNReal.ofReal cJ * excO T p
            + ENNReal.ofReal (2 * cJ)) :=
            hsplit.trans (add_le_add (add_le_add h1 h2) h3)
      _ = G4 T p := by dsimp only [G4]; ring
  -- Measurability of all 6 envelopes `G1..G6`
  have hmG1 : ∀ T, Measurable (G1 T) := fun T =>
    measurable_const.add (measurable_const.mul (hm_sync T))
  have hmG2 : ∀ T, Measurable (G2 T) := fun T =>
    measurable_const.add (measurable_const.mul (hm_lat T))
  have hmG3 : ∀ T, Measurable (G3 T) := fun T =>
    (measurable_const.add (measurable_const.mul (hm_trk T))).add (hm_Ttrk T)
  have hmG4 : ∀ T, Measurable (G4 T) := fun T =>
    ((((measurable_const.add (measurable_const.mul (hlip_m.comp measurable_fst))).mul
        ((hgOut_m T).comp measurable_snd)).add (measurable_const.mul (hm_BO T))).add
      (measurable_const.mul (hm_EO T))).add measurable_const
  have hmG5 : ∀ T, Measurable (G5 T) := fun T =>
    ((measurable_const.mul (hm_BO T)).add (measurable_const.mul (hm_EO T))).add measurable_const
  -- Combine all 6 into one integral bound for `0 ≤ T`
  have hacc_int : ∀ T, 0 ≤ T →
      ∫⁻ p, (unifiedWorld dep p).accruedCost (σ.plays (unifiedWorld dep p) lookahead) c T ∂μ
        ≤ (c.sync : ℝ≥0∞) * ∫⁻ p, G1 T p ∂μ
          + (c.latency : ℝ≥0∞) * ∫⁻ p, G2 T p ∂μ
          + (c.tracking : ℝ≥0∞) * ∫⁻ p, G3 T p ∂μ
          + (c.roughness : ℝ≥0∞) * ∫⁻ p, G4 T p ∂μ
          + (c.missed : ℝ≥0∞) * ∫⁻ p, G5 T p ∂μ
          + (c.discontinuities : ℝ≥0∞) * ∫⁻ p, G6 T p ∂μ := fun T hT => by
    have hpt : ∀ p, (unifiedWorld dep p).accruedCost (σ.plays (unifiedWorld dep p) lookahead) c T
        ≤ (c.sync : ℝ≥0∞) * G1 T p + (c.latency : ℝ≥0∞) * G2 T p
          + (c.tracking : ℝ≥0∞) * G3 T p + (c.roughness : ℝ≥0∞) * G4 T p
          + (c.missed : ℝ≥0∞) * G5 T p + (c.discontinuities : ℝ≥0∞) * G6 T p := fun p => by
      unfold World.accruedCost
      gcongr
      · exact hG1_pt T hT p
      · exact hG2_pt T hT p
      · exact hG3_pt T hT p
      · exact hG4_pt T hT p
      · exact hG5_pt T p
      · exact hG6_pt T p
    refine (lintegral_mono hpt).trans_eq ?_
    have hm1 : Measurable fun p => (c.sync : ℝ≥0∞) * G1 T p := measurable_const.mul (hmG1 T)
    have hm12 : Measurable fun p => (c.sync : ℝ≥0∞) * G1 T p + (c.latency : ℝ≥0∞) * G2 T p :=
      hm1.add (measurable_const.mul (hmG2 T))
    have hm123 : Measurable fun p => (c.sync : ℝ≥0∞) * G1 T p + (c.latency : ℝ≥0∞) * G2 T p
        + (c.tracking : ℝ≥0∞) * G3 T p := hm12.add (measurable_const.mul (hmG3 T))
    have hm1234 : Measurable fun p => (c.sync : ℝ≥0∞) * G1 T p + (c.latency : ℝ≥0∞) * G2 T p
        + (c.tracking : ℝ≥0∞) * G3 T p + (c.roughness : ℝ≥0∞) * G4 T p :=
      hm123.add (measurable_const.mul (hmG4 T))
    have hm12345 : Measurable fun p => (c.sync : ℝ≥0∞) * G1 T p + (c.latency : ℝ≥0∞) * G2 T p
        + (c.tracking : ℝ≥0∞) * G3 T p + (c.roughness : ℝ≥0∞) * G4 T p
        + (c.missed : ℝ≥0∞) * G5 T p := hm1234.add (measurable_const.mul (hmG5 T))
    rw [lintegral_add_left hm12345, lintegral_add_left hm1234, lintegral_add_left hm123,
      lintegral_add_left hm12, lintegral_add_left hm1,
      lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_const_mul' _ _ ENNReal.coe_ne_top,
      lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_const_mul' _ _ ENNReal.coe_ne_top,
      lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  -- Long-run bounds for each of the 6 envelopes
  have hL1 : longRun (fun T => ∫⁻ p, G1 T p ∂μ)
      ≤ ENNReal.ofReal (ε_sync + F_sync * s₀ * r_sync) := by
    have heq : ∀ T, ∫⁻ p, G1 T p ∂μ
        = (ENNReal.ofReal ε_sync * ENNReal.ofReal T + ENNReal.ofReal ε_sync * ENNReal.ofReal s₀)
          + ENNReal.ofReal (F_sync * s₀) * ∫⁻ p, (∑' n,
              if (unifiedWorld dep p).source.capture n < T ∧ ¬ GoodSync p n
              then (1 : ℝ≥0∞) else 0) ∂μ := fun T => by
      dsimp only [G1]
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul _ (hm_sync T), mul_add]
    simp_rw [heq]
    have ha1 := longRun_linear_le_ts (ENNReal.ofReal ε_sync)
      (ENNReal.ofReal ε_sync * ENNReal.ofReal s₀)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    have ha2 : longRun (fun T => ENNReal.ofReal (F_sync * s₀) * ∫⁻ p, (∑' n,
          if (unifiedWorld dep p).source.capture n < T ∧ ¬ GoodSync p n
          then (1 : ℝ≥0∞) else 0) ∂μ) ≤ ENNReal.ofReal (F_sync * s₀ * r_sync) :=
      (longRun_const_mul_le ENNReal.ofReal_ne_top _).trans
        ((mul_le_mul_right hrate_sync _).trans_eq (ENNReal.ofReal_mul (mul_nonneg hFs hs0)).symm)
    exact (longRun_add_le _ _).trans ((add_le_add ha1 ha2).trans_eq
      (ENNReal.ofReal_add hεs (mul_nonneg (mul_nonneg hFs hs0) hrs)).symm)
  have hL2 : longRun (fun T => ∫⁻ p, G2 T p ∂μ)
      ≤ ENNReal.ofReal (ε_lat + F_lat * s₀ * r_lat) := by
    have heq : ∀ T, ∫⁻ p, G2 T p ∂μ
        = (ENNReal.ofReal ε_lat * ENNReal.ofReal T + ENNReal.ofReal ε_lat * ENNReal.ofReal s₀)
          + ENNReal.ofReal (F_lat * s₀) * ∫⁻ p, (∑' n,
              if (unifiedWorld dep p).source.capture n < T ∧ ¬ GoodLat p n
              then (1 : ℝ≥0∞) else 0) ∂μ := fun T => by
      dsimp only [G2]
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul _ (hm_lat T), mul_add]
    simp_rw [heq]
    have ha1 := longRun_linear_le_ts (ENNReal.ofReal ε_lat)
      (ENNReal.ofReal ε_lat * ENNReal.ofReal s₀)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    have ha2 : longRun (fun T => ENNReal.ofReal (F_lat * s₀) * ∫⁻ p, (∑' n,
          if (unifiedWorld dep p).source.capture n < T ∧ ¬ GoodLat p n
          then (1 : ℝ≥0∞) else 0) ∂μ) ≤ ENNReal.ofReal (F_lat * s₀ * r_lat) :=
      (longRun_const_mul_le ENNReal.ofReal_ne_top _).trans
        ((mul_le_mul_right hrate_lat _).trans_eq (ENNReal.ofReal_mul (mul_nonneg hFl hs0)).symm)
    exact (longRun_add_le _ _).trans ((add_le_add ha1 ha2).trans_eq
      (ENNReal.ofReal_add hεl (mul_nonneg (mul_nonneg hFl hs0) hrl)).symm)
  have hL3 : longRun (fun T => ∫⁻ p, G3 T p ∂μ)
      ≤ ENNReal.ofReal (ε_trk + F_trk * s₀ * r_trk) + E_trk := by
    have heq : ∀ T, ∫⁻ p, G3 T p ∂μ
        = ((ENNReal.ofReal ε_trk * ENNReal.ofReal T + ENNReal.ofReal ε_trk * ENNReal.ofReal s₀)
          + ENNReal.ofReal (F_trk * s₀) * ∫⁻ p, (∑' n,
              if (unifiedWorld dep p).source.capture n < T ∧ ¬ GoodTrk p n
              then (1 : ℝ≥0∞) else 0) ∂μ)
          + ∫⁻ p, (unifiedWorld dep p).accruedFrames (T_trk p) T ∂μ := fun T => by
      dsimp only [G3]
      have hm_trk_pre : Measurable fun p : UnifiedSpace H R =>
          ENNReal.ofReal ε_trk * (ENNReal.ofReal T + ENNReal.ofReal s₀)
            + ENNReal.ofReal (F_trk * s₀)
                * (∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T ∧ ¬ GoodTrk p n
                    then (1 : ℝ≥0∞) else 0) :=
        measurable_const.add (measurable_const.mul (hm_trk T))
      rw [lintegral_add_left hm_trk_pre, lintegral_add_left measurable_const, lintegral_const,
        measure_univ, mul_one, lintegral_const_mul _ (hm_trk T), mul_add]
    simp_rw [heq]
    have ha1 := longRun_linear_le_ts (ENNReal.ofReal ε_trk)
      (ENNReal.ofReal ε_trk * ENNReal.ofReal s₀)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    have ha2 : longRun (fun T => ENNReal.ofReal (F_trk * s₀) * ∫⁻ p, (∑' n,
          if (unifiedWorld dep p).source.capture n < T ∧ ¬ GoodTrk p n
          then (1 : ℝ≥0∞) else 0) ∂μ) ≤ ENNReal.ofReal (F_trk * s₀ * r_trk) :=
      (longRun_const_mul_le ENNReal.ofReal_ne_top _).trans
        ((mul_le_mul_right hrate_trk _).trans_eq (ENNReal.ofReal_mul (mul_nonneg hFt hs0)).symm)
    refine (longRun_add_le _ _).trans (add_le_add ?_ hextra_trk)
    exact (longRun_add_le _ _).trans ((add_le_add ha1 ha2).trans_eq
      (ENNReal.ofReal_add hεt (mul_nonneg (mul_nonneg hFt hs0) hrt)).symm)
  have hL4 : longRun (fun T => ∫⁻ p, G4 T p ∂μ)
      ≤ ENNReal.ofReal (unifiedSliceRoughRate dep lookahead c u adaptTime ermWindow W_lip β_rate
          γ_rate) := by
    set fCont : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
      (ENNReal.ofReal c1 + ENNReal.ofReal c2
        * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))) * gOut T p.2 ∂μ
    have heq : ∀ T, ∫⁻ p, G4 T p ∂μ
        = fCont T + ENNReal.ofReal cJ * ∫⁻ p, badO T p ∂μ
          + ENNReal.ofReal cJ * ∫⁻ p, excO T p ∂μ + ENNReal.ofReal (2 * cJ) := fun T => by
      dsimp only [G4, fCont]
      have hmc : Measurable fun p : UnifiedSpace H R =>
          (ENNReal.ofReal c1 + ENNReal.ofReal c2
            * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))) * gOut T p.2 :=
        (measurable_const.add (measurable_const.mul (hlip_m.comp measurable_fst))).mul
          ((hgOut_m T).comp measurable_snd)
      have hmcB : Measurable fun p : UnifiedSpace H R =>
          (ENNReal.ofReal c1 + ENNReal.ofReal c2
            * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))) * gOut T p.2
            + ENNReal.ofReal cJ * badO T p :=
        hmc.add (measurable_const.mul (hm_BO T))
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_add_left hmcB, lintegral_add_left hmc, lintegral_const_mul _ (hm_BO T),
        lintegral_const_mul _ (hm_EO T)]
    have hfCont_mono : Monotone fCont := fun T₁ T₂ h12 => lintegral_mono fun p => by
      gcongr; dsimp only [gOut]; gcongr with r _
    have hgOut_int : ∀ N : ℕ, ∫⁻ ω : DynSpace H R, gOut ((N : ℝ) + 1) ω ∂dynMeasure
        ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := fun N => by
      have hR_ne0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
      have hR_top : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
      have hT_nn : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
      dsimp only [gOut]
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hR_ne0),
        lintegral_finsetSum _ fun r _ => by
          change Measurable fun ω : DynSpace H R => ENNReal.ofReal (rOut * (max 0 ((N : ℝ) + 1)
            + max 0 (-((1 / 4 : ℝ) * ω (.devStartG (dep.device r))))) + 1)
          fun_prop]
      have hper : ∀ r : Fin R, ∫⁻ ω : DynSpace H R, ENNReal.ofReal (rOut * (max 0 ((N : ℝ) + 1)
            + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1) ∂dynMeasure
          ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := fun r => by
        rw [max_eq_right hT_nn]
        have hrew : ∀ ω : DynSpace H R,
            ENNReal.ofReal (rOut * (((N : ℝ) + 1)
              + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
            = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
              + ENNReal.ofReal rOut * ENNReal.ofReal
                (max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) := fun ω => by
          have h1 : rOut * (((N : ℝ) + 1)
                + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1
              = rOut * (N : ℝ) + (rOut + 1)
                + rOut * max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r)) := by ring
          rw [h1, ENNReal.ofReal_add (by positivity) (mul_nonneg hrOut_nn (le_max_left _ _)),
            ENNReal.ofReal_add (by positivity) (by linarith),
            ENNReal.ofReal_mul hrOut_nn, ENNReal.ofReal_mul hrOut_nn, ENNReal.ofReal_natCast]
        simp_rw [hrew]
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        calc _ ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
                + ENNReal.ofReal rOut * ENNReal.ofReal 10 := by
                  gcongr; exact lintegral_neg_devStartTime_le (dep.device r)
          _ = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
                rw [add_assoc, ← ENNReal.ofReal_mul hrOut_nn,
                  ← ENNReal.ofReal_add (by linarith) (by linarith)]
                congr 2; ring
      calc _ ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R,
              (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) := by
              gcongr with r _; exact hper r
        _ = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← mul_assoc, ENNReal.inv_mul_cancel hR_ne0 hR_top, one_mul]
    set C12 : ℝ := c1 + c2 * W_lip
    have hC12_nn : 0 ≤ C12 := add_nonneg hc1_nn (mul_nonneg hc2_nn hW)
    have hfCont_lr : longRun fCont ≤ ENNReal.ofReal (C12 * rOut) := by
      refine longRun_le_of_nat_bound hfCont_mono
        (C := ENNReal.ofReal C12 * ENNReal.ofReal (11 * rOut + 1))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) fun N => ?_
      dsimp only [fCont, μ]
      have hm_p : Measurable fun p : UnifiedSpace H R =>
          (ENNReal.ofReal c1 + ENNReal.ofReal c2
            * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))) * gOut ((N : ℝ) + 1) p.2 :=
        (measurable_const.add (measurable_const.mul (hlip_m.comp measurable_fst))).mul
          ((hgOut_m _).comp measurable_snd)
      rw [MeasureTheory.lintegral_prod _ hm_p.aemeasurable]
      have hθ_int : ∫⁻ θ : HyperSpace H R, (ENNReal.ofReal c1 + ENNReal.ofReal c2
            * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ))) ∂ν
          ≤ ENNReal.ofReal C12 := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        calc _ ≤ ENNReal.ofReal c1 + ENNReal.ofReal c2 * ENNReal.ofReal W_lip := by gcongr
          _ = ENNReal.ofReal C12 := by
                rw [← ENNReal.ofReal_mul hc2_nn, ← ENNReal.ofReal_add hc1_nn (mul_nonneg hc2_nn hW)]
      calc ∫⁻ θ, ∫⁻ ω, _ ∂dynMeasure ∂ν
          ≤ ∫⁻ θ, (ENNReal.ofReal c1 + ENNReal.ofReal c2
                * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)))
              * (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) ∂ν :=
            lintegral_mono fun θ => by
              dsimp only
              rw [lintegral_const_mul' _ _ (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
                ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩)]
              gcongr; exact hgOut_int N
        _ = (∫⁻ θ, (ENNReal.ofReal c1 + ENNReal.ofReal c2
                * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ))) ∂ν)
              * (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) :=
            lintegral_mul_const _ (measurable_const.add (measurable_const.mul hlip_m))
        _ ≤ ENNReal.ofReal C12
              * (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) := by gcongr
        _ = ENNReal.ofReal (C12 * rOut) * (N : ℝ≥0∞)
              + ENNReal.ofReal C12 * ENNReal.ofReal (11 * rOut + 1) := by
            rw [mul_add, ← mul_assoc, ENNReal.ofReal_mul hC12_nn]
    simp_rw [heq]
    calc _ ≤ ENNReal.ofReal (C12 * rOut) + ENNReal.ofReal cJ * ENNReal.ofReal β_rate
            + ENNReal.ofReal cJ * ENNReal.ofReal γ_rate + 0 :=
          (longRun_add_le _ _).trans (add_le_add ((longRun_add_le _ _).trans (add_le_add
            ((longRun_add_le _ _).trans (add_le_add hfCont_lr
              ((longRun_const_mul_le ENNReal.ofReal_ne_top _).trans (mul_le_mul_right hBO_rate _))))
            ((longRun_const_mul_le ENNReal.ofReal_ne_top _).trans (mul_le_mul_right hEO_rate _))))
            (longRun_const_zero_ts _ ENNReal.ofReal_ne_top).le)
      _ = ENNReal.ofReal (unifiedSliceRoughRate dep lookahead c u adaptTime ermWindow W_lip β_rate
            γ_rate) := by
          rw [add_zero, ← ENNReal.ofReal_mul hcJ_nn, ← ENNReal.ofReal_mul hcJ_nn,
            ← ENNReal.ofReal_add (mul_nonneg hC12_nn hrOut_nn) (mul_nonneg hcJ_nn hβ),
            ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hC12_nn hrOut_nn) (mul_nonneg hcJ_nn hβ))
              (mul_nonneg hcJ_nn hγ)]
          congr 1; unfold unifiedSliceRoughRate; dsimp only [C12, c1, c2, cJ, cp, rOut]; ring
  have hL5 : longRun (fun T => ∫⁻ p, G5 T p ∂μ)
      ≤ ENNReal.ofReal (M_b * β_rate + C_good * γ_rate) := by
    have heq : ∀ T, ∫⁻ p, G5 T p ∂μ
        = ENNReal.ofReal M_b * ∫⁻ p, badO T p ∂μ + ENNReal.ofReal C_good * ∫⁻ p, excO T p ∂μ
          + ENNReal.ofReal (2 * C_hard) := fun T => by
      dsimp only [G5]
      have hmMb : Measurable fun p : UnifiedSpace H R => ENNReal.ofReal M_b * badO T p :=
        measurable_const.mul (hm_BO T)
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_add_left hmMb, lintegral_const_mul _ (hm_BO T),
        lintegral_const_mul _ (hm_EO T)]
    simp_rw [heq]
    calc _ ≤ ENNReal.ofReal M_b * ENNReal.ofReal β_rate
            + ENNReal.ofReal C_good * ENNReal.ofReal γ_rate + 0 :=
          (longRun_add_le _ _).trans (add_le_add ((longRun_add_le _ _).trans (add_le_add
            ((longRun_const_mul_le ENNReal.ofReal_ne_top _).trans (mul_le_mul_right hBO_rate _))
            ((longRun_const_mul_le ENNReal.ofReal_ne_top _).trans (mul_le_mul_right hEO_rate _))))
            (longRun_const_zero_ts _ ENNReal.ofReal_ne_top).le)
      _ = ENNReal.ofReal (M_b * β_rate + C_good * γ_rate) := by
          rw [add_zero, ← ENNReal.ofReal_mul hMb, ← ENNReal.ofReal_mul hCg,
            ← ENNReal.ofReal_add (mul_nonneg hMb hβ) (mul_nonneg hCg hγ)]
  have hL6 : longRun (fun T => ∫⁻ p, G6 T p ∂μ) ≤ ENNReal.ofReal (β_rate + γ_rate) := by
    have heq : ∀ T, ∫⁻ p, G6 T p ∂μ = ∫⁻ p, badO T p ∂μ + ∫⁻ p, excO T p ∂μ + 1 := fun T => by
      dsimp only [G6]
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, one_mul,
        lintegral_add_left (hm_BO T)]
    simp_rw [heq]
    calc _ ≤ ENNReal.ofReal β_rate + ENNReal.ofReal γ_rate + 0 :=
          (longRun_add_le _ _).trans (add_le_add ((longRun_add_le _ _).trans
            (add_le_add hBO_rate hEO_rate)) (longRun_const_zero_ts 1 ENNReal.one_ne_top).le)
      _ = ENNReal.ofReal (β_rate + γ_rate) := by rw [add_zero, ENNReal.ofReal_add hβ hγ]
  -- Assemble final `avgExpectedCost` bound
  unfold CodedSolution.avgExpectedCost
  have hlr_ev : longRun (fun T => ∫⁻ p, (unifiedWorld dep p).accruedCost
        (σ.plays (unifiedWorld dep p) lookahead) c T ∂μ)
      ≤ longRun (fun T =>
          (c.sync : ℝ≥0∞) * ∫⁻ p, G1 T p ∂μ
          + (c.latency : ℝ≥0∞) * ∫⁻ p, G2 T p ∂μ
          + (c.tracking : ℝ≥0∞) * ∫⁻ p, G3 T p ∂μ
          + (c.roughness : ℝ≥0∞) * ∫⁻ p, G4 T p ∂μ
          + (c.missed : ℝ≥0∞) * ∫⁻ p, G5 T p ∂μ
          + (c.discontinuities : ℝ≥0∞) * ∫⁻ p, G6 T p ∂μ) := by
    unfold longRun
    refine Filter.limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [Filter.eventually_ge_atTop (0 : Time)] with T hT
    exact ENNReal.div_le_div_right (hacc_int T hT) _
  refine hlr_ev.trans ((longRun_add_le _ _).trans (add_le_add
    ((longRun_add_le _ _).trans (add_le_add
      ((longRun_add_le _ _).trans (add_le_add
        ((longRun_add_le _ _).trans (add_le_add
          ((longRun_add_le _ _).trans (add_le_add
            ((longRun_const_mul_le ENNReal.coe_ne_top _).trans (mul_le_mul_right hL1 _))
            ((longRun_const_mul_le ENNReal.coe_ne_top _).trans (mul_le_mul_right hL2 _))))
          ((longRun_const_mul_le ENNReal.coe_ne_top _).trans (mul_le_mul_right hL3 _))))
        ((longRun_const_mul_le ENNReal.coe_ne_top _).trans (mul_le_mul_right hL4 _))))
      ((longRun_const_mul_le ENNReal.coe_ne_top _).trans (mul_le_mul_right hL5 _))))
    ((longRun_const_mul_le ENNReal.coe_ne_top _).trans (mul_le_mul_right hL6 _))))

end TailSplitLongRun

end Unisono.Solutions.Adaptive.Unified
