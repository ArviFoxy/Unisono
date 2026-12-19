/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedTightExposure
public import Unisono.Solutions.Adaptive.UnifiedTightMoments
public import Unisono.Solutions.Adaptive.UnifiedRemoteClosedLoopDevProb
import Unisono.Solutions.Adaptive.UnifiedPlayoutBound

/-!
# Disruption at release

A packet released in a storm or outage must encounter one of five busy
queues, possibly the sender or link pause which changed its release time.
Count them at clipped capture callbacks. The fourth moment pays for all
callbacks displaced by the FIFO, including spill from earlier blocks.
Even and odd clipped callbacks retain one full block of separation.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Exposure
open MeasureTheory Finset Filter
open scoped ENNReal Classical
open Unisono.Spec Unisono.Spec.UnifiedWorld Unisono.Spec.UnifiedWorld.PathSample
open Unisono.Spec.UnifiedWorldKernel (sQ maxClockLogRateK maxClockLogRateK_eq)
open Unisono.Spec.GenerativeWorld (Tame backlog)
open Unisono.Spec.StreamingWorld (fifoMax le_fifoMax)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedTightPhysicalKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel (disruptionMoments disruptionRates)
open Unisono.Solutions.Adaptive.Unified

namespace Queue

def load : ℝ :=
  fpHostPausedLoad + fpLinkPausedLoad + fpOutageLoad + fpMediumStormLoad + fpChannelStormLoad

def jumps : ℝ :=
  fpHostPausedRate + fpLinkPausedRate + fpOutageRate + fpMediumStormRate + fpChannelStormRate

theorem disruptionMoments_real :
    (disruptionMoments : ℝ × ℝ × ℝ) = (load, jumps, fpDevCbJitterPow4Mean) := by
  have h (n : ℤ) (d : ℕ) : (sQ n d : ℝ) = (n : ℝ) / (d : ℝ) := rfl
  unfold disruptionMoments load jumps fpDevCbJitterPow4Mean
  unfold fpHostPausedLoad fpLinkPausedLoad fpOutageLoad fpMediumStormLoad fpChannelStormLoad
    fpHostPausedRate fpLinkPausedRate fpOutageRate fpMediumStormRate fpChannelStormRate
  simp only [h, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Nat.cast_ofNat, Nat.cast_one]
  change (1/4 * Real.exp (-959/200) + 1/2 * Real.exp (-197/50) + 1/2 * Real.exp (-98/25)
      + 1/4 * Real.exp (-171/50) + 1/4 * Real.exp (-33/10),
    875/6 * Real.exp (-1087/200) + 60/1 * Real.exp (-217/50) + 625/33 * Real.exp (-114/25)
      + 125/9 * Real.exp (-203/50) + 395/63 * Real.exp (-193/50),
    24/1 * (1/10000 * (1/10000) * (1/10000 * (1/10000))) * Real.exp (182/25)) = _
  norm_num

/-- One delayed callback can hold back a run of blocks. Its residual
lateness loses at least one spacing before the next block. -/
private theorem fifo_fourth (t j : ℕ → ℝ) {d : ℝ} (hd : 0 < d)
    (step : ∀ b, t b + d ≤ t (b+1)) (hj : ∀ b, 0 ≤ j b) (n : ℕ) :
    let f := fifoMax fun b => t b + j b
    (∑ b ∈ range n, if t b + d < f b then d^4 else 0) ≤ ∑ b ∈ range n, j b ^ 4 := by
  intro f
  let rem (b : ℕ) := max 0 (f b - t b - d)
  have pay (b : ℕ) : (if t b + d < f b then d^4 else 0) + rem b ^ 4 ≤ (f b - t b)^4 := by
    dsimp [rem]
    split
    · rename_i hb
      have hn : 0 ≤ f b - t b - d := by linarith only [hb]
      rw [max_eq_right hn]
      exact (pow_add_pow_le hd.le hn (by decide : 4 ≠ 0)).trans_eq
        (congrArg (· ^ 4) (by ring : d + (f b - t b - d) = f b - t b))
    · rename_i hb
      rw [max_eq_left (by linarith only [le_of_not_gt hb] : f b - t b - d ≤ 0)]
      simp only [zero_pow (by decide : 4 ≠ 0), zero_add]
      positivity
  suffices h : ∀ k, (∑ b ∈ range (k+1), if t b + d < f b then d^4 else 0) +
      rem k ^ 4 ≤ ∑ b ∈ range (k+1), j b ^ 4 by
    cases n with
    | zero => simp
    | succ k => exact (le_add_of_nonneg_right (by positivity)).trans (h k)
  intro k
  induction k with
  | zero =>
    have h0 : f 0 = t 0 + j 0 := by simp [f, fifoMax]
    simpa [h0] using pay 0
  | succ k ih =>
    have hx : f (k+1) ≤ max (f k) (t (k+1) + j (k+1)) := by
      refine sup'_le _ _ fun i hi => ?_
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (mem_range.mp hi)) with h|rfl
      · exact (le_sup' (fun b => t b + j b) (mem_range.mpr h)).trans (le_max_left _ _)
      · exact le_max_right _ _
    have hn : 0 ≤ f (k+1) - t (k+1) :=
      sub_nonneg.mpr ((le_add_of_nonneg_right (hj (k+1))).trans (le_fifoMax (fun a => t a + j a) (k+1)))
    have hstep : (f (k+1) - t (k+1))^4 ≤ rem k ^ 4 + j (k+1)^4 := by
      rcases le_max_iff.mp hx with h|h
      · have h1 : f (k+1) - t (k+1) ≤ rem k :=
          le_trans (by linarith only [h,step k]) (le_max_right _ _)
        exact (pow_le_pow_left₀ hn h1 _).trans (le_add_of_nonneg_right (by positivity))
      · have h1 : f (k+1) - t (k+1) ≤ j (k+1) := by linarith only [h]
        exact (pow_le_pow_left₀ hn h1 _).trans (le_add_of_nonneg_left (by positivity))
    conv_lhs => rw [sum_range_succ, add_assoc]
    conv_rhs => rw [sum_range_succ]
    exact (add_le_add le_rfl ((pay _).trans hstep)).trans
      (by rw [← add_assoc]; exact add_le_add ih le_rfl)

variable {H : Type} {R : ℕ} [DecidableEq H] (dep : Deployment H R)

abbrev B := dep.devBlockSize none
abbrev speed := Real.exp maxClockLogRate
def gap := Real.exp (-maxClockLogRate) * ((B dep : ℝ) / dep.rate)
private def frames (T : Time) := ⌈dep.rate * speed * T⌉₊
private def blocks (T : Time) := frames dep T / B dep
private def stamp (p : UnifiedSpace H R) (b : ℕ) :=
  (unifiedWorld dep p).source.capture ((b+1) * B dep - 1)
private def pre (p : UnifiedSpace H R) (b : ℕ) :=
  capturePrePause (extractHyper p.1) (extractDyn p.2) dep b
private def jitter (p : UnifiedSpace H R) (b : ℕ) :=
  devCbJitter (extractHyper p.1) (extractDyn p.2) dep none b (stamp dep p b)
private def clipped (p : UnifiedSpace H R) (b : ℕ) :=
  min (pre dep p b) (stamp dep p b + gap dep)

omit [DecidableEq H] in
private theorem gap_pos : 0 < gap dep :=
  mul_pos (Real.exp_pos _) (div_pos (Nat.cast_pos.mpr (dep.devBlockSize_pos none)) dep.rate_pos)

private theorem stamp_step (p : UnifiedSpace H R) (b : ℕ) :
    stamp dep p b + gap dep ≤ stamp dep p (b+1) := by
  have h : 1 ≤ (b+1)*B dep := Nat.mul_pos (Nat.succ_pos b) (dep.devBlockSize_pos none)
  have hi : (b+1+1)*B dep - 1 = ((b+1)*B dep - 1) + B dep := by rw [Nat.succ_mul]; omega
  unfold stamp gap
  rw [hi]
  have h0 := (unifiedWorld_capture_sub_bounds dep p
    (Nat.le_add_right ((b+1)*B dep-1) (B dep))).1
  rw [Nat.cast_add, add_sub_cancel_left] at h0
  exact (add_comm _ _).le.trans (le_sub_iff_add_le.mp h0)

private theorem stamp_bounds (p : UnifiedSpace H R) (b : ℕ) :
    0 ≤ stamp dep p b ∧ stamp dep p b ≤ speed * (((b:ℝ)+1) * B dep / dep.rate) := by
  have h := unifiedWorld_capture_sub_bounds dep p (Nat.zero_le ((b+1)*B dep-1))
  rw [unifiedWorld_capture_zero, Nat.cast_zero, sub_zero, sub_zero] at h
  refine ⟨le_trans (by have := dep.rate_pos; positivity) h.1,h.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply div_le_div_of_nonneg_right _ dep.rate_pos.le
  simpa using (Nat.cast_le (α := ℝ)).mpr (Nat.sub_le ((b+1)*B dep) 1)

private theorem pre_ge (p : UnifiedSpace H R) (b : ℕ) : stamp dep p b ≤ pre dep p b :=
  (le_add_of_nonneg_right (devCbJitter_nonneg _ _ dep none b (stamp dep p b))).trans
    (le_fifoMax (fun i => stamp dep p i + jitter dep p i) b)

private def bill (f : ℕ → UnifiedSpace H R → ℝ≥0∞) (T : Time) :=
  (B dep : ℝ≥0∞) * ∫⁻ p, ∑ b ∈ range (blocks dep T), f b p ∂unifiedMeasure

private structure Rated (f : ℕ → UnifiedSpace H R → ℝ≥0∞) (x : ℝ) : Prop where
  meas : ∀ b, Measurable (f b)
  nn : 0 ≤ x
  bound : longRun (bill dep f) ≤ ENNReal.ofReal x

omit [DecidableEq H] in
private theorem Rated.add {f g : ℕ → UnifiedSpace H R → ℝ≥0∞} {x y : ℝ}
    (a : Rated dep f x) (b : Rated dep g y) :
    Rated dep (fun i p => f i p + g i p) (x+y) := by
  refine ⟨fun i => (a.meas i).add (b.meas i), add_nonneg a.nn b.nn, ?_⟩
  have he : bill dep (fun i p => f i p + g i p) = fun t => bill dep f t + bill dep g t := by
    funext t
    have hm : Measurable fun p => ∑ i ∈ range (blocks dep t), f i p :=
      Finset.measurable_sum _ fun i _ => a.meas i
    unfold bill
    simp only [sum_add_distrib, lintegral_add_left hm, mul_add]
  rw [he, ENNReal.ofReal_add a.nn b.nn]
  exact (longRun_add_le _ _).trans (add_le_add a.bound b.bound)

private def spill (b : ℕ) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if stamp dep p b + gap dep < pre dep p b then 1 else 0

private theorem stamp_meas (b : ℕ) : Measurable fun p => stamp dep p b :=
  (unifiedWorld_measurableWorld dep).capture _

private theorem fourth (b : ℕ) :
    (∫⁻ p, ENNReal.ofReal (jitter dep p b ^ 4) ∂unifiedMeasure) ≤ ENNReal.ofReal fpDevCbJitterPow4Mean := by
  refine unified_devCbJitter_pow4_lintegral_le dep none b (stamp_meas dep b) ?_ ?_
  · intro m θ θ' ω he
    exact captureAt_clockDev_only dep ((b+1) * B dep-1)
      (p₁ := (θ,ω)) (p₂ := (θ',ω))
      (fun c hc => he c (by cases c <;> simp [isClockDevHyperCoord] at hc ⊢)) (fun _ _ => rfl)
  · intro θ ω ω' he
    exact captureAt_clockDev_only dep ((b+1) * B dep-1)
      (p₁ := (θ,ω)) (p₂ := (θ,ω')) (fun _ _ => rfl)
      (fun c hc => he c (by cases c <;> simp [isClockDevDynCoord] at hc ⊢))

private theorem spill_sum (p : UnifiedSpace H R) (n : ℕ) :
    (∑ b ∈ range n, spill dep b p) * ENNReal.ofReal (gap dep ^ 4) ≤
      ∑ b ∈ range n, ENNReal.ofReal (jitter dep p b ^ 4) := by
  have h := fifo_fourth (stamp dep p) (jitter dep p) (gap_pos dep) (stamp_step dep p)
    (fun b => devCbJitter_nonneg ..) n
  change (∑ b ∈ range n, if stamp dep p b + gap dep < pre dep p b then gap dep ^ 4 else 0) ≤ _ at h
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by split <;> positivity),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)] at h'
  rw [sum_mul]
  refine le_trans (sum_le_sum fun i _ => ?_) h'
  unfold spill
  split <;> simp

private theorem spill_rated : Rated dep (spill dep)
    (dep.rate * speed * (fpDevCbJitterPow4Mean / gap dep ^ 4)) := by
  have hm (b : ℕ) : Measurable (spill dep b) :=
    Measurable.ite (measurableSet_lt ((stamp_meas dep b).add_const _) (measurable_captureQueue dep b).1)
      measurable_const measurable_const
  have hj (b : ℕ) : Measurable fun p => ENNReal.ofReal (jitter dep p b ^ 4) :=
    ((measurable_captureQueue dep b).2.pow_const 4).ennreal_ofReal
  have hg := gap_pos dep
  have hv := fpDevCbJitterPow4Mean_nonneg
  have hr := dep.rate_pos
  have hinv := ENNReal.ofReal_pos.mpr (pow_pos hg 4)
  let v := ENNReal.ofReal (fpDevCbJitterPow4Mean / gap dep ^ 4)
  have h (T : Time) : bill dep (spill dep) T ≤ v * frames dep T := by
    let N := blocks dep T
    have hb : (∫⁻ p, ∑ b ∈ range N, spill dep b p ∂unifiedMeasure) ≤ (N : ℝ≥0∞) * v := by
      dsimp only [v]
      rw [ENNReal.ofReal_div_of_pos (by positivity), ← mul_div_assoc,
        ENNReal.le_div_iff_mul_le (Or.inl hinv.ne') (Or.inl ENNReal.ofReal_ne_top),
        ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      refine (lintegral_mono (fun p => spill_sum dep p N)).trans ?_
      rw [lintegral_finsetSum _ (fun i _ => hj i)]
      exact (sum_le_sum (fun b _ => fourth dep b)).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])
    refine (mul_le_mul_right hb (B dep : ℝ≥0∞)).trans ?_
    rw [← mul_assoc, ← Nat.cast_mul, mul_comm]
    exact mul_le_mul_right (Nat.cast_le.mpr (Nat.mul_div_le _ _)) _
  refine ⟨hm, by unfold speed; positivity, ?_⟩
  rw [mul_comm, ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ ((longRun_const_mul_le (show v ≠ ⊤ from ENNReal.ofReal_ne_top) _).trans
    (mul_le_mul_right (captureRate_le dep) _))
  exact limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right (h t) _)

private def half (T : Time) := blocks dep T / 2 + 1

omit [DecidableEq H] in
private theorem frame_bound (T : Time) (ht : 0 ≤ T) :
    (frames dep T : ℝ) ≤ dep.rate * speed * T + 1 :=
  (Nat.ceil_lt_add_one (by unfold speed; have := dep.rate_pos; positivity :
    0 ≤ dep.rate * speed * T)).le

omit [DecidableEq H] in
private theorem half_bound (T : Time) (ht : 0 ≤ T) :
    (half dep T : ℝ) ≤ dep.rate * speed * T + 2 := by
  have h : half dep T ≤ frames dep T + 1 :=
    Nat.add_le_add_right ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)) _
  have hc : (half dep T : ℝ) ≤ (frames dep T : ℝ) + 1 := by exact_mod_cast h
  linarith only [hc,frame_bound dep T ht]

private def sample (s : ℝ) (i : ℕ) (p : UnifiedSpace H R) (b : ℕ) :=
  clipped dep p (2*b+i) + s

private def initial (s : ℝ) :=
  speed * ((1 + 4*(B dep:ℝ)) / dep.rate) + gap dep + s

private theorem sample_hi {i : ℕ} (hi : i ≤ 1) (s : ℝ) (p : UnifiedSpace H R)
    {T : Time} (hT : 0 ≤ T) (k : ℕ) (hk : k ≤ half dep T) :
    sample dep s i p k ≤ Real.exp (2*maxClockLogRate) * T + initial dep s := by
  have hb : (2*k+i+1)*B dep ≤ frames dep T + 4*B dep := by
    have hn : 2*k+i+1 ≤ blocks dep T + 4 := by unfold half at hk; omega
    refine (Nat.mul_le_mul_right _ hn).trans ?_
    rw [Nat.add_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hc : ((2*k+i:ℕ):ℝ) + 1 = ((2*k+i+1:ℕ):ℝ) := by simp only [Nat.cast_add, Nat.cast_one]
  have hx : ((2*k+i+1:ℕ):ℝ)*B dep ≤ dep.rate * speed * T + 1 + 4*B dep := by
    have hy : ((2*k+i+1:ℕ):ℝ)*B dep ≤ (frames dep T : ℝ) + 4*B dep := by exact_mod_cast hb
    exact hy.trans (add_le_add (frame_bound dep T hT) le_rfl)
  have hr := dep.rate_pos
  have he : 0 ≤ speed := (Real.exp_pos _).le
  unfold sample clipped initial
  refine (add_le_add (min_le_right _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (stamp_bounds dep p _).2 le_rfl) le_rfl).trans ?_
  rw [hc]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hx hr.le) he) le_rfl) le_rfl).trans_eq ?_
  rw [two_mul, Real.exp_add]
  unfold speed
  field_simp
  ring

private theorem sample_step (s : ℝ) (i : ℕ) (p : UnifiedSpace H R) (b : ℕ) :
    sample dep s i p b + gap dep ≤ sample dep s i p (b+1) := by
  have h1 := stamp_step dep p (2*b+i)
  have h2 := stamp_step dep p (2*b+i+1)
  unfold sample clipped
  rw [show 2*(b+1)+i = 2*b+i+1+1 by omega]
  have h3 : stamp dep p (2*b+i+1+1) ≤ clipped dep p (2*b+i+1+1) :=
    le_min (pre_ge dep p _) (le_add_of_nonneg_right (gap_pos dep).le)
  unfold clipped at h3
  linarith only [h1,h2,h3,min_le_right (pre dep p (2*b+i)) (stamp dep p (2*b+i) + gap dep)]

private def busy (X : UnifiedSpace H R → Time → ℝ) (s : ℝ) (b : ℕ)
    (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if 0 < backlog (X p) (clipped dep p b + s) then 1 else 0

private theorem lane_bound (X : UnifiedSpace H R → Time → ℝ)
    (ht : ∀ p, Tame (X p)) (hm : ∀ p, Monotone (X p)) (hx : WorkMeasurable X)
    {s l j : ℝ} (hs : 0 ≤ s) (hl : 0 ≤ l) (hj : 0 ≤ j)
    (hinc : ∀ u v : Time, u ≤ v →
      (∫⁻ p, ENNReal.ofReal (X p v - X p u) ∂unifiedMeasure ≤ ENNReal.ofReal (l * (v-u))) ∧
      unifiedMeasure {p | X p u < X p v} ≤ ENNReal.ofReal (j * (v-u)))
    {i : ℕ} (hi : i ≤ 1) :
    longRun (fun T => ∫⁻ p, ∑ k ∈ range (half dep T), busy dep X s (2*k+i) p ∂unifiedMeasure)
      ≤ ENNReal.ofReal (Real.exp (2*maxClockLogRate) * (l / gap dep + 2*j)) := by
  have hr := dep.rate_pos
  have hg := gap_pos dep
  have hc : 0 ≤ initial dep s := by unfold initial speed; positivity
  have hlo (p : UnifiedSpace H R) : 0 ≤ sample dep s i p 0 :=
    add_nonneg ((stamp_bounds dep p _).1.trans
      (le_min (pre_ge dep p _) (le_add_of_nonneg_right hg.le))) hs
  have hhi (p : UnifiedSpace H R) : sample dep s i p 0 ≤ 0 + initial dep s := by
    simpa only [mul_zero] using sample_hi dep hi s p (T := 0) le_rfl 0 (Nat.zero_le _)
  have h := longRun_cox_busy_of_inc_jump (P := unifiedMeasure) ht hm
    (fun t => (measurable_pi_apply t).comp hx.path)
    (t := sample dep s i) (t0 := 0) hc hg (hx.busy measurable_const)
    hlo hhi (sample_step dep s i) (M := half dep)
    (c_M := dep.rate * speed) (C_M := 2) (α_hi := Real.exp (2*maxClockLogRate))
    (by unfold speed; positivity) (by norm_num) (Real.exp_pos _).le hc
    (half_bound dep) (fun T hT p => by rw [zero_add]; exact sample_hi dep hi s p hT _ le_rfl)
    hl hj hinc
  refine le_trans (le_of_eq ?_) h
  congr 1
  funext T
  refine lintegral_congr fun p => ?_
  simp only [busy, sample, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr! 3

private theorem interleave (n : ℕ) (f : ℕ → ℝ≥0∞) :
    ∑ i ∈ range n, f i ≤ (∑ k ∈ range (n/2+1), f (2*k+0)) +
      ∑ k ∈ range (n/2+1), f (2*k+1) := by
  have pair (m : ℕ) : ∑ i ∈ range (2*m), f i =
      (∑ k ∈ range m, f (2*k+0)) + ∑ k ∈ range m, f (2*k+1) := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ,sum_range_succ]
      simp only [Nat.add_zero]
      ac_rfl
  rw [← pair]
  exact sum_le_sum_of_subset (range_mono (by omega))

def queueRate (l j : ℝ) := 2 * (B dep:ℝ) * Real.exp (2*maxClockLogRate) *
    (l / gap dep + 2*j)

private theorem busy_rated (X : UnifiedSpace H R → Time → ℝ)
    (ht : ∀ p, Tame (X p)) (hm : ∀ p, Monotone (X p)) (hx : WorkMeasurable X)
    {s l j : ℝ} (hs : 0 ≤ s) (hl : 0 ≤ l) (hj : 0 ≤ j)
    (hinc : ∀ u v : Time, u ≤ v →
      (∫⁻ p, ENNReal.ofReal (X p v - X p u) ∂unifiedMeasure ≤ ENNReal.ofReal (l * (v-u))) ∧
      unifiedMeasure {p | X p u < X p v} ≤ ENNReal.ofReal (j * (v-u))) :
    Rated dep (busy dep X s) (queueRate dep l j) := by
  have hg := gap_pos dep
  have hb (b : ℕ) : Measurable (busy dep X s b) := by
    have hc : Measurable (fun p => clipped dep p b) :=
      (measurable_captureQueue dep b).1.min ((stamp_meas dep b).add_const _)
    exact Measurable.ite (measurableSet_lt measurable_const (hx.busy (hc.add_const s)))
      measurable_const measurable_const
  let lane (i : ℕ) (T : Time) := ∫⁻ p, ∑ k ∈ range (half dep T),
    busy dep X s (2*k+i) p ∂unifiedMeasure
  have h (T : Time) : bill dep (busy dep X s) T ≤ (B dep:ℝ≥0∞) * (lane 0 T + lane 1 T) := by
    have hm0 : Measurable fun p => ∑ k ∈ range (half dep T), busy dep X s (2*k+0) p :=
      Finset.measurable_sum _ fun k _ => hb _
    unfold bill lane
    rw [← lintegral_add_left hm0]
    exact mul_le_mul_right (lintegral_mono (fun p => interleave _ (fun b => busy dep X s b p))) _
  have hlane := fun (i : ℕ) (hi : i ≤ 1) => lane_bound dep X ht hm hx hs hl hj hinc hi
  refine ⟨hb,by unfold queueRate; positivity,?_⟩
  refine le_trans (limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right (h t) _)) ?_
  refine (longRun_const_mul_le (ENNReal.natCast_ne_top _) _).trans
    ((mul_le_mul_right ((longRun_add_le (lane 0) (lane 1)).trans
      (add_le_add (hlane 0 (by decide)) (hlane 1 le_rfl))) _).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  unfold queueRate
  ring

private def offset : ℝ := 1/2 * (1/10000)

variable (r : Fin R)
private abbrev hostQ (p : UnifiedSpace H R) :=
  hostPaused (extractHyper p.1) (extractDyn p.2) dep.sender
private abbrev linkQ (p : UnifiedSpace H R) :=
  linkPaused (extractHyper p.1) (extractDyn p.2) dep.sender (dep.host r)
private abbrev outageQ (p : UnifiedSpace H R) :=
  outage (extractHyper p.1) (extractDyn p.2) dep.sender (dep.host r)
private abbrev mediumQ (p : UnifiedSpace H R) :=
  mediumStorm (extractHyper p.1) (extractDyn p.2) dep.sender
private abbrev channelQ (p : UnifiedSpace H R) :=
  channelStorm (extractHyper p.1) (extractDyn p.2)

private def allowance (b : ℕ) (p : UnifiedSpace H R) :=
  busy dep (hostQ dep) 0 b p + busy dep (linkQ dep r) 0 b p +
    busy dep (outageQ dep r) 0 b p + busy dep (mediumQ dep) 0 b p +
    busy dep channelQ offset b p + spill dep b p

/-- Explicit per-remote disruption allowance in frames per second. -/
def perRemote :=
  let z := disruptionRates dep.rate (B dep)
  z.1 + z.2.1 + z.2.2

omit [DecidableEq H] in
theorem perRemote_eq :
    perRemote dep = queueRate dep load jumps +
      dep.rate * speed * (fpDevCbJitterPow4Mean / (gap dep)^4) := by
  unfold perRemote disruptionRates
  rw [disruptionMoments_real, maxClockLogRateK_eq]
  have h (n : ℤ) (d : ℕ) : (sQ n d : ℝ) = (n : ℝ) / (d : ℝ) := rfl
  have two : (sQ 2 1 : ℝ) = 2 := (h 2 1).trans (by norm_num)
  simp only [two]
  let scale := 2 * (B dep:ℝ) * Real.exp (2 * maxClockLogRate)
  change scale * (load / gap dep) + scale * (2*jumps) +
    dep.rate * speed * (fpDevCbJitterPow4Mean / (gap dep * gap dep * (gap dep * gap dep))) = _
  rw [← mul_add, show gap dep * gap dep * (gap dep * gap dep) = (gap dep)^4 by ring]
  rfl

private theorem allowance_rated : Rated dep (allowance dep r) (perRemote dep) := by
  have h := busy_rated dep (hostQ dep) (fun _ => switchedCox_tame ..)
    (fun _ => switchedCox_monotone ..) (workMeasurable_hostPaused dep.sender)
    (s := 0) le_rfl fpHostPausedLoad_nonneg fpHostPausedRate_nonneg
    (fun _ _ => unified_hostPaused_inc_and_jump_le dep.sender)
  have l := busy_rated dep (linkQ dep r) (fun _ => switchedCox_tame ..)
    (fun _ => switchedCox_monotone ..) (workMeasurable_linkPaused dep.sender (dep.host r))
    (s := 0) le_rfl fpLinkPausedLoad_nonneg fpLinkPausedRate_nonneg
    (fun _ _ => unified_linkPaused_inc_and_jump_le dep.sender (dep.host r))
  have o := busy_rated dep (outageQ dep r) (fun _ => switchedCox_tame ..)
    (fun _ => switchedCox_monotone ..) (workMeasurable_outage dep.sender (dep.host r))
    (s := 0) le_rfl fpOutageLoad_nonneg fpOutageRate_nonneg
    (fun _ _ => unified_outage_inc_and_jump_le dep.sender (dep.host r))
  have m := busy_rated dep (mediumQ dep) (fun _ => switchedCox_tame ..)
    (fun _ => switchedCox_monotone ..) (workMeasurable_mediumStorm dep.sender)
    (s := 0) le_rfl fpMediumStormLoad_nonneg fpMediumStormRate_nonneg
    (fun _ _ => unified_mediumStorm_inc_and_jump_le dep.sender)
  have c := busy_rated dep channelQ (fun _ => switchedCox_tame ..)
    (fun _ => switchedCox_monotone ..) workMeasurable_channelStorm
    (s := offset) (by unfold offset; positivity) fpChannelStormLoad_nonneg fpChannelStormRate_nonneg
    (fun _ _ => unified_channelStorm_inc_and_jump_le)
  rw [perRemote_eq]
  have hsum := Rated.add dep (Rated.add dep (Rated.add dep (Rated.add dep h l) o) m) c
  refine Rated.add dep ?_ (spill_rated dep)
  convert hsum using 1
  unfold queueRate load jumps
  ring

private theorem disruption_unit (p : UnifiedSpace H R) (b : ℕ) :
    ENNReal.ofReal (packet dep r b p).disruption ≤ 1 := by
  let x := packet dep r b p
  obtain ⟨hm,hd⟩ : x.mac ∈ Set.Icc (0:ℝ) 1 ∧ x.drop ∈ Set.Icc (0:ℝ) 1 :=
    inputs_valid dep p dep.sender (dep.host r) _
  have hq : 0 ≤ x.quietMac := pow_nonneg
    (mul_nonneg (show (0:ℝ) ≤ 3/5 by norm_num) (sigmoid_pos _).le) 5
  have hquiet : 0 ≤ x.quietMac + (1-x.quietMac)*x.drop := by
    linarith only [hd.1,mul_nonneg hq (sub_nonneg.mpr hd.2)]
  have hr : x.risk ≤ 1 := by
    unfold LossInputs.risk
    split
    · exact le_rfl
    change x.mac + (1-x.mac)*x.drop ≤ 1
    linarith only [mul_le_mul_of_nonneg_left hd.2 (sub_nonneg.mpr hm.2)]
  apply ENNReal.ofReal_le_one.mpr
  change max 0 (x.risk - (x.quietMac + (1-x.quietMac)*x.drop)) ≤ 1
  exact max_le zero_le_one ((sub_le_self _ hquiet).trans hr)

private theorem quiet (p : UnifiedSpace H R) (b : ℕ)
    (hh : backlog (hostQ dep p) (pre dep p b) = 0)
    (hl : backlog (linkQ dep r p) (pre dep p b) = 0)
    (ho : backlog (outageQ dep r p) (pre dep p b) = 0)
    (hm : backlog (mediumQ dep p) (pre dep p b) = 0)
    (hc : backlog (channelQ p) (pre dep p b + offset) = 0) :
    (packet dep r b p).disruption = 0 := by
  let θ := extractHyper p.1
  let ω := extractDyn p.2
  let u := pre dep p b
  have ha : (unifiedWorld dep p).source.handed b = u := by
    change u + backlog (hostQ dep p) u = u
    rw [hh,add_zero]
  have hv : leaves θ ω dep.sender u = u := by unfold leaves; rw [hh,add_zero]
  have he : released θ ω dep.sender (dep.host r) u = u := by unfold released; rw [hv,hl,add_zero]
  have ht : channelTime θ ω dep dep.sender u = u + offset := by
    unfold channelTime
    rw [hv]
    simp [baseSplit,baseRtt,offset]
  let x := packet dep r b p
  have hr : x.risk = x.quietMac + (1-x.quietMac)*x.drop := by
    dsimp only [x,packet,lossInputsAt]
    rw [ha]
    dsimp only [θ,ω,u] at hv he ht
    dsimp only [outageQ, mediumQ, channelQ] at ho hm hc
    dsimp only [u]
    simp only [hv,he,ht,ho,hm,hc,LossInputs.risk,lt_self_iff_false,decide_false,
      false_or,false_and,Bool.false_or,Bool.false_eq_true,ite_false]
    rfl
  change max 0 (x.risk - (x.quietMac + (1-x.quietMac)*x.drop)) = 0
  rw [hr, sub_self, max_self]

private theorem parts (a b c d e f : ℝ≥0∞) :
    let u := a+b+c+d+e+f
    a ≤ u ∧ b ≤ u ∧ c ≤ u ∧ d ≤ u ∧ e ≤ u ∧ f ≤ u := by
  intro u
  have h5 : a+b+c+d+e ≤ u := le_self_add
  have h4 : a+b+c+d ≤ u := le_self_add.trans h5
  have h3 : a+b+c ≤ u := le_self_add.trans h4
  have h2 : a+b ≤ u := le_self_add.trans h3
  exact ⟨le_self_add.trans h2, le_add_self.trans h2, le_add_self.trans h3,
    le_add_self.trans h4,le_add_self.trans h5,le_add_self⟩

private theorem packet_le (p : UnifiedSpace H R) (b : ℕ) :
    ENNReal.ofReal (packet dep r b p).disruption ≤ allowance dep r b p := by
  by_cases hu : 1 ≤ allowance dep r b p
  · exact (disruption_unit dep r p b).trans hu
  have hs : ¬ stamp dep p b + gap dep < pre dep p b := by
    intro h
    exact hu (le_trans (show 1 ≤ spill dep b p by simp [spill,h]) le_add_self)
  have he : clipped dep p b = pre dep p b := min_eq_left (le_of_not_gt hs)
  have clear (X : UnifiedSpace H R → Time → ℝ) (s : ℝ)
      (ht : Tame (X p)) (hm : Monotone (X p)) (hle : busy dep X s b p ≤ allowance dep r b p) :
      backlog (X p) (pre dep p b + s) = 0 := by
    have hn := (GenerativeWorld.isBacklog_backlog ht hm (pre dep p b + s)).nonneg
    refine le_antisymm (le_of_not_gt fun h => ?_) hn
    exact hu ((show 1 ≤ busy dep X s b p by simp [busy,he,h]).trans hle)
  have c0 (X : UnifiedSpace H R → Time → ℝ) (ht : Tame (X p)) (hm : Monotone (X p))
      (hle : busy dep X 0 b p ≤ allowance dep r b p) :
      backlog (X p) (pre dep p b) = 0 := by simpa only [add_zero] using clear X 0 ht hm hle
  obtain ⟨h,l,o,m,c,_⟩ := parts (busy dep (hostQ dep) 0 b p) (busy dep (linkQ dep r) 0 b p)
    (busy dep (outageQ dep r) 0 b p) (busy dep (mediumQ dep) 0 b p)
    (busy dep channelQ offset b p) (spill dep b p)
  have hz := quiet dep r p b
    (c0 (hostQ dep) (switchedCox_tame ..) (switchedCox_monotone ..) h)
    (c0 (linkQ dep r) (switchedCox_tame ..) (switchedCox_monotone ..) l)
    (c0 (outageQ dep r) (switchedCox_tame ..) (switchedCox_monotone ..) o)
    (c0 (mediumQ dep) (switchedCox_tame ..) (switchedCox_monotone ..) m)
    (clear channelQ offset (switchedCox_tame ..) (switchedCox_monotone ..) c)
  rw [hz, ENNReal.ofReal_zero]
  exact zero_le

variable [Fintype H] (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

private theorem speaker_rate :
    (longRun fun T => ∫⁻ p, disruptionFrames dep la c hk r T p ∂unifiedMeasure) ≤
      if dep.host r = dep.sender then 0 else ENNReal.ofReal (perRemote dep) := by
  split
  · rename_i h
    simp [disruptionFrames,disruptionAt,h,longRun]
  refine le_trans ?_ (allowance_rated dep r).bound
  have hb : (AlgConfig.ofDeployment dep).capBlock = B dep := Nat.max_eq_right (dep.devBlockSize_pos none)
  have he (T : Time) : (∫⁻ p, disruptionFrames dep la c hk r T p ∂unifiedMeasure) ≤
      bill dep (allowance dep r) T := by
    unfold bill
    rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
    refine lintegral_mono fun p => ?_
    have h := handoverFrames_le dep T p
    rw [hb, handoversBefore, card_range, mul_comm] at h
    have hsub : handoversBefore dep p T ⊆ range (blocks dep T) :=
      range_mono ((Nat.le_div_iff_mul_le (dep.devBlockSize_pos none)).mpr h)
    unfold disruptionFrames
    rw [hb]
    apply mul_le_mul_right
    refine le_trans (sum_le_sum fun b _ => ?_) (sum_le_sum_of_subset hsub)
    unfold disruptionAt
    split_ifs <;> first | exact zero_le | exact packet_le dep r p b
  exact limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right (he t) _)

end Queue

variable {H : Type} {R : ℕ} [DecidableEq H] (dep : Deployment H R)

/-- Per-speaker upper allowance from explicit moments. Local speakers
have no network exposure. -/
def disruptionCap : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, if dep.host r = dep.sender then 0 else ENNReal.ofReal (Queue.perRemote dep)

/-- A second, fully numerical option for pricing the cutoff error. -/
def analyticCap : ℝ≥0∞ :=
  let C := ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate)
  min C (backgroundShare dep * C + disruptionCap dep)

variable [Fintype H] (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

theorem disruption_le : longRun (disruption dep la c hk) ≤ disruptionCap dep := by
  by_cases hr : R = 0
  · subst R
    simp [disruption, longRun]
  let f (r : Fin R) (T : Time) := ∫⁻ p, disruptionFrames dep la c hk r T p ∂unifiedMeasure
  have h (s : Finset (Fin R)) : (longRun fun T => ∑ r ∈ s, f r T) ≤
      ∑ r ∈ s, if dep.host r = dep.sender then 0 else ENNReal.ofReal (Queue.perRemote dep) := by
    induction s using Finset.induction_on with
    | empty => simp [longRun]
    | @insert a s ha ih =>
      simp only [sum_insert ha]
      exact (longRun_add_le _ _).trans (add_le_add (Queue.speaker_rate dep a la c hk) ih)
  exact (longRun_const_mul_le (ENNReal.inv_ne_top.mpr (by exact_mod_cast hr :
    (R:ℝ≥0∞) ≠ 0)) _).trans (mul_le_mul_right (h univ) _)

theorem rateCap_le_analytic : rateCap dep la c hk ≤ analyticCap dep :=
  min_le_min le_rfl (add_le_add le_rfl (disruption_le dep la c hk))

end Unisono.Solutions.Tight.Exposure
