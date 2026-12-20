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
A busy clipped callback requires backlog at capture or new work before
the next capture. The capture clock pays the workload charge once.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Exposure
open MeasureTheory Finset Filter Topology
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

omit [DecidableEq H] in
private theorem frame_bound (T : Time) (ht : 0 ≤ T) :
    (frames dep T : ℝ) ≤ dep.rate * speed * T + 1 :=
  (Nat.ceil_lt_add_one (by unfold speed; have := dep.rate_pos; positivity :
    0 ≤ dep.rate * speed * T)).le

omit [DecidableEq H] in
private theorem blocks_bound (T : Time) (ht : 0 ≤ T) :
    (blocks dep T : ℝ) ≤ dep.rate * speed * T + 1 :=
  (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans (frame_bound dep T ht)

private def sample (s : ℝ) (p : UnifiedSpace H R) (b : ℕ) :=
  stamp dep p b + s

private def initial (s : ℝ) :=
  speed * ((1 + (B dep:ℝ)) / dep.rate) + s

private theorem sample_hi (s : ℝ) (p : UnifiedSpace H R)
    {T : Time} (hT : 0 ≤ T) (k : ℕ) (hk : k ≤ blocks dep T) :
    sample dep s p k ≤ Real.exp (2*maxClockLogRate) * T + initial dep s := by
  have hb : k * B dep ≤ frames dep T :=
    (Nat.mul_le_mul_right _ hk).trans (Nat.div_mul_le_self _ _)
  have hx : ((k:ℝ)+1)*B dep ≤ dep.rate * speed * T + 1 + B dep := by
    rw [add_mul, one_mul]
    have hy : (k:ℝ)*B dep ≤ (frames dep T : ℝ) := by exact_mod_cast hb
    exact add_le_add (hy.trans (frame_bound dep T hT)) le_rfl
  have hr := dep.rate_pos
  have he : 0 ≤ speed := (Real.exp_pos _).le
  refine (add_le_add (stamp_bounds dep p k).2 (le_refl s)).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hx hr.le) he) (le_refl s)).trans_eq ?_
  unfold initial speed
  rw [two_mul, Real.exp_add]
  field_simp
  ring

private theorem sample_step (s : ℝ) (p : UnifiedSpace H R) (b : ℕ) :
    sample dep s p b + gap dep ≤ sample dep s p (b+1) := by
  unfold sample
  rw [add_right_comm]
  exact add_le_add (stamp_step dep p b) le_rfl

private def busy (X : UnifiedSpace H R → Time → ℝ) (s : ℝ) (b : ℕ)
    (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if 0 < backlog (X p) (clipped dep p b + s) then 1 else 0

private def atCapture (X : UnifiedSpace H R → Time → ℝ) (s : ℝ) (T : Time) :=
  ∫⁻ p, (((range (blocks dep T)).filter fun b =>
    0 < backlog (X p) (sample dep s p b)).card : ℝ≥0∞) ∂unifiedMeasure

private def jumpsAt (X : UnifiedSpace H R → Time → ℝ) (s : ℝ) (T : Time) :=
  ∫⁻ p, (((range (blocks dep T)).filter fun b =>
    X p (sample dep s p b) < X p (sample dep s p (b+1))).card : ℝ≥0∞) ∂unifiedMeasure

/-- Disjoint index intervals with strict net growth each contain a
distinct grid increment. Equal rounded endpoints are harmless. -/
private theorem count_grid (Y : ℕ → ℝ) (g : ℕ → ℕ) (hg : Monotone g) {M N : ℕ}
    (hN : g M ≤ N) (S : Finset ℕ) (hs : S ⊆ range M)
    (h : ∀ b ∈ S, Y (g b) < Y (g (b+1))) :
    S.card ≤ ((range N).filter fun k => Y k < Y (k+1)).card := by
  have step (b : ℕ) (hb : b ∈ S) :
      ∃ k, g b ≤ k ∧ k < g (b+1) ∧ Y k < Y (k+1) := by
    by_contra! hn
    have aux (k : ℕ) (lo : g b ≤ k) (hi : k ≤ g (b+1)) : Y k ≤ Y (g b) := by
      induction k, lo using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih => exact (hn k hk hi).trans (ih (Nat.le_of_succ_le hi))
    exact (h b hb).not_ge (aux _ (hg (Nat.le_succ b)) le_rfl)
  choose! f hf using step
  have ordered {b c : ℕ} (hb : b ∈ S) (hc : c ∈ S) (lt : b < c) : f b < f c :=
    (hf b hb).2.1.trans_le ((hg (show b+1 ≤ c from lt)).trans (hf c hc).1)
  refine card_le_card_of_injOn f (fun b hb => ?_) fun b hb c hc he => ?_
  · have hlim : b+1 ≤ M := mem_range.mp (hs hb)
    exact mem_filter.mpr ⟨mem_range.mpr ((hf b hb).2.1.trans_le
      ((hg hlim).trans hN)), (hf b hb).2.2⟩
  · exact le_antisymm (le_of_not_gt fun h => (ordered hc hb h).ne he.symm)
      (le_of_not_gt fun h => (ordered hb hc h).ne he)

private def mesh (u : ℝ) (n : ℕ) := u / ((n+1 : ℕ) : ℝ)
private def slot (u : ℝ) (n : ℕ) (x : ℝ) := ⌈x / mesh u n⌉₊
private def tick (u : ℝ) (n k : ℕ) := (k : ℝ) * mesh u n

private theorem mesh_pos {u : ℝ} (hu : 0 < u) (n : ℕ) : 0 < mesh u n := by
  unfold mesh
  positivity

private theorem tick_ge {u : ℝ} (hu : 0 < u) (x : ℝ) (n : ℕ) :
    x ≤ tick u n (slot u n x) :=
  (div_le_iff₀ (mesh_pos hu n)).mp (Nat.le_ceil _)

private theorem tick_limit {u x : ℝ} (hu : 0 < u) (hx : 0 ≤ x) :
    Tendsto (fun n => tick u n (slot u n x)) atTop (𝓝[Set.Ici x] x) := by
  have hm : Tendsto (mesh u) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat u).comp (tendsto_add_atTop_nat 1)
  have hi : Tendsto (fun n => x + mesh u n) atTop (𝓝 x) := by
    simpa only [add_zero] using hm.const_add x
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hi (tick_ge hu x) ?_, Eventually.of_forall (tick_ge hu x)⟩
  intro n
  have hp := mesh_pos hu n
  have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hx hp.le)) hp
  rw [add_mul, div_mul_cancel₀ _ hp.ne', one_mul] at h
  exact h.le

/-- A finite family of strict increases survives all sufficiently fine
right roundings. The required precision can depend on the whole path. -/
private theorem jumps_eventually (X : ℝ → ℝ) (hm : Monotone X)
    (hr : ∀ x, ContinuousWithinAt X (Set.Ici x) x)
    (t : ℕ → ℝ) (ht : Monotone t) (h0 : 0 ≤ t 0) {u : ℝ} (hu : 0 < u)
    {M : ℕ} (hM : t M ≤ u) :
    ∀ᶠ n in atTop, ((range M).filter fun b => X (t b) < X (t (b+1))).card ≤
      ((range (n+1)).filter fun k => X (tick u n k) < X (tick u n (k+1))).card := by
  let S := (range M).filter fun b => X (t b) < X (t (b+1))
  have hev : ∀ᶠ n in atTop, ∀ b ∈ S,
      X (tick u n (slot u n (t b))) < X (tick u n (slot u n (t (b+1)))) := by
    refine (eventually_all_finset S).mpr fun b hb => ?_
    have h := (hr (t b)).tendsto.comp (tick_limit hu (h0.trans (ht (Nat.zero_le b))))
    filter_upwards [h.eventually (Iio_mem_nhds (mem_filter.mp hb).2)] with n hn
    exact lt_of_lt_of_le hn (hm (tick_ge hu _ n))
  filter_upwards [hev] with n hn
  have hg : Monotone (fun b => slot u n (t b)) := fun _ _ h =>
    Nat.ceil_mono (div_le_div_of_nonneg_right (ht h) (mesh_pos hu n).le)
  refine count_grid (fun k => X (tick u n k)) _ hg ?_ S (filter_subset _ _) hn
  apply Nat.ceil_le.mpr
  rw [div_le_iff₀ (mesh_pos hu n), mesh, mul_div_cancel₀ _ (by positivity : ((n+1:ℕ) : ℝ) ≠ 0)]
  exact hM

/-- Integrate on deterministic grids first. Fatou permits each path
to need a different resolution, with no independence of clock and work. -/
private theorem jump_grid (X : UnifiedSpace H R → Time → ℝ)
    (hm : ∀ p, Monotone (X p)) (hx : WorkMeasurable X)
    {s j : ℝ} (hs : 0 ≤ s)
    (hinc : ∀ u v : Time, u ≤ v →
      unifiedMeasure {p | X p u < X p v} ≤ ENNReal.ofReal (j * (v-u)))
    (T : Time) {u : ℝ} (hu : 0 < u)
    (hk : ∀ p, sample dep s p (blocks dep T) ≤ u) :
    jumpsAt dep X s T ≤ ENNReal.ofReal (j * u) := by
  let event := fun n k : ℕ => {p | X p (tick u n k) < X p (tick u n (k+1))}
  let fee := fun n k : ℕ => (event n k).indicator (fun _ => (1 : ℝ≥0∞))
  let count := fun n p => ∑ k ∈ range (n+1), fee n k p
  have hmeas (t : Time) : Measurable fun p => X p t := (measurable_pi_apply t).comp hx.path
  have hset (n k : ℕ) : MeasurableSet (event n k) := measurableSet_lt (hmeas _) (hmeas _)
  have hfee (n k : ℕ) : Measurable (fee n k) := measurable_const.indicator (hset n k)
  have hc (n : ℕ) : Measurable (count n) := Finset.measurable_sum _ fun k _ => hfee n k
  have hint (n : ℕ) : (∫⁻ p, count n p ∂unifiedMeasure) ≤ ENNReal.ofReal (j*u) := by
    have hterm (k : ℕ) : (∫⁻ p, fee n k p ∂unifiedMeasure) ≤ ENNReal.ofReal (j * mesh u n) := by
      unfold fee
      rw [lintegral_indicator_const (hset n k), one_mul]
      have he : tick u n (k+1) - tick u n k = mesh u n := by unfold tick; push_cast; ring
      have hle := sub_nonneg.mp ((mesh_pos hu n).le.trans he.ge)
      exact (hinc _ _ hle).trans_eq (by rw [he])
    unfold count
    rw [lintegral_finsetSum _ (fun k _ => hfee n k)]
    refine (sum_le_sum fun k _ => hterm k).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_left_comm, mesh,
      mul_div_cancel₀ _ (by positivity : ((n+1:ℕ) : ℝ) ≠ 0)]
  refine le_trans ?_ ((lintegral_liminf_le (u := atTop) hc).trans
    (liminf_le_of_le (by isBoundedDefault) fun _ h => let ⟨n,hn⟩ := h.exists; hn.trans (hint n)))
  refine lintegral_mono fun p => le_liminf_of_le (by isBoundedDefault) ?_
  have hm' : Monotone (sample dep s p) := monotone_nat_of_le_succ fun b =>
    (le_add_of_nonneg_right (gap_pos dep).le).trans (sample_step dep s p b)
  filter_upwards [jumps_eventually _ (hm p) (hx.right p) _ hm'
    (add_nonneg (stamp_bounds dep p 0).1 hs) hu (hk p)] with n hn
  have he : count n p = (((range (n+1)).filter fun k =>
      X p (tick u n k) < X p (tick u n (k+1))).card : ℝ≥0∞) := by
    simp only [count,fee,Set.indicator,event,Set.mem_ofPred_eq,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [he]
  exact Nat.cast_le.mpr hn

private theorem jump_bound (X : UnifiedSpace H R → Time → ℝ)
    (hm : ∀ p, Monotone (X p)) (hx : WorkMeasurable X)
    {s j : ℝ} (hs : 0 ≤ s)
    (hinc : ∀ u v : Time, u ≤ v →
      unifiedMeasure {p | X p u < X p v} ≤ ENNReal.ofReal (j * (v-u))) :
    longRun (jumpsAt dep X s) ≤ ENNReal.ofReal (Real.exp (2*maxClockLogRate) * j) := by
  have hr := dep.rate_pos
  let a := Real.exp (2*maxClockLogRate)
  have ha : 0 < a := Real.exp_pos _
  have hi : 0 ≤ initial dep s := by unfold initial speed; positivity
  refine le_trans ?_ (longRun_ofReal_linear_add_const_le (a*j) (j * initial dep s))
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  refine ENNReal.div_le_div_right (le_trans (jump_grid dep X hm hx hs hinc T
    (show 0 < a*T + initial dep s by positivity) (fun p => sample_hi dep s p hT.le _ le_rfl)) ?_) _
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

private def opening (X : UnifiedSpace H R → Time → ℝ) (s : ℝ) (p : UnifiedSpace H R) :=
  ENNReal.ofReal (backlog (X p) (sample dep s p 0) / gap dep)

private def transient (X : UnifiedSpace H R → Time → ℝ) (s : ℝ) (T : Time) :=
  ∫⁻ p, min (ENNReal.ofReal ((dep.rate * speed + 1)*T)) (opening dep X s p) ∂unifiedMeasure

private theorem opening_meas (X : UnifiedSpace H R → Time → ℝ) (hx : WorkMeasurable X) (s : ℝ) :
    Measurable (opening dep X s) :=
  ((hx.busy ((stamp_meas dep 0).add_const s)).div_const _).ennreal_ofReal

/-- Use the actual jump count in the discrete backlog inequality. Only
the work term is enlarged to the full deterministic time interval. -/
private theorem capture_prefix (X : UnifiedSpace H R → Time → ℝ)
    (ht : ∀ p, Tame (X p)) (hm : ∀ p, Monotone (X p)) (hx : WorkMeasurable X)
    {s l : ℝ} (hs : 0 ≤ s) (hl : 0 ≤ l)
    (hinc : ∀ u : Time, 0 ≤ u →
      (∫⁻ p, ENNReal.ofReal (X p u - X p 0) ∂unifiedMeasure) ≤ ENNReal.ofReal (l * u))
    (T : Time) (hT : 1 ≤ T) :
    atCapture dep X s T ≤ transient dep X s T +
      ENNReal.ofReal (l * (Real.exp (2*maxClockLogRate) * T + initial dep s) / gap dep + 1) +
      jumpsAt dep X s T := by
  let u := Real.exp (2*maxClockLogRate) * T + initial dep s
  let c := dep.rate * speed + 1
  have hr := dep.rate_pos
  have hg := gap_pos dep
  have ht0 : 0 ≤ T := zero_le_one.trans hT
  have hu : 0 ≤ u := by unfold u initial speed; positivity
  let f := fun p => min (ENNReal.ofReal (c*T)) (opening dep X s p)
  let w := fun p => ENNReal.ofReal ((gap dep)⁻¹) * ENNReal.ofReal (X p u - X p 0)
  let j := fun p => (((range (blocks dep T)).filter fun b =>
    X p (sample dep s p b) < X p (sample dep s p (b+1))).card : ℝ≥0∞)
  have mf : Measurable f := measurable_const.min (opening_meas dep X hx s)
  have mx (v : Time) : Measurable fun p => X p v := (measurable_pi_apply v).comp hx.path
  have mw : Measurable w := measurable_const.mul ((mx u).sub (mx 0)).ennreal_ofReal
  have hc : (blocks dep T : ℝ) ≤ c*T := by
    unfold c
    rw [add_mul, one_mul]
    exact (blocks_bound dep T ht0).trans (add_le_add le_rfl hT)
  have hp : atCapture dep X s T ≤ ∫⁻ p, f p + w p + 1 + j p ∂unifiedMeasure := by
    refine lintegral_mono fun p => ?_
    have hlo : 0 ≤ sample dep s p 0 := add_nonneg (stamp_bounds dep p 0).1 hs
    have hhi : sample dep s p (blocks dep T) ≤ u := sample_hi dep s p ht0 _ le_rfl
    have h := (discrete_backlog_pos_card_le (ht p) (hm p) hg (sample_step dep s p)
      (blocks dep T)).trans (add_le_add (add_le_add (add_le_add (min_le_min hc le_rfl)
        (div_le_div_of_nonneg_right (sub_le_sub (hm p hhi) (hm p hlo)) hg.le)) le_rfl) le_rfl)
    rw [← ENNReal.ofReal_natCast]
    refine (ENNReal.ofReal_le_ofReal h).trans (ENNReal.ofReal_add_le.trans (add_le_add
      (ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans_eq ?_) ?_)) ?_))
    · rw [ENNReal.ofReal_min, div_eq_inv_mul (X p u - _),
        ENNReal.ofReal_mul (inv_nonneg.mpr hg.le)]
      rfl
    · exact ENNReal.ofReal_one.le
    · exact (ENNReal.ofReal_natCast _).le
  have mfw : Measurable (fun p => f p + w p) := mf.add mw
  have mf1 : Measurable (fun p => f p + w p + 1) := mfw.add measurable_const
  rw [lintegral_add_left mf1, lintegral_add_left mfw,
    lintegral_add_left mf, lintegral_const, measure_univ, mul_one] at hp
  have hw : (∫⁻ p, w p ∂unifiedMeasure) ≤ ENNReal.ofReal (l*u / gap dep) := by
    unfold w
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, div_eq_inv_mul,
      ENNReal.ofReal_mul (inv_nonneg.mpr hg.le)]
    exact mul_le_mul_right (hinc u hu) _
  rw [ENNReal.ofReal_add (show 0 ≤ l * u / gap dep by positivity) zero_le_one,
    ENNReal.ofReal_one, ← add_assoc]
  exact hp.trans (add_le_add (add_le_add (add_le_add le_rfl hw) le_rfl) le_rfl)

private theorem capture_bound (X : UnifiedSpace H R → Time → ℝ)
    (ht : ∀ p, Tame (X p)) (hm : ∀ p, Monotone (X p)) (hx : WorkMeasurable X)
    {s l j : ℝ} (hs : 0 ≤ s) (hl : 0 ≤ l) (hj0 : 0 ≤ j)
    (hinc : ∀ u : Time, 0 ≤ u →
      (∫⁻ p, ENNReal.ofReal (X p u - X p 0) ∂unifiedMeasure) ≤ ENNReal.ofReal (l * u))
    (hj : longRun (jumpsAt dep X s) ≤ ENNReal.ofReal (Real.exp (2*maxClockLogRate) * j)) :
    longRun (atCapture dep X s) ≤ ENNReal.ofReal (Real.exp (2*maxClockLogRate) * (l / gap dep + j)) := by
  let a := Real.exp (2*maxClockLogRate)
  let work := fun T => ENNReal.ofReal (l * (a * T + initial dep s) / gap dep + 1)
  have hc : longRun (transient dep X s) = 0 := by
    have hr := dep.rate_pos
    exact longRun_min_linear_finite_eq_zero (P := unifiedMeasure)
      (opening_meas dep X hx s) (fun _ => ENNReal.ofReal_ne_top) (by unfold speed; positivity)
  have hw : longRun work ≤ ENNReal.ofReal (a * (l / gap dep)) := by
    have he : work = fun T => ENNReal.ofReal (a * (l / gap dep) * T + (l * initial dep s / gap dep + 1)) := by
      funext T; unfold work; congr 1; ring
    rw [he]
    exact longRun_ofReal_linear_add_const_le _ _
  refine le_trans ?_ ((longRun_add_le (fun t => transient dep X s t + work t)
    (jumpsAt dep X s)).trans ((add_le_add
      ((longRun_add_le _ _).trans (add_le_add hc.le hw)) hj).trans_eq ?_))
  · refine limsup_le_limsup ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    exact ENNReal.div_le_div_right (capture_prefix dep X ht hm hx hs hl hinc T hT) _
  · have := gap_pos dep
    rw [zero_add, mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]

/-- A busy callback no later than the next capture needs either backlog
at this capture or a new increment before the next one. No independence
between the callback and the queue is required. -/
private theorem busy_le (X : UnifiedSpace H R → Time → ℝ)
    (ht : ∀ p, Tame (X p)) (hm : ∀ p, Monotone (X p)) (hx : WorkMeasurable X)
    (s : ℝ) (T : Time) :
    bill dep (busy dep X s) T ≤ (B dep : ℝ≥0∞) * (atCapture dep X s T + jumpsAt dep X s T) := by
  let t := sample dep s
  let f := fun p b => if 0 < backlog (X p) (t p b) then (1:ℝ≥0∞) else 0
  let g := fun p b => if X p (t p b) < X p (t p (b+1)) then (1:ℝ≥0∞) else 0
  have hf : Measurable fun p => ∑ b ∈ range (blocks dep T), f p b :=
    Finset.measurable_sum _ fun b _ => Measurable.ite
      (measurableSet_lt measurable_const (hx.busy ((stamp_meas dep b).add_const s)))
      measurable_const measurable_const
  have he (p : UnifiedSpace H R) (b : ℕ) : busy dep X s b p ≤ f p b + g p b := by
    unfold busy f g
    split
    case isFalse => exact zero_le
    next h =>
      by_cases h₁ : 0 < backlog (X p) (t p b)
      · rw [ite_eq_left h₁]; exact le_self_add
      by_cases h₂ : X p (t p b) < X p (t p (b+1))
      · rw [ite_eq_left h₂]; exact le_add_self
      have hlo : t p b ≤ clipped dep p b + s := add_le_add
        (le_min (pre_ge dep p b) (le_add_of_nonneg_right (gap_pos dep).le)) le_rfl
      have hhi : clipped dep p b + s ≤ t p (b+1) :=
        add_le_add ((min_le_right _ _).trans (stamp_step dep p b)) le_rfl
      have hi := (hm p hhi).trans (not_lt.mp h₂)
      have hx' := backlog_step_le (ht p) (hm p) hlo
      rw [max_eq_left (sub_nonpos.mpr ((not_lt.mp h₁).trans (sub_nonneg.mpr hlo)))] at hx'
      exact (h.not_ge (hx'.trans (by rw [zero_add]; exact sub_nonpos.mpr hi))).elim
  have h : (∫⁻ p, ∑ b ∈ range (blocks dep T), busy dep X s b p ∂unifiedMeasure) ≤
      (∫⁻ p, ∑ b ∈ range (blocks dep T), f p b ∂unifiedMeasure) +
      ∫⁻ p, ∑ b ∈ range (blocks dep T), g p b ∂unifiedMeasure := by
    rw [← lintegral_add_left hf]
    refine lintegral_mono fun p => ?_
    rw [← sum_add_distrib]
    exact sum_le_sum fun b _ => he p b
  refine mul_le_mul_right (h.trans_eq ?_) _
  simp only [f,g,t,atCapture,jumpsAt,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

/-- The capture clock pays once for work. Both the initial busy count
and the additional increments use a single charge per change. -/
def queueRate (l j : ℝ) := (B dep:ℝ) * Real.exp (2*maxClockLogRate) *
    (l / gap dep + 2*j)

private theorem busy_rated (X : UnifiedSpace H R → Time → ℝ)
    (ht : ∀ p, Tame (X p)) (hm : ∀ p, Monotone (X p)) (hx : WorkMeasurable X)
    {s l j : ℝ} (hs : 0 ≤ s) (hl : 0 ≤ l) (hj : 0 ≤ j)
    (hinc : ∀ u v : Time, u ≤ v →
      (∫⁻ p, ENNReal.ofReal (X p v - X p u) ∂unifiedMeasure ≤ ENNReal.ofReal (l * (v-u))) ∧
      unifiedMeasure {p | X p u < X p v} ≤ ENNReal.ofReal (j * (v-u))) :
    Rated dep (busy dep X s) (queueRate dep l j) := by
  have hg := gap_pos dep
  have hb : ∀ b, Measurable (busy dep X s b) := by
    intro b
    have hc : Measurable (fun p => clipped dep p b) :=
      (measurable_captureQueue dep b).1.min ((stamp_meas dep b).add_const _)
    exact Measurable.ite (measurableSet_lt measurable_const (hx.busy (hc.add_const s)))
      measurable_const measurable_const
  have h := busy_le dep X ht hm hx s
  have hjump := jump_bound dep X hm hx hs fun u v huv => (hinc u v huv).2
  have hc := capture_bound dep X ht hm hx hs hl hj
    (fun u hu => by simpa only [sub_zero] using (hinc 0 u hu).1) hjump
  refine ⟨hb,by unfold queueRate; positivity,?_⟩
  refine le_trans (limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right (h t) _)) ?_
  refine (longRun_const_mul_le (ENNReal.natCast_ne_top _) _).trans
    ((mul_le_mul_right ((longRun_add_le (atCapture dep X s) (jumpsAt dep X s)).trans
      (add_le_add hc hjump)) _).trans_eq ?_)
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
  let scale := (B dep:ℝ) * Real.exp (2 * maxClockLogRate)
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
