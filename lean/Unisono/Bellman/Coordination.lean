-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Kernel
public import Unisono.Solutions.Adaptive.UnifiedTightDevL2
import Unisono.Solutions.Adaptive.UnifiedTightWindowRun
import Unisono.Solutions.Adaptive.CodedRunMessages

/-!
# Spread of the commanded playout times

The raw forecast choices compete with a common grid deadline. After
that choice the sender can limit decreases using the old levels. A
diameter bound survives this step without adding a new copy of the
old spread. Apply it to the actual history used on a played frame.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman
open Finset
open scoped Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel
open Unisono.Solutions.Adaptive (coded_step handle_views_eq)

set_option linter.concreteInstances false

variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ]

/-- All three terms of the jump price depend only on changes, including
the free portion of a transition and the reserve beyond the window. -/
private theorem jump_shift (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (x : Fin R → ℝ) :
    jumpThreshold cfg p prev x =
      jumpThreshold cfg p [] (fun r => x r - assocGet prev r 0) := by
  have he (r : Fin R) : assocGet ([] : List (Fin R × ℝ)) r 0 = 0 := rfl
  simp only [jumpThreshold_eq, transitionPrice_eq, retentionPrice_eq,
    retentionReserve_eq, bufferCost_eq, he, sub_zero]

private theorem hold_le (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (hn : ∀ r, 0 ≤ assocGet prev r 0)
    (hp : 0 ≤ p.weights.missed * cfg.rate / p.knobs.ermRoundDur) :
    holdCeiling cfg p prev ≤ holdBudget cfg p := by
  let top := fun _ : Fin R => p.knobs.maxLat
  let renewal := max 0 (renewalShare p.knobs.ermRoundDur)
  change capPrice cfg p renewal prev top ≤
    max (capPrice cfg p renewal [] top) (max 0 (jumpThreshold cfg p [] top))
  cases prev with
  | nil => exact le_max_left ..
  | cons a l =>
    refine le_max_of_le_right (max_le_max le_rfl ?_)
    rw [jump_shift, jumpThreshold_eq, jumpThreshold_eq]
    have h (r : Fin R) : top r - assocGet (a :: l) r 0 ≤ top r := sub_le_self _ (hn r)
    refine add_le_add (max_le_max ?_ (transitionPrice_mono cfg p [] hp h))
      (retentionPrice_mono cfg p [] hp h)
    split
    · exact le_rfl
    · exact min_le_min le_rfl (bufferCost_mono cfg p [] hp h)

omit pop in
private theorem half_distance (x : Fin R → ℝ) {w a b : ℝ} (hw : 0 < w)
    (h : ∑ r, w * (x r - a)^2 ≤ b^2) (i j : Fin R) :
    |x i - x j| / 2 ≤ Real.sqrt (b^2 / (2*w)) := by
  by_cases hij : i = j
  · rw [hij, sub_self, abs_zero, zero_div]
    exact Real.sqrt_nonneg _
  have hs : w * (x i - a)^2 + w * (x j - a)^2 ≤ b^2 := by
    have sub := sum_le_sum_of_subset_of_nonneg (f := fun r => w * (x r - a)^2)
      (subset_univ ({i,j} : Finset (Fin R))) (fun _ _ _ => mul_nonneg hw.le (sq_nonneg _))
    rw [sum_pair hij] at sub
    exact sub.trans h
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, sq_abs, le_div_iff₀ (by positivity : 0 < 2*w)]
  linarith only [hs, mul_nonneg hw.le (sq_nonneg (x i + x j - 2*a))]

private def slope (p : DerivedParams ℝ) (count : ℕ) : ℝ :=
  (p.weights.latency + 2 * p.weights.tracking * p.knobs.maxLat) *
    Real.sqrt ((count : ℝ) * ((count - 1 : ℕ) : ℝ))

private theorem command_eq (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) :
    commandRadius cfg p =
      if 0 < p.weights.sync then min (p.knobs.maxLat / 2)
        (Real.sqrt ((slope p R / Real.sqrt p.weights.sync + Real.sqrt (holdBudget cfg p))^2 /
          (2 * p.weights.sync)))
      else p.knobs.maxLat / 2 := by
  unfold commandRadius slope
  dsimp only
  simp only [show (AlgScalar.lt s0 p.weights.sync = true) = (0 < p.weights.sync) from
    propext decide_eq_true_iff, ← (one_add_one_eq_two : (1 : ℝ) + 1 = 2), pow_two]
  rfl

theorem commandRadius_nonneg (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (hm : 0 ≤ p.knobs.maxLat) : 0 ≤ commandRadius cfg p := by
  rw [command_eq]
  split <;> positivity

variable [DecidableEq H] [TimingSupport pop]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (p : UnifiedSpace H R)

local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "D" => commandRadius (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn)
local notation "W" => unifiedWorld dep p
local notation "S" => unifiedTightSolution dep la c kn
local notation "stAt" => senderAt dep la c kn (unifiedWorld dep p)

include hk in
private theorem raw_distance (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ)
    (win : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ))
    (hn : ∀ r, 0 ≤ assocGet prev r 0) (ht : 0 ≤ tgt) (hs : 0 < (tp).weights.sync)
    (i j : Fin R) :
    let raw := chooseLevelsHystRaw cfg tp edges tgt win prev
    |raw i - raw j| / 2 ≤ Real.sqrt ((slope tp R / Real.sqrt (tp).weights.sync +
      Real.sqrt (holdBudget cfg tp))^2 / (2 * (tp).weights.sync)) := by
  intro raw
  have hmiss : 0 ≤ (tp).weights.missed * (cfg).rate :=
    mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  have hp := div_nonneg hmiss hk.ermRoundDur_pos.le
  have hmp := add_nonneg hmiss (mul_nonneg c.discontinuities.coe_nonneg
    (div_nonneg dep.rate_pos.le (Nat.cast_nonneg (α := ℝ) (cfg).capBlock)))
  obtain ⟨a, h⟩ := chooseLevelsHystRaw_sync_quad_le cfg tp edges tgt win prev (Fin.pos i)
    hk.maxLat_pos ht hs c.latency.coe_nonneg c.tracking.coe_nonneg hmp
  have hh := (decisionHoldCharge_le_ceiling cfg tp edges tgt win prev hk.maxLat_pos.le hs.le hp).trans
    (hold_le cfg tp prev hn hp)
  refine half_distance raw (a := a) hs (h.trans (pow_le_pow_left₀ ?_
    (add_le_add le_rfl (Real.sqrt_le_sqrt hh)) 2)) i j
  exact add_nonneg (div_nonneg (mul_nonneg
    (add_nonneg c.latency.coe_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) c.tracking.coe_nonneg) hk.maxLat_pos.le))
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

omit [TimingSupport pop] in
private theorem step_target (config : AlgConfig H R ℝ) (params : DerivedParams ℝ)
    (st : AlgState H R ℝ) (ev : AlgEvent H R ℝ) (h : 0 ≤ st.lastTarget)
    (ht : ∀ frames reported, ev.obs = .handed frames reported →
      0 ≤ (frames.head?.map Prod.snd).getD st.lastTarget) :
    0 ≤ (stepHost config params config.sender st ev).1.lastTarget := by
  obtain ⟨now, obs⟩ := ev
  cases obs with
  | handed frames reported => exact ht frames reported rfl
  | asked => exact h
  | timer => simp only [stepHost, stepTimer, ↓reduceIte]; exact h
  | received origin msg brought stamp =>
    cases msg with
    | ping =>
      dsimp only [stepHost, stepReceived]
      split_ifs <;> exact h
    | audio | sync | feedback =>
      simp only [stepHost, stepReceived, ↓reduceIte, decide_true, Bool.true_or]
      exact h
    | pong =>
      simp only [stepHost, stepReceived, ↓reduceIte]
      split <;> exact h

/-- Each nonempty handover supplies the switched target at the actual
capture time. An empty handover preserves the previous value. -/
private theorem sender_target (n : ℕ) : 0 ≤ (stAt n).lastTarget := by
  induction n with
  | zero =>
    have hz : stAt 0 = AlgState.init kn.latGrid := by
      simp [senderAt, tightHostStateAt, CodedSolution.states, CodedState.start, State.start,
        runTightHost]; rfl
    rw [hz]
    exact le_rfl
  | succ n ih =>
    obtain ⟨h, obs, st, hv, _, _, _, _, he, _, _, _, _, hand, cases, _⟩ := coded_step (S) (W) la n
    unfold senderAt tightHostStateAt
    rw [he, handle_views_eq, hv]
    by_cases hh : dep.sender = h
    · subst h
      rw [Function.update_self, List.map_append, List.map_singleton, runTightHost_concat]
      apply step_target cfg tp _ _ ih
      intro frames reported hobs
      rcases cases with ⟨b, hb, _⟩ | ⟨_, hn⟩
      · have ho := (hand b hb).2.1
        rw [ho] at hobs
        change AlgObs.handed (((W).source.brings b).map fun k => (k, (W).target k))
          ((W).source.reported b) = AlgObs.handed frames reported at hobs
        obtain ⟨rfl, rfl⟩ := AlgObs.handed.inj hobs
        cases (W).source.brings b with
        | nil => exact ih
        | cons k l => exact (PathSample.targetLatencyAt_pos (extractHyper p.1)
            ((W).source.capture k)).le
      · cases obs with
        | handed => exact (hn _ _ rfl).elim
        | _ => contradiction
    · rw [Function.update_of_ne hh]
      exact ih

private def Coordinated (limit radius : ℝ) (x : Fin R → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ limit) ∧ ∀ i j, |x i - x j| / 2 ≤ radius

include hk in
private theorem update_coordinated (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ)
    (win : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ)) (ht : 0 ≤ tgt)
    (ih : Coordinated kn.maxLat D (fun i => assocGet prev i 0)) :
    Coordinated kn.maxLat D (chooseLevelsHyst cfg tp edges tgt win prev) := by
  let x := chooseLevelsHyst cfg tp edges tgt win prev
  have hx (i) : 0 ≤ x i ∧ x i ≤ kn.maxLat :=
    chooseLevelsHyst_bounds cfg tp edges tgt win prev hk.maxLat_pos.le c.sync.coe_nonneg i
  refine ⟨hx, fun i j => ?_⟩
  have hfull : |x i - x j| / 2 ≤ (tp).knobs.maxLat / 2 :=
    div_le_div_of_nonneg_right (abs_sub_le_iff.mpr
      ⟨(sub_le_self _ (hx j).1).trans (hx i).2, (sub_le_self _ (hx i).1).trans (hx j).2⟩)
        (by norm_num)
  have hold := ih.2 i j
  rw [command_eq] at hold ⊢
  by_cases hs : 0 < (tp).weights.sync
  · rw [ite_eq_left hs] at hold ⊢
    refine le_min hfull ?_
    have hr := raw_distance dep la c hk edges tgt win prev (fun k => (ih.1 k).1) ht hs i j
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at hr ⊢
    refine (chooseLevelsHyst_pair_le cfg tp edges tgt win prev i j).trans (max_le hr ?_)
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp (le_min_iff.mp hold).2
  rw [ite_eq_right hs]
  exact hfull

include hk in
private theorem sender_coordinated (n : ℕ) :
    Coordinated kn.maxLat D (levelListFn kn.maxLat (stAt n).levels) := by
  have hs (m : ℕ) : Coordinated kn.maxLat D (fun i => assocGet (stAt m).levels i 0) := by
    induction m with
    | zero =>
      have hz : stAt 0 = AlgState.init kn.latGrid := by
        simp [senderAt, tightHostStateAt, CodedSolution.states, CodedState.start, State.start,
          runTightHost]; rfl
      rw [hz]
      refine ⟨fun _ => ⟨le_rfl, hk.maxLat_pos.le⟩, fun i j => ?_⟩
      change |(0 : ℝ) - 0| / 2 ≤ D
      rw [sub_self, abs_zero, zero_div]
      exact commandRadius_nonneg cfg tp hk.maxLat_pos.le
    | succ m ih =>
      rcases sender_level_step dep la c kn (W) m with ⟨hl, _⟩ | he
      · rw [show (stAt (m+1)).levels = (stAt m).levels from hl]
        exact ih
      · unfold senderAt
        rw [he]
        exact update_coordinated dep la c hk _ _ _ _ (sender_target dep la c p (m+1)) ih
  have he : levelListFn kn.maxLat (stAt n).levels = fun i => assocGet (stAt n).levels i 0 := by
    funext i
    exact (congrArg (max 0) (min_eq_left ((hs n).1 i).2)).trans (max_eq_right ((hs n).1 i).1)
  rw [he]
  exact hs n

include hk in
private theorem history_coordinated (hR : 0 < R) (m : ℕ) :
    ∀ e ∈ tightEpochHist dep la c kn (W) la m, Coordinated kn.maxLat D e.lv := by
  induction m with
  | zero => intro e he; exact (List.not_mem_nil he).elim
  | succ m ih =>
    intro e he
    rcases (tightEpochHist_step_cases dep la c hk p la hR m).2 with h | ⟨last, h, _⟩
    · exact ih e (h ▸ he)
    rw [h, List.mem_append, List.mem_singleton] at he
    rcases he with he | he
    · exact ih e he
    subst e
    have ht := (tightEpochInv_run dep la c hk p la hR (m+1)).sender_at_tip
    rw [dite_eq_left (show tightEpochHist dep la c kn (W) la (m+1) ≠ [] by rw [h]; simp)] at ht
    have hl := ht.2.1
    simp only [h, List.getLast_append_singleton] at hl
    rw [← hl]
    exact sender_coordinated dep la c hk p _

include hk in
/-- At every source frame with a coordinated command, all speakers'
chosen levels fit in one interval of radius `commandRadius`. -/
theorem canonical_levels_le (hR : 0 < R) {n : ℕ} {e : TightEpoch R}
    (he : canonicalEpochAt dep la c kn (W) la n = some e) :
    (∀ i, 0 ≤ e.lv i ∧ e.lv i ≤ kn.maxLat) ∧
      ∃ a : ℝ, ∀ i, |e.lv i - a| ≤ D := by
  have hc : Coordinated kn.maxLat D e.lv := by
    unfold canonicalEpochAt at he
    split at he
    · exact history_coordinated dep la c hk p hR _ e (epochListLookupOpt_mem he)
    · contradiction
  have hne : (univ : Finset (Fin R)).Nonempty := ⟨⟨0,hR⟩, mem_univ _⟩
  obtain ⟨i, _, hmin⟩ := exists_min_image univ e.lv hne
  obtain ⟨j, _, hmax⟩ := exists_max_image univ e.lv hne
  refine ⟨hc.1, (e.lv i + e.lv j) / 2, fun r => ?_⟩
  have h := (div_le_div_of_nonneg_right (le_abs_self _) (by norm_num : (0 : ℝ) ≤ 2)).trans
    (hc.2 j i)
  exact abs_le.mpr ⟨by linarith only [h, hmin r (mem_univ r)],
    by linarith only [h, hmax r (mem_univ r)]⟩

end Unisono.Solutions.Tight.Bellman
