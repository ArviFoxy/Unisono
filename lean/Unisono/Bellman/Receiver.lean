-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Overflow
public import Unisono.Bellman.SlotChoice
public import Unisono.Bellman.Reserved
import Unisono.Solutions.Adaptive.UnifiedTightStartup
public import Unisono.Solutions.Adaptive.UnifiedTightProbCore
public import Unisono.Model.Regulation

/-!
# Receiver decisions in the network Bellman comparison

One nominal step uses a quadratic continuation. Actual incurred roughness
uses the two device clocks. The comparison with all causal policies needs
a joint charge for settled crossings, speed changes and missed samples
above the common play/mute floor. The comparison keeps a
separate continuation loss after removing that charge.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.Unified

set_option linter.concreteInstances false
variable {H : Type} {R : ℕ}

section Regulation
open Unisono.Model.Regulation

private theorem frac (n : ℤ) (d : ℕ) : (sQ n d : ℝ) = n / (d : ℝ) := rfl

/-- The cancellation-free expression in the shared kernel implements
the gain from the infinite-horizon scalar regulation problem. -/
theorem regulationGain_eq {a : ℝ} (ha : 0 < a) :
    regulationGain (a^2) = gainFor a := by
  let y := modulusSum a
  let r := Real.sqrt (a^2 * y)
  have hy : 0 < y := by unfold y modulusSum; positivity
  have hquad : y^2 - 4 = a^2 * y := by
    unfold y modulusSum
    have hs := Real.sq_sqrt (show 0 ≤ a^4 + 16 by positivity)
    linear_combination hs / 4
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = y^2 - 4 := hquad.symm ▸ Real.sq_sqrt (by positivity : 0 ≤ a^2 * y)
  have hmod : modulus a = (y-r)/2 := by
    change (y - Real.sqrt (y^2 - 4)) / 2 = _
    rw [hquad]
  have he : (1 / 2 : ℝ) * (a^2 + Real.sqrt (a^2 * a^2 + 16)) = y := by
    unfold y modulusSum
    rw [show a^2 * a^2 = a^4 by ring]
    ring
  change (let y' := (sQ 1 2 : ℝ) * (a^2 + Real.sqrt (a^2 * a^2 + sQ 16 1))
          let r' := Real.sqrt (a^2 * y')
          (r'+r')/(y'+r')) = 1 - modulus a ^ 2
  norm_num only [frac, Int.cast_ofNat, Int.cast_one, Nat.cast_ofNat, Nat.cast_one, div_one]
  rw [he,hmod]
  change (r + r) / (y + r) = 1 - ((y - r) / 2)^2
  rw [div_eq_iff (by positivity : y + r ≠ 0)]
  linear_combination ((r-y)/4) * hr2

/-- The actual gain prices position in frames and change of advance
in frames per slot. Both prices remain symbolic. -/
theorem receiver_weight (cfg : AlgConfig H R ℝ) (w : EvalWeights ℝ)
    (hr : 0 < cfg.rate) (hp : 0 < staticPrice R w) (hq : 0 < w.roughness) :
    let g := playoutGain cfg (staticPrice R w) w.roughness
    0 < g ∧ g < 1 ∧ weight g = (staticPrice R w / w.roughness) / cfg.rate^4 := by
  let z := Real.sqrt (staticPrice R w / w.roughness) / (cfg.rate * cfg.rate)
  have hz : 0 < z := by unfold z; positivity
  have ha := Real.sqrt_pos.mpr hz
  have he : playoutGain cfg (staticPrice R w) w.roughness = gainFor (Real.sqrt z) := by
    rw [playoutGain_real,ite_eq_left hp,ite_eq_left hq,← regulationGain_eq ha,Real.sq_sqrt hz.le]
  dsimp only
  rw [he,weight_gainFor ha]
  refine ⟨gainFor_pos ha,gainFor_lt_one ha,?_⟩
  rw [show Real.sqrt z ^ 4 = (Real.sqrt z ^ 2)^2 by ring,Real.sq_sqrt hz.le]
  unfold z
  rw [div_pow,Real.sq_sqrt (div_pos hp hq).le]
  ring

private theorem regulatedPace_eq (u g v e : ℝ) :
    regulatedPace u g v e =
      max (-u) (min u (v + max (-(g*(u+u))) (min (g*(u+u)) (law g (e,v))))) := by
  have h2 : (sQ 2 1 : ℝ) = 2 := by norm_num [frac]
  change max (-u) (min u (v + max (-(g*(u+u))) (min (g*(u+u))
    (g*g/(sQ 2 1-g)*e-g*v)))) = _
  rw [h2, ← sq]
  rfl

private theorem accepted_change {u : ℝ} {ctrl : Playout ℝ} {guard : ℝ → Bool}
    {x y v target saved : ℝ} {k : ℕ}
    (hstep : (playSampleStep u ctrl guard target (some (k,x,v,saved)) (k+1)).2 = some y) :
    y-(x+1)-v = regulatedPace u ctrl.gain v (target-(x+1)) - v := by
  simp only [playSampleStep, beq_self_eq_true, ↓reduceIte] at hstep
  split at hstep
  · cases hstep
    exact congrArg (· - v) (add_sub_cancel_left _ _)
  · cases hstep

/-- Both limits act on a single scalar. The larger violation suffices
even if the nominal regulator would exceed both limits at once. -/
def limitError (u g v a : ℝ) : ℝ :=
  max 0 (max (|a| - g*(u+u)) (|v+a| - u))

private theorem projection_error_le (u g v e : ℝ) :
    let a := law g (e,v)
    |regulatedPace u g v e - v - a| ≤ limitError u g v a := by
  intro a
  let r := g*(u+u)
  let d := max (-r) (min r a)
  let E := limitError u g v a
  have h0 : 0 ≤ E := le_max_left ..
  have h1 : |a| - r ≤ E := le_max_of_le_right (le_max_left ..)
  have h2 : |v+a| - u ≤ E := le_max_of_le_right (le_max_right ..)
  obtain ⟨ha,hb⟩ := abs_le.mp (sub_le_iff_le_add.mp h1)
  obtain ⟨hc,hd⟩ := abs_le.mp (sub_le_iff_le_add.mp h2)
  have hl : a-E ≤ d := le_max_of_le_right (le_min (by linarith) (by linarith))
  have hr : d ≤ a+E := max_le (by linarith) ((min_le_right ..).trans (by linarith))
  rw [regulatedPace_eq]
  change |max (-u) (min u (v+d)) - v - a| ≤ E
  have hp : v+a-E ≤ max (-u) (min u (v+d)) :=
    le_max_of_le_right (le_min (by linarith) (by linarith))
  have hq : max (-u) (min u (v+d)) ≤ v+a+E :=
    max_le (by linarith) ((min_le_right ..).trans (by linarith))
  exact abs_le.mpr ⟨by linarith only [hp],by linarith only [hq]⟩

/-- The previous pace is v. Both projections are onto intervals
containing v in pace coordinates. The variational inequality holds for
any alternative change w satisfying both constraints. -/
private theorem projection_sign {u g v w : ℝ} (e : ℝ) (hw : |v+w| ≤ u)
    (hd : |w| ≤ g*(u+u)) :
    let a := regulatedPace u g v e - v
    (a-w) * (a-law g (e,v)) ≤ 0 := by
  let l := law g (e,v)
  let r := g * (u+u)
  let d := max (-r) (min r l)
  let p := max (-u) (min u (v+d))
  have eq : regulatedPace u g v e = p := regulatedPace_eq ..
  dsimp only
  rw [eq]
  obtain ⟨hw₁, hw₂⟩ := abs_le.mp hw
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
  rcases lt_trichotomy (p-v) w with h | h | h
  · have hlt : v+d < v+w := by
      by_contra! hn
      have hle : v+w ≤ p := le_max_of_le_right (le_min hw₂ hn)
      linarith
    have hd' : d < w := by linarith
    have hl : l ≤ d := by
      have hr : d < r := hd'.trans_le hd₂
      exact le_max_of_le_right (le_min (le_of_not_gt fun h' =>
        hr.not_ge (le_max_of_le_right (le_min le_rfl h'.le))) le_rfl)
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (sub_nonneg.mpr
      (le_sub_iff_add_le'.mpr (le_max_of_le_right (le_min
        ((add_le_add_right hl v).trans (hlt.le.trans hw₂)) (add_le_add_right hl v)))))
  · rw [h,sub_self,zero_mul]
  · have hlt : v+w < v+d := by
      by_contra! hn
      have hle : p ≤ v+w := max_le hw₁ ((min_le_right ..).trans hn)
      linarith
    have hd' : w < d := by linarith
    have hl : d ≤ l := by
      have hr : -r < d := hd₁.trans_lt hd'
      exact max_le (le_of_not_gt fun h' =>
        hr.not_ge (max_le le_rfl ((min_le_right ..).trans h'.le))) (min_le_right ..)
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le) (sub_nonpos.mpr
      (sub_le_iff_le_add'.mpr (max_le (hw₁.trans (hlt.le.trans (add_le_add_right hl v)))
        ((min_le_right ..).trans (add_le_add_right hl v)))))

/-- At an accepted continuous step, using the local estimate instead
of the desired position costs at most a squared estimation error in the
nominal one-step Bellman comparison. The alternative may use the true
position. It must obey the same speed and change limits. This statement
does not price a rejection, a restart or a revision to the continuation. -/
theorem receiver_step_le {u : ℝ} {ctrl : Playout ℝ} {guard : ℝ → Bool}
    {x y v target saved : ℝ} {k : ℕ}
    (hstep : (playSampleStep u ctrl guard target (some (k,x,v,saved)) (k+1)).2 = some y)
    (hg : 0 < ctrl.gain) (hg' : ctrl.gain < 1) (desired w : ℝ)
    (hw : |v+w| ≤ u) (hd : |w| ≤ ctrl.gain * (u+u)) :
    let g := ctrl.gain
    let state := (desired-(x+1),v)
    let a := y-(x+1)-v
    cost g state a + Unisono.Model.Regulation.value g (next state a 0) ≤
      cost g state w + Unisono.Model.Regulation.value g (next state w 0) +
        (gainE g * (target-desired))^2 / (1-g) := by
  intro g state a
  rw [cost_add_value hg hg', cost_add_value hg hg', add_assoc, ← add_div]
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (sub_pos.mpr hg').le)
  have he : a = regulatedPace u g v (target-(x+1)) - v := accepted_change hstep
  have hv := projection_sign (target-(x+1)) hw hd
  dsimp only at hv
  rw [← he] at hv
  have hdiff : law g (target-(x+1),v) = law g state + gainE g * (target-desired) := by
    dsimp only [law,state]
    ring
  rw [hdiff] at hv
  nlinarith only [hv, sq_nonneg (a-w-gainE g*(target-desired))]

/-- Compare an accepted step directly to the *unconstrained* quadratic
optimum. The price separates error in the decentralized target from
violations of the pace and change limits. A rejected step is covered
by the playback accounting instead. -/
theorem receiver_step_limit_le {u : ℝ} {ctrl : Playout ℝ} {guard : ℝ → Bool}
    {x y v target saved : ℝ} {k : ℕ}
    (hstep : (playSampleStep u ctrl guard target (some (k,x,v,saved)) (k+1)).2 = some y)
    (hg : 0 < ctrl.gain) (hg' : ctrl.gain < 1) (desired : ℝ) :
    let g := ctrl.gain
    let state := (desired-(x+1),v)
    let a := y-(x+1)-v
    let requested := law g (target-(x+1),v)
    cost g state a + Unisono.Model.Regulation.value g (next state a 0) ≤
      Unisono.Model.Regulation.value g state +
        (limitError u g v requested + |gainE g * (target-desired)|)^2 / (1-g) := by
  intro g state a requested
  rw [cost_add_value hg hg']
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (sub_pos.mpr hg').le)
  have he : requested - law g state = gainE g * (target-desired) := by
    dsimp only [requested,state,law]
    ring
  have hp : |a - requested| ≤ limitError u g v requested := by
    unfold a
    rw [accepted_change hstep]
    exact projection_error_le ..
  have h := abs_sub_le a requested (law g state)
  rw [he] at h
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h.trans (add_le_add hp le_rfl)) 2

/-- Apply to the two conclusions of Readout.offset_action. The nominal
quadratic command, speed and change limits, and the fallback after a gap
all affect the same disagreement term in controlSq. A failed entry earns
no timing charge and is still priced by the service account. -/
theorem receiver_offset {u rate target y offset : ℝ} {ctrl : Playout ℝ} {gate : ℝ → Bool}
    {prev : Option (PlayMemory ℝ)} {k : ℕ} (hr : 0 < rate) (delta : ℝ)
    (step : (playSampleStep u ctrl gate target prev k).2 = some y)
    (price : offset = |delta + (target-y)/rate|) :
    match prev with
    | none => offset = |delta|
    | some (i,x,v,saved) =>
      if k = i+1 then
        let e := target-(x+1)
        let a := law ctrl.gain (e,v)
        let ideal := delta + (e-v-a)/rate
        abs (offset - |ideal|) ≤ limitError u ctrl.gain v a / rate
      else
        let lo := x+(1+u)
        let hi := x+((k-i : ℕ):ℝ)*(1+u)
        let lock := max lo (min hi target)
        let retry := resumeFallback ctrl.lagFrames lo hi target (jumpRoom ctrl saved (k-i))
        (gate lock = true ∧ offset = |delta+(target-lock)/rate|) ∨
          (gate lock = false ∧ gate retry = true ∧ offset = |delta+(target-retry)/rate| ∧
            lock-retry ≤ ctrl.lagFrames) := by
  cases prev with
  | none =>
    simp only [playSampleStep] at step
    split_ifs at step
    simp only [Option.some.injEq] at step
    subst y
    simpa only [sub_self,zero_div,add_zero] using price
  | some q =>
    obtain ⟨i,x,v,saved⟩ := q
    dsimp only
    split
    next h =>
      subst k
      have hp := projection_error_le u ctrl.gain v (target-(x+1))
      dsimp only at hp
      rw [← accepted_change step] at hp
      rw [price]
      refine (abs_abs_sub_abs_le _ _).trans ?_
      rw [add_sub_add_left_eq_sub, ← sub_div,abs_div,abs_of_pos hr]
      refine div_le_div_of_nonneg_right ?_ hr.le
      rw [← abs_neg]
      convert hp using 2
      ring
    next h =>
      have hl := playSampleStep_retry_lag u ctrl target gate i k x (v,saved) h
      dsimp only at hl
      rw [step,Option.getD_some] at hl
      simp only [playSampleStep,beq_iff_eq,h,↓reduceIte] at step
      split at step
      next hg =>
        cases step
        exact Or.inl ⟨hg,price⟩
      next hg =>
        split at step
        next ht =>
          cases step
          exact Or.inr ⟨Bool.eq_false_iff.mpr hg,ht,price,(le_max_right ..).trans hl⟩
        · cases step

end Regulation

section Handover

variable [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) (L : ℝ≥0) (n : ℕ)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

local notation "S" => unifiedTightSolution dep la c kn

/-- Settle a speed change as soon as a later measured speed is known.
It need not be adjacent. By then the first such speed is fixed, so
the comparison can use the objective itself even across a gap. -/
def settledRoughness (w : World H R) (f : Fin R → ℕ → Option ℝ) (b : ℕ)
    (r : Fin R) (k : ℕ) : ℝ≥0∞ :=
  if ∃ j, k < j ∧ PlaysContinuously (f r) j ∧ (w.speaker r).out (j+1) ≤ w.source.handed b
  then w.roughnessCost f r k else 0

omit [DecidableEq H] pop in
private theorem settledRoughness_le (w : World H R) (f : Fin R → ℕ → Option ℝ) (b : ℕ)
    (r : Fin R) (k : ℕ) : settledRoughness w f b r k ≤ w.roughnessCost f r k := by
  unfold settledRoughness
  split
  · exact le_rfl
  · exact zero_le

omit [DecidableEq H] pop in
theorem settledRoughness_eq_of_before (w : World H R)
    {x y : Fin R → ℕ → Option ℝ} (b : ℕ)
    (hs : ∀ r k, (w.speaker r).out k ≤ w.source.handed b → y r k = x r k) :
    settledRoughness w y b = settledRoughness w x b := by
  funext r k
  let known := fun j => (w.speaker r).out (j+1) ≤ w.source.handed b
  have he (j : ℕ) (ht : known j) (i : ℕ) (hi : i ≤ j+1) : y r i = x r i :=
    hs r i (((w.speaker r).out_strictMono.monotone hi).trans ht)
  have hc (j : ℕ) (ht : known j) : PlaysContinuously (y r) j ↔ PlaysContinuously (x r) j := by
    unfold PlaysContinuously
    rw [he j ht j (Nat.le_succ j), he j ht (j+1) le_rfl]
  have h : (∃ j, k < j ∧ PlaysContinuously (y r) j ∧ known j) ↔
      (∃ j, k < j ∧ PlaysContinuously (x r) j ∧ known j) := by
    constructor
    · rintro ⟨j,hj,hc',ht⟩
      exact ⟨j,hj,(hc j ht).mp hc',ht⟩
    · rintro ⟨j,hj,hc',ht⟩
      exact ⟨j,hj,(hc j ht).mpr hc',ht⟩
  unfold settledRoughness
  rw [propext h]
  split
  · next h' =>
      obtain ⟨j,hj,hc',ht⟩ := h'
      exact w.roughnessCost_eq_of_prefix (he j ht) hj hc'
  · rfl

omit [DecidableEq H] pop in
private theorem output_mono (w : World H R) {x y : Fin R → ℕ → ℝ≥0∞}
    (h : ∀ r k, x r k ≤ y r k) (T : Time) :
    w.accruedOutputs x T ≤ w.accruedOutputs y T := by
  refine mul_le_mul_right (sum_le_sum fun r _ => tsum_le_tsum fun k => ?_) _
  split
  · exact h _ _
  · exact le_rfl

/-- The miss at k is settled as soon as its output is fixed. -/
def settledService (w : World H R) (f : Fin R → ℕ → Option ℝ) (b : ℕ) (T : Time) : ℝ≥0∞ :=
  c.missed * w.accruedOutputs (fun r k =>
    if (w.speaker r).out k ≤ w.source.handed b then (missedAt (f r) k : ℝ≥0∞) else 0) T

omit [DecidableEq H] pop in
private theorem settledService_le (w : World H R) (f : Fin R → ℕ → Option ℝ) (b : ℕ) (T : Time) :
    settledService c w f b T ≤ serviceCost c w f T := by
  refine mul_le_mul_right (output_mono w (fun r k => ?_) _) _
  split <;> first | exact le_rfl | exact zero_le

omit [DecidableEq H] pop in
private theorem settledService_mono (w : World H R) (f : Fin R → ℕ → Option ℝ) (T : Time) :
    Monotone fun b => settledService c w f b T := by
  intro b b' hb
  refine mul_le_mul_right (output_mono w (fun r k => ?_) _) _
  split
  · rename_i h
    rw [ite_eq_left (h.trans (w.source.handed_mono hb))]
  · exact zero_le

/-- Time prices accrue at capture, but only a first crossing irrevocably
sets a speaker's latency and tracking. A pair enters once both speakers
have crossed. Further crossings can only add new terms. -/
def frameBill (w : World H R) (f : Fin R → ℕ → Option ℝ) (T : Time) : ℝ≥0∞ :=
  c.sync * w.accruedFrames (w.syncCost f) T +
    c.latency * w.accruedFrames (w.latencyCost f) T +
    c.tracking * w.accruedFrames (w.trackingCost f) T

omit [DecidableEq H] pop in
private theorem frameBill_le (w : World H R) (f : Fin R → ℕ → Option ℝ) (t T : Time) :
    frameBill c w (observedPlays w f t) T ≤ frameBill c w f T := by
  have h := fun i => frameCosts_le_of_partial w f i (observedPlays w f t)
    (fun r => observed_partial w f t r i)
  exact add_le_add (add_le_add
    (mul_le_mul_right (w.accruedFrames_mono (fun i => (h i).1) T) _)
    (mul_le_mul_right (w.accruedFrames_mono (fun i => (h i).2.1) T) _))
    (mul_le_mul_right (w.accruedFrames_mono (fun i => (h i).2.2) T) _)

omit [DecidableEq H] pop in
private theorem frameBill_mono (w : World H R) (f : Fin R → ℕ → Option ℝ) (T : Time)
    {s t : Time} (hst : s ≤ t) :
    frameBill c w (observedPlays w f s) T ≤ frameBill c w (observedPlays w f t) T := by
  have h : observedPlays w (observedPlays w f t) s = observedPlays w f s := by
    funext r k
    unfold observedPlays
    split
    · rename_i h
      rw [ite_eq_left (h.trans_le hst)]
    · rfl
  exact h ▸ frameBill_le c w (observedPlays w f t) s T

/-- The two comparisons differ only in which settled prices are
withdrawn before reoptimizing. Clip their sum once per path. -/
def settledDebit (timing : Bool) (b : ℕ) (τ : Policy dep la c kn) : ℝ≥0∞ :=
  ∫⁻ p, let w := unifiedWorld dep p
        let f := τ.val.plays w la
        let rough := c.roughness * w.accruedOutputs (settledRoughness w f b) n
        let prefixCost := if timing then frameBill c w (observedPlays w f (w.source.handed b)) n +
          rough else rough
        min (cap dep c L) ((prefixCost + (settledService c w f b n - callbackValue dep c n p)) /
          ENNReal.ofReal (n : ℝ)) ∂unifiedMeasure

/-- Reserve the entire prefix's unavoidable callback bill before
charging any excess. The same reserve is used at every handover.
It is computed only by the proof, with no lookahead in the policy. -/
def receiverDebit (b : ℕ) (τ : Policy dep la c kn) : ℝ≥0∞ :=
  settledDebit dep la c L n false b τ

omit [DecidableEq H] pop in
private theorem settled_rough_le (w : World H R) (f : Fin R → ℕ → Option ℝ) (b : ℕ) (T : Time) :
    w.accruedOutputs (settledRoughness w f b) T ≤ w.accruedOutputs (w.roughnessCost f) T :=
  output_mono w (settledRoughness_le w f b) T

theorem settledDebit_le_price (timing : Bool) (b : ℕ) (τ : Policy dep la c kn) :
    settledDebit dep la c L n timing b τ ≤ price dep la c L n τ.val := by
  refine lintegral_mono fun p => min_le_min le_rfl (ENNReal.div_le_div_right ?_ _)
  let w := unifiedWorld dep p
  let f := τ.val.plays w la
  have h := settled_rough_le w f b n
  change _ ≤ w.accruedCost f c n
  rw [World.accruedCost]
  refine add_le_add ?_ ((tsub_le_self ..).trans (settledService_le c w f b n))
  cases timing
  · exact le_add_left (mul_le_mul_right h _)
  · exact add_le_add (frameBill_le c w f _ _) (mul_le_mul_right h _)

theorem receiverDebit_le_price (b : ℕ) (τ : Policy dep la c kn) :
    receiverDebit dep la c L n b τ ≤ price dep la c L n τ.val :=
  settledDebit_le_price dep la c L n false b τ

theorem settledDebit_mono (timing : Bool) (τ : Policy dep la c kn) :
    Monotone fun b => settledDebit dep la c L n timing b τ := by
  intro b b' hb
  refine lintegral_mono fun p => min_le_min le_rfl (ENNReal.div_le_div_right (add_le_add
    ?_ (tsub_le_tsub_right (settledService_mono c _ _ _ hb) _)) _)
  let w := unifiedWorld dep p
  let f := τ.val.plays w la
  have hr : w.accruedOutputs (settledRoughness w f b) n ≤ w.accruedOutputs (settledRoughness w f b') n := by
    refine output_mono w (fun r k => ?_) _
    unfold settledRoughness
    split
    · rename_i h
      obtain ⟨j,hkj,hj,ht⟩ := h
      rw [ite_eq_left ⟨j,hkj,hj,ht.trans (w.source.handed_mono hb)⟩]
    · exact zero_le
  cases timing
  · exact mul_le_mul_right hr _
  · exact add_le_add (frameBill_mono c w f n (w.source.handed_mono hb)) (mul_le_mul_right hr _)

theorem receiverDebit_mono (τ : Policy dep la c kn) :
    Monotone fun b => receiverDebit dep la c L n b τ :=
  settledDebit_mono dep la c L n false τ

variable [Fintype H]

/-- Although the continuation can change the next speed across a
break, it cannot change any settled charge. -/
theorem settledDebit_eq_of_before (timing : Bool) {b B : ℕ} (hb : b ≤ B) {τ : Policy dep la c kn}
    (hτ : before dep la c hk B τ) :
    settledDebit dep la c L n timing b τ = settledDebit dep la c L n timing b (live dep la c hk) := by
  refine lintegral_congr fun p => ?_
  let w := unifiedWorld dep p
  let x := (S).plays w la
  let y := τ.val.plays w la
  have he : settledRoughness w y b = settledRoughness w x b := by
    refine settledRoughness_eq_of_before w b fun r i ht => ?_
    exact CodedSolution.plays_eq_of_states (hτ.1 p) r i (ht.trans
      ((w.source.handed_mono hb).trans (handover_facts dep la c hk p B).1.ge))
  have hf : settledService c w y b n = settledService c w x b n := by
    have hs (r : Fin R) (k : ℕ) (ht : (w.speaker r).out k ≤ w.source.handed b)
        (i : ℕ) (hi : i ≤ k) : y r i = x r i :=
      CodedSolution.plays_eq_of_states (hτ.1 p) r i
        (((w.speaker r).out_strictMono.monotone hi).trans (ht.trans
          ((w.source.handed_mono hb).trans (handover_facts dep la c hk p B).1.ge)))
    unfold settledService
    congr 2
    funext r k
    split
    · rename_i ht
      rw [missedAt_congr k (hs r k ht)]
    · rfl
  have ht : observedPlays w y (w.source.handed b) = observedPlays w x (w.source.handed b) := by
    funext r k
    unfold observedPlays
    split
    · rename_i h
      exact CodedSolution.plays_eq_of_states (hτ.1 p) r k
        (h.le.trans ((w.source.handed_mono hb).trans (handover_facts dep la c hk p B).1.ge))
    · rfl
  dsimp only
  rw [he,hf,ht]
  rfl

theorem receiverDebit_eq_of_before {b B : ℕ} (hb : b ≤ B) {τ : Policy dep la c kn}
    (hτ : before dep la c hk B τ) :
    receiverDebit dep la c L n b τ = receiverDebit dep la c L n b (live dep la c hk) :=
  settledDebit_eq_of_before dep la c L n hk false hb hτ

/-- Remove exactly this interval's new debit before reoptimizing both
continuations. With timing enabled this includes all first crossings
fixed before handover. Future crossings remain in the continuation. -/
def remainingPrice (timing : Bool) (b : ℕ) (τ : Policy dep la c kn) : ℝ≥0∞ :=
  price dep la c L n τ.val -
    (settledDebit dep la c L n timing (b+1) τ - settledDebit dep la c L n timing b τ)

def remainingBetween (timing : Bool) (b : ℕ) : ℝ≥0∞ :=
  (⨅ τ, ⨅ _ : before dep la c hk (b+1) τ, remainingPrice dep la c L n timing b τ) -
  (⨅ τ, ⨅ _ : afterAction dep la c hk b (live dep la c hk) τ, remainingPrice dep la c L n timing b τ)

section Settlement
variable (timing : Bool)
local notation "D" => fun j => settledDebit dep la c L n timing j (live dep la c hk)

/-- Re-optimizing may change the minimizing policy. This inequality
does not assume the existence of a minimizer or splice on hidden data. -/
theorem betweenLoss_le_settled (b : ℕ) :
    betweenLoss dep la c L n hk b ≤ remainingBetween dep la c L n hk timing b + ((D) (b+1) - (D) b) := by
  let next := ⨅ τ, ⨅ _ : before dep la c hk (b+1) τ, remainingPrice dep la c L n timing b τ
  let now := ⨅ τ, ⨅ _ : afterAction dep la c hk b (live dep la c hk) τ, remainingPrice dep la c L n timing b τ
  have hv : value dep la c L n hk (b+1) ≤ next + ((D) (b+1) - (D) b) := by
    unfold next
    simp only [ENNReal.iInf_add]
    refine le_iInf fun τ => le_iInf fun h => iInf_le_of_le τ (iInf_le_of_le h ?_)
    unfold remainingPrice
    rw [← settledDebit_eq_of_before dep la c L n hk timing le_rfl h,
      ← settledDebit_eq_of_before dep la c L n hk timing (Nat.le_succ b) h]
    exact (tsub_add_cancel_of_le ((tsub_le_self ..).trans
      (settledDebit_le_price dep la c L n timing _ τ))).ge
  have hq : now ≤ chosenValue dep la c L n hk b :=
    le_iInf fun τ => le_iInf fun h =>
      iInf_le_of_le τ (iInf_le_of_le h (tsub_le_self ..))
  refine tsub_le_iff_right.mpr (hv.trans ?_)
  rw [add_right_comm]
  exact add_le_add (tsub_le_iff_right.mp (tsub_le_tsub_left hq next)) le_rfl

/-- Only the continuation comparisons remaining after the receiver
charge has been removed. The initial and sender terms are unchanged. -/
def remainingDecisions : ℝ≥0∞ :=
  initialLoss dep la c L n hk +
    ∑ b ∈ range (handoversThrough (AlgConfig.ofDeployment dep) n),
      (senderLoss dep la c L n hk b + remainingBetween dep la c L n hk timing b)

/-- Each handover removes only the positive difference made by
settling the receiver's debit. The continuation is reoptimized for both
prices. This cannot charge a saving at one handover against a loss at
another. -/
def settledBetween (B : ℕ) : ℝ≥0∞ :=
  ∑ j ∈ range B, (betweenLoss dep la c L n hk j -
    remainingBetween dep la c L n hk timing j)

theorem settledBetween_le (B : ℕ) :
    settledBetween dep la c L n hk timing B ≤ (D) B := by
  induction B with
  | zero => simp [settledBetween]
  | succ B ih =>
    rw [settledBetween, sum_range_succ]
    have h := tsub_le_iff_left.mpr (betweenLoss_le_settled dep la c L n hk timing B)
    exact (add_le_add ih h).trans_eq (add_tsub_cancel_of_le
      (settledDebit_mono dep la c L n timing (live dep la c hk) B.le_succ))

/-- Keep the part withdrawn from the original Bellman comparison
visible before applying the single prefix bound. -/
theorem decisionLosses_le_remaining :
    decisionLosses dep la c L n hk (senderLoss dep la c L n hk) ≤
      remainingDecisions dep la c L n hk timing +
        settledBetween dep la c L n hk timing (handoversThrough (AlgConfig.ofDeployment dep) n) := by
  unfold decisionLosses remainingDecisions settledBetween
  rw [add_assoc, ← sum_add_distrib]
  refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
  rw [add_assoc]
  exact add_le_add le_rfl (le_add_tsub ..)

/-- The increments telescope to at most one prefix charge for the
whole sequence of handovers. -/
theorem decisionLosses_le_settled :
    decisionLosses dep la c L n hk (senderLoss dep la c L n hk) ≤
      remainingDecisions dep la c L n hk timing + (D) (handoversThrough (AlgConfig.ofDeployment dep) n) :=
  (decisionLosses_le_remaining dep la c L n hk timing).trans
    (add_le_add le_rfl (settledBetween_le dep la c L n hk timing _))

end Settlement

/-- Remove only this interval's new receiver charge from each
candidate's own price. Both continuation searches optimize the new price.
The callback reserve, clipping, pending speed changes, clock alignment,
tracking, latency and the effect on future decisions remain in the comparison. -/
def residualPrice (b : ℕ) (τ : Policy dep la c kn) : ℝ≥0∞ :=
  remainingPrice dep la c L n false b τ

def residualBetween (b : ℕ) : ℝ≥0∞ :=
  remainingBetween dep la c L n hk false b

local notation "D" => fun j => receiverDebit dep la c L n j (live dep la c hk)

/-- Re-optimizing may change the minimizing policy. This inequality
does not assume the existence of a minimizer or splice on hidden data. -/
theorem betweenLoss_le_receiver (b : ℕ) :
    betweenLoss dep la c L n hk b ≤ residualBetween dep la c L n hk b + ((D) (b+1) - (D) b) :=
  betweenLoss_le_settled dep la c L n hk false b

/-- Only the continuation comparisons remaining after the receiver
charge has been removed. The initial and sender terms are unchanged. -/
def residualDecisions : ℝ≥0∞ :=
  initialLoss dep la c L n hk +
    ∑ b ∈ range (handoversThrough (AlgConfig.ofDeployment dep) n),
      (senderLoss dep la c L n hk b + residualBetween dep la c L n hk b)

/-- The increments telescope to at most one prefix charge for the
whole sequence of handovers. -/
theorem decisionLosses_le_receiver :
    decisionLosses dep la c L n hk (senderLoss dep la c L n hk) ≤
      residualDecisions dep la c L n hk + (D) (handoversThrough (AlgConfig.ofDeployment dep) n) :=
  decisionLosses_le_settled dep la c L n hk false

/-- All five components above the compulsory callback cost on the
same prefix. The controller cannot trade an error on one trajectory
for unused credit on another trajectory inside this expression. -/
def receiverPrefix (t : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  let w := unifiedWorld dep p
  let f := (S).plays w la
  frameBill c w f t + c.roughness * w.accruedOutputs (w.roughnessCost f) t +
    serviceExcess dep la c (kn := kn) t p

def receiverPrefixRate : ℝ≥0∞ :=
  longRun fun t => ∫⁻ p, receiverPrefix dep la c (kn := kn) t p ∂unifiedMeasure

/-- Telescope the settled part of the Bellman comparison before
taking the common horizon limit. No device closure is charged twice. -/
theorem settledBetween_le_receiver (B : ℕ → ℕ) :
    limsup (fun j => settledBetween dep la c L j hk true (B j)) atTop ≤
      receiverPrefixRate dep la c (kn := kn) := by
  refine (limsup_le_limsup (Eventually.of_forall fun j =>
    settledBetween_le dep la c L j hk true (B j))).trans ?_
  let obs := fun (j : ℕ) (p : UnifiedSpace H R) =>
    let w := unifiedWorld dep p
    let f := (S).plays w la
    let frames := frameBill c w (observedPlays w f (w.source.handed (B j))) j
    let rough := c.roughness * w.accruedOutputs (settledRoughness w f (B j)) j
    min (cap dep c L) ((frames + rough +
      (settledService c w f (B j) j - callbackValue dep c j p)) / ENNReal.ofReal (j : ℝ))
  have h := limsup_lintegral_le_longRun_lintegral (P := unifiedMeasure)
    (fun p t => receiverPrefix dep la c (kn := kn) t p) tendsto_natCast_atTop_atTop
    (obs := obs) (e := fun _ => 0) (Eventually.of_forall fun p j => by
      rw [add_zero]
      exact (min_le_right ..).trans (ENNReal.div_le_div_right (add_le_add
        (add_le_add (frameBill_le c _ _ _ _) (mul_le_mul_right (settled_rough_le _ _ _ _) _))
        (tsub_le_tsub_right (settledService_le c _ _ _ _) _)) _))
  rw [limsup_const,add_zero] at h
  exact h

omit [Fintype H] in
/-- Restore the common device cost only in the absolute bound. -/
theorem controller_le_receiver (hR : 0 < R) {a : Fin R → ℝ}
    (ha : ∀ j, a j ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead j)) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
      receiverPrefixRate dep la c (kn := kn) + ENNReal.ofReal (Callback.creditLimit dep c a) := by
  refine le_trans ?_ ((longRun_add_le _ _).trans
    (add_le_add le_rfl (Callback.callbackValue_rate dep c hR ha)))
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  dsimp only
  rw [← lintegral_add_right _ (measurable_callbackValue dep c t)]
  refine lintegral_mono fun p => ?_
  rw [receiverPrefix,add_assoc]
  exact add_le_add le_rfl le_tsub_add

/-- Charge the whole prefix once. The service rate is the expectation of
the actual play/mute excess, including skips. A small analytic bound on
the remaining opportunity loss is still needed. -/
theorem receiverDebit_limsup_le (B : ℕ → ℕ) :
    limsup (fun j => receiverDebit dep la c L j (B j) (live dep la c hk)) atTop ≤
      c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
        serviceExcessRate dep la c (kn := kn) := by
  let a (p : UnifiedSpace H R) (T : Time) :=
    let w := unifiedWorld dep p
    w.accruedOutputs (w.roughnessCost ((S).plays w la)) T
  let e := serviceExcess dep la c (kn := kn)
  have h := limsup_lintegral_le_longRun_lintegral (P := unifiedMeasure)
    (fun p t => (c.roughness : ℝ≥0∞) * a p t + e t p) tendsto_natCast_atTop_atTop
    (obs := fun j p => let w := unifiedWorld dep p
                       let f := (S).plays w la
                       min (cap dep c L) ((c.roughness * w.accruedOutputs
                         (settledRoughness w f (B j)) j +
                         (settledService c w f (B j) j - callbackValue dep c j p)) /
                           ENNReal.ofReal (j : ℝ)))
    (e := fun _ => 0) (Eventually.of_forall fun p j => by
      rw [add_zero]
      exact (min_le_right ..).trans (ENNReal.div_le_div_right (add_le_add
        (mul_le_mul_right (output_mono _ (settledRoughness_le _ _ _) _) _)
        (tsub_le_tsub_right (settledService_le c _ _ _ _) _)) _))
  have he (T : Time) : Measurable (e T) := serviceExcess_measurable dep la c T
  simp only [limsup_const,add_zero,lintegral_add_right _ (he _),
    lintegral_const_mul' _ _ ENNReal.coe_ne_top] at h
  exact h.trans ((longRun_add_le _ _).trans (add_le_add
    ((longRun_const_mul_le ENNReal.coe_ne_top _).trans
      (mul_le_mul_right (Pace.longRun_roughness_le dep la c hk) _)) le_rfl))

/-- A clip on the joint debit cannot cost more than the original
clipped output debit plus the timing price. No independence is used. -/
private theorem settledDebit_joint (B : ℕ → ℕ) {budget : ℝ≥0∞}
    (hx : TimingBound dep la c kn budget) :
    limsup (fun j => settledDebit dep la c L j true (B j) (live dep la c hk)) atTop ≤
      budget + limsup (fun j => receiverDebit dep la c L j (B j) (live dep la c hk)) atTop := by
  obtain ⟨f, hm, hf, hr⟩ := hx
  let rate (j : ℕ) (p : UnifiedSpace H R) := f j p / ENNReal.ofReal (j : ℝ)
  have he := limsup_lintegral_le_longRun_lintegral (P := unifiedMeasure)
    (fun p t => f t p) tendsto_natCast_atTop_atTop (obs := rate) (e := fun _ => 0)
    (Eventually.of_forall fun _ _ => le_add_right le_rfl)
  simp only [limsup_const, add_zero] at he
  refine le_trans ?_ ((limsup_add_le_of_nat _ _).trans
    (add_le_add (he.trans hr) le_rfl))
  refine limsup_le_limsup (Eventually.of_forall fun j => ?_)
  change settledDebit dep la c L j true (B j) _ ≤
    (∫⁻ p, rate j p ∂unifiedMeasure) + settledDebit dep la c L j false (B j) _
  unfold settledDebit
  rw [← lintegral_add_left (show Measurable (rate j) from (hm j).div_const _)]
  refine lintegral_mono fun p => ?_
  let w := unifiedWorld dep p
  let x := (S).plays w la
  have hb : frameBill c w (observedPlays w x (w.source.handed (B j))) j ≤ f j p :=
    (frameBill_le c w x _ _).trans (hf p j)
  simp only [rate, Bool.false_eq_true, ↓reduceIte]
  rw [add_assoc, ENNReal.add_div, ← min_add_add_left]
  exact le_min ((min_le_left ..).trans (le_add_left le_rfl)) ((min_le_right ..).trans
    (add_le_add (ENNReal.div_le_div_right hb _) le_rfl))

private theorem settledDebit_of_timing (B : ℕ → ℕ) {budget : ℝ≥0∞}
    (hx : TimingBound dep la c kn budget) :
    limsup (fun j => settledDebit dep la c L j true (B j) (live dep la c hk)) atTop ≤
      budget +
        (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
          serviceExcessRate dep la c (kn := kn)) :=
  (settledDebit_joint dep la c L hk B hx).trans
    (add_le_add le_rfl (receiverDebit_limsup_le dep la c L hk B))

theorem settledDebit_limsup_le (B : ℕ → ℕ) (hR : 0 < R) (pairs : ℕ) :
    limsup (fun j => settledDebit dep la c L j true (B j) (live dep la c hk)) atTop ≤
      probeTimingRate dep la c kn pairs +
        (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
          serviceExcessRate dep la c (kn := kn)) :=
  settledDebit_of_timing dep la c L hk B (probeTiming_bounds dep la c hk pairs hR)

/-- Remove the actual settled part of all three frame costs together
with measured speed changes and excess service. The continuation can
still change future crossings, the next unmeasured speed and the callback
reserve. The cost of those choices remains in the reoptimized residual. -/
theorem excess_of_settled_rates {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ)
    {timing service : ℝ≥0∞} (ht : TimingBound dep la c kn timing)
    (hs : serviceExcessRate dep la c (kn := kn) ≤ service) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      (timing +
        (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
          service))) atTop := by
  refine (excess_le_decisions dep la c hk hτ).trans (liminf_le_liminf
    (Eventually.of_forall fun l => ?_))
  refine (limsup_le_limsup (Eventually.of_forall fun j =>
    decisionLosses_le_settled dep la c l j hk true)).trans ?_
  exact (limsup_add_le_of_nat _ _).trans (add_le_add le_rfl
    ((settledDebit_of_timing dep la c l hk _ ht).trans
      (add_le_add le_rfl (add_le_add le_rfl hs))))

/-- Price settled crossings at their first covering receiver estimates.
The increments in betweenLoss telescope once per prefix. The remaining
decisions retain sender actions and the reoptimized continuation. -/
theorem excess_le_settled_readout {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) (hR : 0 < R) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      (Readout.timingRate dep la c hk +
        (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
          Reserved.rate dep la c hk))) atTop :=
  excess_of_settled_rates dep la c hk hτ (Readout.timing_bounds dep la c hk hR)
    (Reserved.serviceExcessRate_le dep la c hk)

section Callback

/-- A uniform fallback for the receiver charge. This is only a
finiteness bound. The opportunity and timing estimates appear below. -/
def receiverRunDebit (kn : TightKnobs ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) *
    ENNReal.ofReal (c.missed + outputPrice dep.rate kn.speedBound (EvalWeights.ofWeights c))

theorem receiverDebit_limsup_outputs_le (B : ℕ → ℕ) :
    limsup (fun j => receiverDebit dep la c L j (B j) (live dep la c hk)) atTop ≤
      receiverRunDebit dep c kn := by
  let startup := startupWeights dep c kn.speedBound
  let unitPrice := ENNReal.ofReal
    (c.missed + outputPrice dep.rate kn.speedBound (EvalWeights.ofWeights c))
  let base (p : UnifiedSpace H R) (t : Time) :=
    preCaptureCost dep startup p + unitPrice * sampleBudget dep t
  have h := limsup_lintegral_le_longRun_lintegral (P := unifiedMeasure)
    base tendsto_natCast_atTop_atTop
    (obs := fun j p => let w := unifiedWorld dep p
                       let f := (S).plays w la
                       min (cap dep c L) ((c.roughness * w.accruedOutputs
                         (settledRoughness w f (B j)) j +
                         (settledService c w f (B j) j - callbackValue dep c j p)) /
                           ENNReal.ofReal (j : ℝ)))
    (e := fun _ => 0) (Eventually.of_forall fun p j => by
      rw [add_zero]
      refine (min_le_right ..).trans (ENNReal.div_le_div_right ?_ _)
      let w := unifiedWorld dep p
      let f := (S).plays w la
      refine le_trans (add_le_add (mul_le_mul_right (settled_rough_le w f (B j) j) _)
        ((tsub_le_self ..).trans (settledService_le c w f (B j) j))) ?_
      exact outputs_le dep la c hk p j)
  simp only [limsup_const,add_zero,base,lintegral_add_right _ measurable_const,
    lintegral_const,measure_univ,mul_one] at h
  exact h.trans (budget_rate dep (preCaptureMean_ne_top dep _) ENNReal.ofReal_ne_top)

/-- The first-cover estimate includes the pairwise timing comparison.
The analytic cap on probes still applies to the entire timing cost. -/
def settledTiming (pairs : ℕ) : ℝ≥0∞ :=
  min (probeTimingRate dep la c kn pairs) (Readout.Relative.timingRate dep la c hk)

theorem settledTiming_bounds (pairs : ℕ) (hR : 0 < R) :
    TimingBound dep la c kn (settledTiming dep la c hk pairs) := by
  unfold settledTiming
  rcases min_choice (probeTimingRate dep la c kn pairs)
      (Readout.Relative.timingRate dep la c hk) with h | h
  · rw [h]
    exact probeTiming_bounds dep la c hk pairs hR
  · rw [h]
    exact Readout.Relative.timing_bounds dep la c hk hR

/-- Joint price of the settled part of betweenLoss. Both estimates of
timing include the actual first covering steps. Both service accounts
include skipped samples and the change of speed. -/
def settledRate (pairs : ℕ) : ℝ≥0∞ :=
  settledTiming dep la c hk pairs +
    min (receiverRunDebit dep c kn)
      (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
        serviceExcessRate dep la c (kn := kn))

/-- The analytic fallback contains no unestimated trajectory moments.
It is a coarse finiteness bound. -/
theorem settledRate_le (pairs : ℕ) :
    settledRate dep la c hk pairs ≤
      admittedTimingRate dep la c kn pairs + receiverRunDebit dep c kn :=
  add_le_add ((min_le_left ..).trans (probeTimingRate_le dep la c kn pairs)) (min_le_left ..)

/-- Unconditional uniform rate for the actual reductions in betweenLoss.
The prefix may contain arbitrarily many handovers. We pay for each
newly settled receiver cost at most once. -/
theorem settledBetween_rate (B : ℕ → ℕ) (hR : 0 < R)
    (pairs : ℕ) :
    limsup (fun j => settledBetween dep la c L j hk true (B j)) atTop ≤
      settledRate dep la c hk pairs := by
  refine (limsup_le_limsup (Eventually.of_forall fun j =>
    settledBetween_le dep la c L j hk true (B j))).trans ?_
  have hx := settledTiming_bounds dep la c hk pairs hR
  exact (settledDebit_joint dep la c L hk B hx).trans (add_le_add le_rfl
    (le_min (receiverDebit_limsup_outputs_le dep la c L hk B)
      (receiverDebit_limsup_le dep la c L hk B)))

/-- Apply the same rate before removing the clipping level. Future
observations and actions still belong to remainingDecisions. -/
theorem excess_le_settledRate {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) (hR : 0 < R)
    (pairs : ℕ) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      settledRate dep la c hk pairs) atTop := by
  refine (excess_le_decisions dep la c hk hτ).trans (liminf_le_liminf
    (Eventually.of_forall fun l => ?_))
  refine (limsup_le_limsup (Eventually.of_forall fun j =>
    decisionLosses_le_remaining dep la c l j hk true)).trans ?_
  exact (limsup_add_le_of_nat _ _).trans (add_le_add le_rfl
    (settledBetween_rate dep la c l hk _ hR pairs))

private theorem excess_le_receiver_limit {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) (limit : ℝ≥0∞)
    (h : ∀ l (B : ℕ → ℕ), limsup (fun j => receiverDebit dep la c l j (B j) (live dep la c hk)) atTop ≤ limit) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => residualDecisions dep la c l j hk) atTop +
      min (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
        serviceExcessRate dep la c (kn := kn)) limit) atTop := by
  refine (excess_le_decisions dep la c hk hτ).trans (liminf_le_liminf
    (Eventually.of_forall fun l => ?_))
  refine (limsup_le_limsup (Eventually.of_forall fun j =>
    decisionLosses_le_receiver dep la c l j hk)).trans ?_
  exact (limsup_add_le_of_nat _ _).trans (add_le_add le_rfl
    (le_min (receiverDebit_limsup_le dep la c l hk _) (h l _)))

/-- A finite price for the receiver component of the policy comparison.
The optimization over residual decisions is still present. -/
theorem excess_le_receiver_outputs {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => residualDecisions dep la c l j hk) atTop +
      min (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
        serviceExcessRate dep la c (kn := kn)) (receiverRunDebit dep c kn)) atTop :=
  excess_le_receiver_limit dep la c hk hτ _ (fun l => receiverDebit_limsup_outputs_le dep la c l hk)

end Callback

/-- An unconditional comparison with every admissible network policy.
The missed-sample term deducts the common callback value
before integration. The residual optimizations remain open. -/
theorem excess_le_receiver {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => residualDecisions dep la c l j hk) atTop +
      (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
        serviceExcessRate dep la c (kn := kn))) atTop := by
  exact (excess_le_receiver_outputs dep la c hk hτ).trans
    (liminf_le_liminf (Eventually.of_forall fun _ => add_le_add le_rfl (min_le_left ..)))

/-- Use the sender's reserved rows for the service component of
betweenLoss. Common disruptions stay inside the prior integral. The
price of ignoring further recoveries within the mask is bounded
by Reserved.rate_le. Timing and continuation remain in residualDecisions. -/
theorem excess_le_receiver_reserved {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => residualDecisions dep la c l j hk) atTop +
      (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
        Reserved.rate dep la c hk)) atTop :=
  (excess_le_receiver dep la c hk hτ).trans (liminf_le_liminf
    (Eventually.of_forall fun _ => add_le_add le_rfl (add_le_add le_rfl
      (Reserved.serviceExcessRate_le dep la c hk))))

/-- Use the conditional price of missed opportunities under the
receiver posterior and the cost of source skips. Timing and the effects of
a different action on later decisions remain in the comparison. -/
theorem excess_le_receiver_decisions {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => residualDecisions dep la c l j hk) atTop +
      (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
        Decision.rate dep la c hk)) atTop := by
  rw [← Decision.serviceExcessRate_eq dep la c hk]
  exact excess_le_receiver dep la c hk hτ

/-- Retain a single residual continuation loss per handover. Replace
only its companion sender decision with the paired price estimate. -/
def forecastResidual
    (f : (j : ℕ) → Policy dep la c kn → Policy dep la c kn → Prediction dep la c hk j) : ℝ≥0∞ :=
  initialLoss dep la c L n hk +
    ∑ b ∈ range (handoversThrough (AlgConfig.ofDeployment dep) n),
      (senderCharge dep la c L n hk b (f b) + residualBetween dep la c L n hk b)

theorem residual_le_forecastResidual
    (f : (j : ℕ) → Policy dep la c kn → Policy dep la c kn → Prediction dep la c hk j) :
    residualDecisions dep la c L n hk ≤ forecastResidual dep la c L n hk f :=
  add_le_add le_rfl (sum_le_sum fun b _ => add_le_add
    (senderLoss_le_charge dep la c L n hk b (f b)) le_rfl)

/-- The approximation budget is in units of cost per second. If each
of the B normalized comparisons consumes at most ε/B, the total extra
charge is at most ε at *every* horizon. This is an accuracy requirement
on a predictor, not a claim about the current delivery forecast. -/
theorem forecastResidual_le
    (f : (j : ℕ) → Policy dep la c kn → Policy dep la c kn → Prediction dep la c hk j)
    {ε : ℝ≥0∞} (hf : let B := handoversThrough (AlgConfig.ofDeployment dep) n
      ∀ j < B, pricedWithin dep la c L n hk j (f j) (ε / B)) :
    forecastResidual dep la c L n hk f ≤ residualDecisions dep la c L n hk + ε := by
  let B := handoversThrough (AlgConfig.ofDeployment dep) n
  have h : (∑ _ ∈ range B, ε / (B : ℝ≥0∞)) ≤ ε := by
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm,div_eq_mul_inv,mul_assoc]
    exact (mul_le_mul_right (ENNReal.inv_mul_le_one _) _).trans_eq (mul_one _)
  unfold forecastResidual residualDecisions
  rw [add_assoc]
  refine add_le_add le_rfl (le_trans ?_ (add_le_add le_rfl h))
  rw [← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  rw [add_right_comm]
  exact add_le_add (senderCharge_le_loss dep la c L n hk j _ (hf j (mem_range.mp hj))) le_rfl

/-- Full-prior bound for the implemented policy with arbitrary observable
forecasts, including readouts of the sender's retained state. Continuous
roughness has an analytic bound. Service excess is still an expectation. -/
theorem excess_le_receiver_forecasts {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ)
    (f : ℝ≥0 → ℕ → (j : ℕ) → Policy dep la c kn → Policy dep la c kn → Prediction dep la c hk j) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => forecastResidual dep la c l j hk (f l j)) atTop +
      (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
        serviceExcessRate dep la c (kn := kn))) atTop := by
  refine (excess_le_receiver dep la c hk hτ).trans (liminf_le_liminf
    (Eventually.of_forall fun l => add_le_add ?_ le_rfl))
  exact limsup_le_limsup (Eventually.of_forall fun j =>
    residual_le_forecastResidual dep la c l j hk (f l j))

/-! ## Predicting the actual price of lost output opportunities -/

variable (T : Time) (r : Fin R) (k b : ℕ)

/-- An estimation target for the retained sender state at handover b.
The conditional expectation is a benchmark, not a computable filter. -/
def slotPosterior : Prediction dep la c hk b where
  readout := unifiedMeasure[slotLoss dep la c (kn := kn) T r k | memory dep la c hk b]
  observable := (show StronglyMeasurable[memory dep la c hk b] _ from
    stronglyMeasurable_condExp).mono (memory_le dep la c hk b)
  square := (slotLoss_memLp dep la c (kn := kn) T r k).condExp (by norm_num)

theorem slotReadout_mse (f : Prediction dep la c hk b)
    (hf : StronglyMeasurable[memory dep la c hk b] f.readout) :
    let x := slotLoss dep la c (kn := kn) T r k
    let h := unifiedMeasure[x | information dep la c hk b]
    let z := (slotPosterior dep la c hk T r k b).readout
    mse x f.readout = mse x h + mse h z + mse z f.readout := by
  intro x h z
  have he := readout_mse dep la c hk b (slotLoss_memLp dep la c (kn := kn) T r k) f hf
  change mse x f.readout - mse x h = mse h z + mse z f.readout at he
  linarith only [he]

/-- A fixed output slot can contribute at most one miss, and
nothing when it is outside the horizon. Cap even a poor predictor by
that unconditional allowance so a constant forecast on an infinite
tail of unscored slots cannot produce infinite error. -/
def slotAllowance : ℝ≥0∞ :=
  ∫⁻ p, if ((unifiedWorld dep p).speaker r).out k < T then
    (c.missed : ℝ≥0∞) else 0 ∂unifiedMeasure

def slotEstimate (f : Prediction dep la c hk b) : ℝ≥0∞ :=
  min (slotAllowance dep c T r k) (ENNReal.ofReal
    ((∫ p, f.readout p ∂unifiedMeasure) +
      Real.sqrt (mse (slotPosterior dep la c hk T r k b).readout f.readout)))

private theorem slotPosterior_mean :
    (∫ p, (slotPosterior dep la c hk T r k b).readout p ∂unifiedMeasure) =
      ∫ p, slotLoss dep la c (kn := kn) T r k p ∂unifiedMeasure :=
  integral_condExp ((memory_le dep la c hk b).trans (information_le dep la c hk b))

theorem slotEstimate_ge (f : Prediction dep la c hk b) :
    ENNReal.ofReal (∫ p, slotLoss dep la c (kn := kn) T r k p ∂unifiedMeasure) ≤
      slotEstimate dep la c hk T r k b f := by
  refine le_min ?_ ?_
  · rw [ofReal_integral_eq_lintegral_ofReal
      ((slotLoss_memLp dep la c (kn := kn) T r k).integrable (by norm_num))
      (Eventually.of_forall fun p => (slotLoss_mem dep la c (kn := kn) T r k p).1)]
    refine lintegral_mono fun p => ?_
    split
    · have h := (slotLoss_mem dep la c (kn := kn) T r k p).2
      simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal h
    · rename_i h
      have hn : speakerSampleCount dep p r T ≤ k :=
        Nat.find_min' (exists_out_ge dep p r T) (le_of_not_gt h)
      simp only [slotLoss,ite_eq_right (not_lt.mpr hn),ENNReal.ofReal_zero,le_refl]
  · apply ENNReal.ofReal_le_ofReal
    have h := (abs_le.mp (prediction_mean_error dep la c hk b _ f
      (slotPosterior dep la c hk T r k b) (slotPosterior_mean dep la c hk T r k b))).2
    exact sub_le_iff_le_add'.mp h

theorem slotEstimate_posterior :
    slotEstimate dep la c hk T r k b (slotPosterior dep la c hk T r k b) =
      ENNReal.ofReal (∫ p, slotLoss dep la c (kn := kn) T r k p ∂unifiedMeasure) := by
  refine le_antisymm ((min_le_right ..).trans ?_) (slotEstimate_ge dep la c hk T r k b _)
  simp [mse,slotPosterior_mean]

/-- The index of the information used to predict each slot is chosen
in advance. The assessment includes unplayed slots and the whole prior.
Restart skips stay at their own price. -/
def estimatedServiceRate (handover : Fin R → ℕ → ℕ)
    (f : Time → (i : Fin R) → (j : ℕ) → Prediction dep la c hk (handover i j)) : ℝ≥0∞ :=
  longRun fun t =>
    (R : ℝ≥0∞)⁻¹ * (∑ i, ∑' j, slotEstimate dep la c hk t i j (handover i j) (f t i j)) +
    ∫⁻ p, skipPrefix dep la c (kn := kn) t p ∂unifiedMeasure

theorem serviceExcessRate_le_estimate (handover : Fin R → ℕ → ℕ)
    (f : Time → (i : Fin R) → (j : ℕ) → Prediction dep la c hk (handover i j)) :
    serviceExcessRate dep la c (kn := kn) ≤ estimatedServiceRate dep la c hk handover f := by
  rw [serviceExcessRate_eq dep la c hk]
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  dsimp only
  rw [receiverLossPrefix_integral]
  exact add_le_add (mul_le_mul_right (sum_le_sum fun i _ =>
    tsum_le_tsum fun j => slotEstimate_ge dep la c hk t i j _ _) _) le_rfl

theorem estimatedServiceRate_posterior (handover : Fin R → ℕ → ℕ) :
    estimatedServiceRate dep la c hk handover
      (fun t i j => slotPosterior dep la c hk t i j (handover i j)) =
    serviceExcessRate dep la c (kn := kn) := by
  rw [serviceExcessRate_eq dep la c hk]
  simp only [estimatedServiceRate,slotEstimate_posterior,receiverLossPrefix_integral]

/-- Only the delivery test is exchanged. Keep late callbacks, stale
clocks, failed admission, timing, buffer and restart rejections in
their original slots. The grid receipt test may require a later
arrival. It is a price of a recorded action, never an observation. -/
def gridClosed (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : Bool :=
  (receiverClosed dep la c hk p r k && !missingWindow dep la c hk p r k) ||
    !(outputService dep la c hk p r k).grid

/-- For a remote speaker the differences are precisely early requests
and the slack that would turn a grid miss into an actual play. A
timing rejection cannot collect that slack. -/
theorem gridClosed_remote (p : UnifiedSpace H R) (r : Fin R) (k : ℕ)
    (hr : dep.host r ≠ dep.sender) :
    let a := receiverClosed dep la c hk p r k
    let b := gridClosed dep la c hk p r k
    let s := outputService dep la c hk p r k
    (a && !b).toNat = s.early ∧ (b && !a).toNat = (if a then 0 else s.slack) := by
  have h : missingWindow dep la c hk p r k → receiverClosed dep la c hk p r k := by
    intro h
    rw [receiverClosed,(missingWindow_iff dep la c hk p r k).mp h]
    rfl
  simp only [gridClosed,missingWindow,ite_eq_right hr] at h ⊢
  generalize outputService dep la c hk p r k = s at *
  generalize receiverClosed dep la c hk p r k = a at *
  rcases s with ⟨g,t,i⟩
  cases a <;> cases g <;> cases t <;> first | exact ⟨rfl,rfl⟩ | exact absurd (h rfl) Bool.false_ne_true

/-- Check the same grid-priced requests by the earliest callback
permitted by the hardware contract and the physical clock envelope. -/
def floorClosed (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : Bool :=
  (receiverClosed dep la c hk p r k && !missingWindow dep la c hk p r k) ||
    decide (0 < (scheduledService dep la c hk p r k).upper)

theorem floorClosed_of_closed (p : UnifiedSpace H R) (r : Fin R) (k : ℕ)
    (h : receiverClosed dep la c hk p r k) : floorClosed dep la c hk p r k := by
  rw [floorClosed,h,Bool.true_and]
  by_cases h' : missingWindow dep la c hk p r k
  · have ht : (outputCheck dep la c hk p r k).delivery = 1 := by
      rw [(missingWindow_iff dep la c hk p r k).mp h']
      rfl
    have he : 0 < (scheduledService dep la c hk p r k).upper :=
      lt_of_lt_of_le (show 0 < (outputCheck dep la c hk p r k).delivery by rw [ht]; exact Nat.zero_lt_one)
        ((outputService_delivery_bounds dep la c hk p r k).2.trans
          (outputService_le_scheduled dep la c hk p r k))
    rw [decide_eq_true he,Bool.or_true]
  · rw [Bool.eq_false_iff.mpr h',Bool.not_false,Bool.true_or]

/-- Value the selected deadlines at the actual source positions and
speed-limited fallback requests. Union the grid with known failures
before comparing it with the conservative hardware schedule. -/
def deadlinePrice (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  let a := receiverClosed dep la c hk p r
  let b := gridClosed dep la c hk p r
  min (Gap.optimum c.missed (fun k => a k || b k) K)
    (Gap.optimum c.missed (floorClosed dep la c hk p r) K)

def deadlineService (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  let w := unifiedWorld dep p
  deadlinePrice dep la c hk p r K - Gap.optimum c.missed (callbackClosed (w.speaker r)) K +
    c.missed * Gap.skips K ((S).plays w la r)

def deadlineWidth (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  deadlinePrice dep la c hk p r K - Gap.optimum c.missed (receiverClosed dep la c hk p r) K

/-- Both pricing tests cover actual closures. The entire excess is
the charge for extra closures on the cheaper prefix. -/
theorem deadlineService_bounds (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    deadlineService dep la c hk p r K - receiverLossAt dep la c hk p r K ∈
      Set.Icc 0 (deadlineWidth dep la c hk p r K) := by
  simp only [deadlineService,receiverLossAt,opportunityLoss,deadlineWidth,
    add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]
  refine ⟨sub_nonneg.mpr (le_min (Gap.optimum_mono K c.missed.coe_nonneg ?_)
    (Gap.optimum_mono K c.missed.coe_nonneg (floorClosed_of_closed dep la c hk p r))),le_rfl⟩
  intro k h
  rw [h,Bool.true_or]

omit [Fintype H] in
private theorem servicePriceRate_mono {f g : UnifiedSpace H R → Fin R → ℕ → ℝ}
    (h : ∀ p r k, f p r k ≤ g p r k) : servicePriceRate dep f ≤ servicePriceRate dep g :=
  limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
    (lintegral_mono fun p => mul_le_mul_right (sum_le_sum fun r _ =>
      ENNReal.ofReal_le_ofReal (h p r _)) _) _)

/-- Remove only the startup part of the decision error. Its random
prefix has finite mean under the entire world prior. The remaining
account includes the physical deadlines, timing, motion, cache
and skipped frames on the same sequence of requests. -/
theorem serviceExcessRate_positions :
    serviceExcessRate dep la c (kn := kn) =
      servicePriceRate dep (Position.recurring dep la c hk) := by
  rw [serviceExcessRate_eq dep la c hk]
  apply le_antisymm
  · let fee := c.missed
    let e (p : UnifiedSpace H R) := (fee : ℝ≥0∞) * startupAllowance dep la c kn p
    have he : (∫⁻ p, e p ∂unifiedMeasure) ≠ ⊤ := by
      unfold e
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (startupAllowance_finite dep la c kn)
    unfold servicePriceRate
    conv_rhs => rw [← one_mul (longRun _),← ENNReal.coe_one]
    apply longRun_le_mul_add he
    intro t
    rw [ENNReal.coe_one,one_mul,← lintegral_add_left
      (show Measurable e from measurable_const.mul (measurable_startupAllowance dep la c kn))]
    refine lintegral_mono fun p => ?_
    refine le_trans ?_ (add_le_add (mul_le_mul_right (startupOutputs_le dep la c hk t p)
      (fee : ℝ≥0∞)) le_rfl)
    rw [startupOutputs,World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep p t),
      mul_left_comm (fee : ℝ≥0∞),mul_sum _ _ (fee : ℝ≥0∞),← mul_add,← sum_add_distrib]
    refine mul_le_mul_right (sum_le_sum fun r _ => ?_) _
    have h := (Position.recurring_bounds dep la c hk p r (speakerSampleCount dep p r t)).2
    refine (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp h)).trans
      ((ENNReal.ofReal_add_le ..).trans_eq ?_)
    rw [ENNReal.ofReal_mul c.missed.coe_nonneg,
      ENNReal.ofReal_coe_nnreal,← Nat.cast_sum,ENNReal.ofReal_natCast,Nat.cast_sum]
    rfl
  · exact servicePriceRate_mono dep (g := receiverLossAt dep la c hk)
      (fun p r k => sub_nonneg.mp (Position.recurring_bounds dep la c hk p r k).1)

/-- The coefficient of each receiver decision comes from the actual
position set, with no renewal assumption. The residual includes any
effect of changing today's action on tomorrow's state. -/
theorem excess_le_receiver_positions {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => residualDecisions dep la c l j hk) atTop +
      (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
        servicePriceRate dep (Position.recurring dep la c hk))) atTop := by
  rw [← serviceExcessRate_positions dep la c hk]
  exact excess_le_receiver dep la c hk hτ

/-- Price the service part of betweenLoss by the actual actuator
constraints, the comparison with a feasible local decision, and the
portion of the erasure error that remains. The run bound is also
available. Timing and future consequences stay in residualDecisions. -/
theorem excess_le_receiver_choices {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => residualDecisions dep la c l j hk) atTop +
      min (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
        servicePriceRate dep (SlotChoice.bill dep la c hk)) (receiverRunDebit dep c kn)) atTop := by
  rw [← SlotChoice.serviceExcessRate_eq_bill dep la c hk]
  exact excess_le_receiver_outputs dep la c hk hτ

private theorem servicePriceRate_bounds (f e : UnifiedSpace H R → Fin R → ℕ → ℝ)
    (h : ∀ p r K, f p r K - receiverLossAt dep la c hk p r K ∈ Set.Icc 0 (e p r K)) :
    servicePriceRate dep f ∈ Set.Icc (serviceExcessRate dep la c (kn := kn))
      (serviceExcessRate dep la c (kn := kn) + servicePriceRate dep e) := by
  constructor
  · rw [serviceExcessRate_eq dep la c hk]
    exact servicePriceRate_mono dep (f := receiverLossAt dep la c hk)
      (fun p r k => sub_nonneg.mp (h p r k).1)
  unfold servicePriceRate serviceExcessRate
  refine le_trans ?_ (longRun_add_le _ _)
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  dsimp only
  rw [← lintegral_add_left (serviceExcess_measurable dep la c (kn := kn) t)]
  refine lintegral_mono fun p => ?_
  rw [serviceExcess_eq dep la c hk]
  unfold receiverLossPrefix
  rw [← mul_add,← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun r _ => ?_) _
  have he := (h p r (speakerSampleCount dep p r t)).2
  exact (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp he)).trans (ENNReal.ofReal_add_le ..)

def deadlineRate : ℝ≥0∞ := servicePriceRate dep (deadlineService dep la c hk)

def deadlineErrorRate : ℝ≥0∞ := servicePriceRate dep (deadlineWidth dep la c hk)

/-- Full-prior comparison on the same prefix and sample counts.
A positive density of deadline errors remains a rate term. -/
theorem deadlineRate_bounds :
    deadlineRate dep la c hk ∈ Set.Icc (serviceExcessRate dep la c (kn := kn))
      (serviceExcessRate dep la c (kn := kn) + deadlineErrorRate dep la c hk) :=
  servicePriceRate_bounds dep la c hk _ _ (deadlineService_bounds dep la c hk)

/-- The part of the schedule charge in excess of actual delivery
failures. A local receipt tied with a request can count here. -/
def deadlineExtra (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : ℕ :=
  (scheduledService dep la c hk p r k).upper - (outputCheck dep la c hk p r k).delivery

private theorem extra_pos (p : UnifiedSpace H R) (r : Fin R) (k : ℕ)
    (hu : floorClosed dep la c hk p r k) (ha : receiverClosed dep la c hk p r k = false) :
    0 < deadlineExtra dep la c hk p r k := by
  rw [floorClosed,ha,Bool.false_and,Bool.false_or,decide_eq_true_eq] at hu
  have hz : (outputCheck dep la c hk p r k).delivery = 0 := by
    rw [receiverClosed] at ha
    cases hv : outputCheck dep la c hk p r k with
    | fresh q =>
      cases q with
      | none => rfl
      | some y => rw [hv] at ha; contradiction
    | _ => rfl
  rw [deadlineExtra,hz,Nat.sub_zero]
  exact hu

/-- Extra deadline closures cost at most the missed-sample price each. -/
theorem deadlineWidth_le_extra (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    deadlineWidth dep la c hk p r K ≤
      (c.missed : ℝ) * ∑ k ∈ range K, (deadlineExtra dep la c hk p r k : ℝ) := by
  unfold deadlineWidth deadlinePrice
  refine (sub_le_sub (min_le_right ..) le_rfl).trans ?_
  rw [Gap.optimum,Gap.optimum,← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ c.missed.coe_nonneg
  rw [Gap.occurrences,Gap.occurrences,← sum_sub_distrib]
  refine sum_le_sum fun k _ => ?_
  by_cases hu : floorClosed dep la c hk p r k
  · rw [ite_eq_left hu]
    by_cases ha : receiverClosed dep la c hk p r k
    · rw [ite_eq_left ha,sub_self]
      exact Nat.cast_nonneg _
    · rw [ite_eq_right ha,sub_zero]
      exact_mod_cast Nat.succ_le_of_lt (extra_pos dep la c hk p r k hu (Bool.eq_false_iff.mpr ha))
  · rw [ite_eq_right hu]
    split <;> have := Nat.cast_nonneg (α := ℝ) (deadlineExtra dep la c hk p r k) <;> linarith

/-- No repeated fee for rolling the command history. In particular
sublinear expected extra closures give zero transfer error. The full
prior rate of those extra closures is still a quantity to bound. -/
theorem deadlineErrorRate_le_extra :
    deadlineErrorRate dep la c hk ≤
      ((c.missed : ℝ≥0) : ℝ≥0∞) * inputRate dep (deadlineExtra dep la c hk) := by
  let fee := c.missed
  unfold inputRate
  refine le_trans ?_ (longRun_const_mul_le (a := (fee : ℝ≥0∞)) ENNReal.coe_ne_top _)
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono fun p => ?_
  rw [World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep p t),
    mul_left_comm (fee : ℝ≥0∞),mul_sum _ _ (fee : ℝ≥0∞)]
  refine mul_le_mul_right (sum_le_sum fun r _ => ?_) _
  have h := deadlineWidth_le_extra dep la c hk p r (speakerSampleCount dep p r t)
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_mul c.missed.coe_nonneg,
    ENNReal.ofReal_coe_nnreal,← Nat.cast_sum,ENNReal.ofReal_natCast, Nat.cast_sum]
  rfl

/-! ## Separating predictable service error from counting noise

Use the receiver's play/mute history as a statistical benchmark.
The controller has no access to hidden clock data.
No independence or stationarity of successive events is needed. -/

namespace Playback

local notation "Y" => scoredMute dep la c (kn := kn) T r

/-- Only earlier scored mutes are observed. The random number of
outputs before T is not given. -/
@[instance_reducible] def history (kn : TightKnobs ℝ) (T : Time) (r : Fin R) (k : ℕ) :
    MeasurableSpace (UnifiedSpace H R) :=
    ⨆ i < k, MeasurableSpace.comap (scoredMute dep la c (kn := kn) T r i) inferInstance

local notation "F" => history dep la c kn T r

theorem history_le : (F) k ≤ Prod.instMeasurableSpace :=
    (iSup_le fun i => iSup_le fun _ => (measurable_scoredMute dep la c (kn := kn) T r i).comap_le)

omit [Fintype H] in
private theorem history_mono : Monotone (F) :=
  fun _ _ h =>
    (iSup_le fun i => iSup_le fun hi =>
      le_iSup_of_le i (le_iSup_of_le (lt_of_lt_of_le hi h) le_rfl))

/-- Conditional probability of a mute at a particular output.
This conditional expectation is used only for the comparison. -/
def posterior (kn : TightKnobs ℝ) (T : Time) (r : Fin R) (k : ℕ) : UnifiedSpace H R → ℝ :=
  unifiedMeasure[scoredMute dep la c (kn := kn) T r k | history dep la c kn T r k]

local notation "P" => posterior dep la c kn T r

private theorem event_sq : MemLp ((Y) k) 2 unifiedMeasure := by
  have hm := measurable_scoredMute dep la c (kn := kn) T r k
  refine MemLp.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
  simp only [scoredMute]
  split <;> norm_num

/-- Signed cumulative count error. -/
def noise (kn : TightKnobs ℝ) (T : Time) (r : Fin R) (N : ℕ) (p : UnifiedSpace H R) : ℝ :=
  ∑ i ∈ range N, (scoredMute dep la c (kn := kn) T r i p - posterior dep la c kn T r i p)

local notation "errSum" => noise dep la c kn T r

private theorem noise_sq (N : ℕ) : MemLp ((errSum) N) 2 unifiedMeasure :=
  memLp_finsetSum (range N) (f := fun i => (Y) i - (P) i) fun i _ =>
    let h := event_sq dep la c (kn := kn) T r i
    h.sub (h.condExp (by norm_num))

omit [Fintype H] in
private theorem noise_known (N : ℕ) : StronglyMeasurable[(F) N] ((errSum) N) := by
  refine Finset.stronglyMeasurable_fun_sum (range N) (f := fun i => (Y) i - (P) i) ?_
  intro i hi
  have h := mem_range.mp hi
  have hm : MeasurableSpace.comap ((Y) i) inferInstance ≤ (F) N :=
    le_iSup_of_le i (le_iSup_of_le h le_rfl)
  have hy := (comap_measurable ((Y) i)).mono hm le_rfl
  exact hy.stronglyMeasurable.sub
    ((show StronglyMeasurable[(F) i] ((P) i) from stronglyMeasurable_condExp).mono
      (history_mono dep la c (kn := kn) T r h.le))

/-- Cross terms vanish because each earlier innovation is known at
the next prediction. The variance accumulates once per event. -/
theorem noise_mse (N : ℕ) :
    (∫ p, ((errSum) N p)^2 ∂unifiedMeasure) = ∑ i ∈ range N, mse ((Y) i) ((P) i) := by
  induction N with
  | zero => simp [noise]
  | succ n ih =>
    have hn := noise_sq dep la c (kn := kn) T r n
    have hy := event_sq dep la c (kn := kn) T r n
    have hp : MemLp ((P) n) 2 unifiedMeasure := hy.condExp (by norm_num)
    have hm : StronglyMeasurable[(F) n] ((P) n) := stronglyMeasurable_condExp
    have he := projection_mse (history_le dep la c (kn := kn) T r n) hy
      (hm.sub (noise_known dep la c (kn := kn) T r n)) (hp.sub hn)
    change mse ((Y) n) ((P) n - (errSum) n) = mse ((Y) n) ((P) n) + mse ((P) n) ((P) n - (errSum) n) at he
    rw [sum_range_succ,← ih,add_comm _ (mse _ _)]
    have h1 : mse ((P) n) ((P) n - (errSum) n) = ∫ p, ((errSum) n p)^2 ∂unifiedMeasure := by
      simp only [mse,Pi.sub_apply,sub_sub_cancel]
    rw [← h1,← he]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [noise,sum_range_succ,Pi.sub_apply]
    ring

/-- For these binary targets the expected count controls the entire
variance. This can be much smaller than the number of output slots. -/
theorem noise_variance_le (N : ℕ) :
    (∫ p, ((errSum) N p)^2 ∂unifiedMeasure) ≤ ∑ i ∈ range N, ∫ p, (Y) i p ∂unifiedMeasure := by
  rw [noise_mse]
  refine sum_le_sum fun i _ => ?_
  have hy := event_sq dep la c (kn := kn) T r i
  have he := projection_mse (history_le dep la c (kn := kn) T r i) hy
    (y := fun _ => 0) stronglyMeasurable_const (memLp_const _)
  have hz : 0 ≤ mse ((P) i) (fun _ => 0) := integral_nonneg fun _ => sq_nonneg _
  refine (le_add_of_nonneg_right hz).trans_eq (he.symm.trans ?_)
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [scoredMute,sub_zero]
  split <;> norm_num

/-- Expected absolute error in the posted units for one speaker.
The expected count controls the noise even under regime changes. -/
theorem noise_price (N : ℕ) :
    (∫⁻ p, ENNReal.ofReal ((c.missed : ℝ) * ‖(errSum) N p‖) ∂unifiedMeasure) ≤
      ENNReal.ofReal ((c.missed : ℝ) *
        Real.sqrt (∑ i ∈ range N, ∫ p, (Y) i p ∂unifiedMeasure)) := by
  have hn := (noise_sq dep la c (kn := kn) T r N).norm
  have hi := (hn.integrable (by norm_num)).const_mul (c.missed : ℝ)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ => mul_nonneg c.missed.coe_nonneg (norm_nonneg _)),
    integral_const_mul]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    ((mean_le_rms _ hn).trans (Real.sqrt_le_sqrt ?_)) c.missed.coe_nonneg)
  simp only [Real.norm_eq_abs,sq_abs]
  exact noise_variance_le dep la c (kn := kn) T r N

private theorem noise_price_le (N : ℕ) :
    (∫⁻ p, ENNReal.ofReal ((c.missed : ℝ) * ‖(errSum) N p‖) ∂unifiedMeasure) ≤
      ENNReal.ofReal ((c.missed : ℝ) * Real.sqrt N) := by
  refine (noise_price dep la c (kn := kn) T r N).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) c.missed.coe_nonneg))
  refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => ?_).trans_eq (by simp)
  refine (integral_mono ((event_sq dep la c (kn := kn) T r i).integrable (by norm_num))
    (integrable_const (1 : ℝ)) ?_).trans_eq (by simp)
  intro p
  simp only [scoredMute]
  split <;> norm_num

private theorem noise_measurable (N : ℕ) :
    Measurable fun p => ENNReal.ofReal ((c.missed : ℝ) * ‖(errSum) N p‖) :=
  (measurable_const.mul ((noise_known dep la c (kn := kn) T r N).mono
    (history_le dep la c (kn := kn) T r N)).measurable.norm).ennreal_ofReal

/-- Outputs predating capture are silent at the device. -/
def initial (T : Time) (r : Fin R) (p : UnifiedSpace H R) : ℝ :=
  (min (speakerSampleCount dep p r 0) (speakerSampleCount dep p r T) : ℕ)

def realized (T : Time) (r : Fin R) (p : UnifiedSpace H R) : ℝ :=
  let closed := receiverClosed dep la c hk p r
  let K := speakerSampleCount dep p r T
  Gap.optimum c.missed closed K

/-- The sum of conditional prices on the same output indices. This is
a statistical target. The sender sees neither this sum nor the future. -/
def predicted (kn : TightKnobs ℝ) (T : Time) (r : Fin R) (p : UnifiedSpace H R) : ℝ :=
  (c.missed : ℝ) * (initial dep T r p +
    ∑ i ∈ range (sampleBudget dep T), posterior dep la c kn T r i p)

theorem price_difference (p : UnifiedSpace H R) :
    |realized dep la c hk T r p - predicted dep la c kn T r p| =
      (c.missed : ℝ) * ‖(errSum) (sampleBudget dep T) p‖ := by
  have hs : realized dep la c hk T r p = (c.missed : ℝ) * (initial dep T r p +
      ∑ i ∈ range (sampleBudget dep T), (Y) i p) := by
    have h := speaker_count_le_budget dep p r T
    exact congrArg (fun v => (c.missed : ℝ) * v) (scoredMute_sum dep la c hk T p r h).symm
  rw [hs,predicted,noise,sum_sub_distrib,← mul_sub,add_sub_add_left_eq_sub,abs_mul,
    abs_of_nonneg c.missed.coe_nonneg,Real.norm_eq_abs]

/-- Same order as the receiver rate, with the decision and the
realization on the same path before taking the prior integral. -/
def pricePrefix (f : Time → Fin R → UnifiedSpace H R → ℝ) (T : Time) : ℝ≥0∞ :=
  ∫⁻ p, (R : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (f T i p) ∂unifiedMeasure

private theorem price_prefix_le {f g : Time → Fin R → UnifiedSpace H R → ℝ}
    (h : ∀ t i p, f t i p - g t i p ≤ |realized dep la c hk t i p - predicted dep la c kn t i p|) :
    pricePrefix f T ≤ pricePrefix g T +
      ENNReal.ofReal ((c.missed : ℝ) * Real.sqrt (sampleBudget dep T)) := by
  let N := sampleBudget dep T
  let e (i : Fin R) (p : UnifiedSpace H R) :=
    ENNReal.ofReal ((c.missed : ℝ) * ‖noise dep la c kn T i N p‖)
  have hm (i : Fin R) : Measurable (e i) := noise_measurable dep la c (kn := kn) T i N
  have hs : Measurable fun p => ∑ i, e i p := Finset.measurable_sum _ fun i _ => hm i
  have hi : (∫⁻ p, (R : ℝ≥0∞)⁻¹ * ∑ i, e i p ∂unifiedMeasure) ≤
      ENNReal.ofReal ((c.missed : ℝ) * Real.sqrt N) := by
    rw [lintegral_const_mul _ hs,lintegral_finsetSum _ (fun i _ => hm i)]
    refine (mul_le_mul_right (sum_le_sum fun i _ =>
      noise_price_le dep la c (kn := kn) T i N) _).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
    exact (mul_le_mul_left (ENNReal.inv_mul_le_one _) _).trans_eq (one_mul _)
  refine le_trans ?_ (add_le_add le_rfl hi)
  have hsum : Measurable fun p => (R : ℝ≥0∞)⁻¹ * ∑ i, e i p := measurable_const.mul hs
  unfold pricePrefix
  rw [← lintegral_add_right _ hsum]
  refine lintegral_mono fun p => ?_
  rw [← mul_add,← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun i _ => ?_) _
  have hu := (h T i p).trans_eq (price_difference dep la c hk T i p)
  exact (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp hu)).trans (ENNReal.ofReal_add_le ..)

omit [Fintype H] [DecidableEq H] pop in
private theorem noise_vanishes :
    longRun (fun t => ENNReal.ofReal
      ((c.missed : ℝ) * Real.sqrt (sampleBudget dep t))) = 0 := by
  let a := dep.rate * Real.exp maxClockLogRate
  let d := (c.missed : ℝ)
  have ha : 0 ≤ a := mul_nonneg dep.rate_pos.le (Real.exp_pos _).le
  have hd : 0 ≤ d := c.missed.coe_nonneg
  have ht : Tendsto (fun t : ℝ => d * Real.sqrt (a+1) / Real.sqrt t) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have hu : Tendsto (fun t : ℝ => ENNReal.ofReal (d * Real.sqrt (a+1) / Real.sqrt t))
      atTop (nhds 0) := by
    simpa only [ENNReal.ofReal_zero] using! (ENNReal.continuous_ofReal.tendsto 0).comp ht
  refine le_antisymm ((limsup_le_limsup ?_).trans_eq hu.limsup_eq) zero_le
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
  have hp : 0 < t := zero_lt_one.trans_le ht1
  have hN : (sampleBudget dep t : ℝ) ≤ (a+1)*t := by
    rw [add_mul,one_mul]
    exact (Nat.ceil_lt_add_one (mul_nonneg ha hp.le)).le.trans (add_le_add le_rfl ht1)
  rw [← ENNReal.ofReal_div_of_pos hp]
  apply ENNReal.ofReal_le_ofReal
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt hN) hd) hp.le).trans_eq ?_
  rw [Real.sqrt_mul (by positivity),← mul_assoc]
  exact (div_eq_div_iff hp.ne' (Real.sqrt_pos.mpr hp).ne').mpr
    (by rw [mul_assoc,Real.mul_self_sqrt hp.le])

private theorem rate_le {f g : Time → Fin R → UnifiedSpace H R → ℝ}
    (h : ∀ t i p, f t i p - g t i p ≤ |realized dep la c hk t i p - predicted dep la c kn t i p|) :
    longRun (pricePrefix f) ≤ longRun (pricePrefix g) := by
  refine le_trans ?_ ((longRun_add_le (pricePrefix g)
    (fun t => ENNReal.ofReal ((c.missed : ℝ) * Real.sqrt (sampleBudget dep t)))).trans_eq
    (by rw [noise_vanishes,add_zero]))
  exact limsup_le_limsup (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (price_prefix_le dep la c hk t h) _)

/-- Other charges can depend on the entire trajectory. -/
private theorem swap (price : Time → Fin R → UnifiedSpace H R → ℝ → ℝ)
    (h : ∀ t i p x y, |price t i p x - price t i p y| ≤ |x-y|) :
    longRun (pricePrefix fun t i p => price t i p (realized dep la c hk t i p)) =
      longRun (pricePrefix fun t i p => price t i p (predicted dep la c kn t i p)) := by
  have hs t i p := abs_sub_le_iff.mp (h t i p (realized dep la c hk t i p)
    (predicted dep la c kn t i p))
  exact le_antisymm (rate_le dep la c hk fun t i p => (hs t i p).1)
    (rate_le dep la c hk fun t i p => (hs t i p).2)

/-- A one-Lipschitz prefix price can use the posterior sum in place
of the realized cost of mutes. Coverage, deadlines and debit
caps may be correlated with the entire sequence of innovations. -/
theorem rate_eq (price : UnifiedSpace H R → Fin R → ℕ → ℝ → ℝ)
    (h : ∀ p i K x y, |price p i K x - price p i K y| ≤ |x-y|) :
    servicePriceRate dep (fun p i K => price p i K
      (Gap.optimum c.missed (receiverClosed dep la c hk p i) K)) =
      longRun (pricePrefix fun t i p =>
        price p i (speakerSampleCount dep p i t) (predicted dep la c kn t i p)) := by
  exact swap dep la c hk
    (fun t i p => price p i (speakerSampleCount dep p i t)) (fun _ i p => h p i _)

/-- Deduct the compulsory callback floor and keep the charge for
skipped source frames at restarts. -/
def excess (kn : TightKnobs ℝ) (T : Time) (r : Fin R) (p : UnifiedSpace H R)
    (mutes : ℝ) : ℝ :=
  let w := unifiedWorld dep p
  let K := speakerSampleCount dep p r T
  mutes -
    Gap.optimum c.missed (callbackClosed (w.speaker r)) K +
    c.missed * Gap.skips K ((unifiedTightSolution dep la c kn).plays w la r)

def posteriorExcessRate (kn : TightKnobs ℝ) : ℝ≥0∞ :=
  longRun (pricePrefix fun t i p =>
    excess dep la c kn t i p (predicted dep la c kn t i p))

include hk in
/-- Exact receiver contribution removed from betweenLoss. Counting
noise costs zero in the long-run comparison.
This leaves the conditional probabilities themselves to be bounded. -/
theorem serviceExcessRate_eq_posterior :
    serviceExcessRate dep la c (kn := kn) = posteriorExcessRate dep la c kn := by
  rw [serviceExcessRate_eq dep la c hk]
  exact swap dep la c hk (excess dep la c kn) fun _ _ _ _ _ => by
    simp only [excess,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right,le_refl]

end Playback

end Handover
end Unisono.Solutions.Tight.Bellman
