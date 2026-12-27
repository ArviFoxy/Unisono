-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Overflow
public import Unisono.Bellman.Availability
public import Unisono.Solutions.Adaptive.UnifiedTightProbCore
public import Unisono.Model.Regulation

/-!
# Receiver decisions in the network Bellman comparison

One nominal step uses a quadratic continuation. Actual incurred roughness
uses the two device clocks. The comparison with all causal policies needs
a single charge for settled speed changes, missed samples and interruptions
above the common play/mute floor, plus the residual continuation loss.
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
    {x y v target : ℝ} {k : ℕ}
    (hstep : (playSampleStep u ctrl guard target (some (k,x,v)) (k+1)).2 = some y) :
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
    {x y v target : ℝ} {k : ℕ}
    (hstep : (playSampleStep u ctrl guard target (some (k,x,v)) (k+1)).2 = some y)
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
    {x y v target : ℝ} {k : ℕ}
    (hstep : (playSampleStep u ctrl guard target (some (k,x,v)) (k+1)).2 = some y)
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

end Regulation

section Handover

variable [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) (L : ℝ≥0) (n : ℕ)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

local notation "S" => unifiedTightSolution dep la c kn

/-- The next continuous step already ends by this handover. Every
endpoint needed to evaluate this part of the six-term score is fixed.
The last step before a gap remains in the continuation account. -/
def settledSmooth (w : World H R) (f : Fin R → ℕ → Option ℝ) (b : ℕ)
    (r : Fin R) (k : ℕ) : ℝ≥0∞ :=
  if (w.speaker r).out (k+2) ≤ w.source.handed b ∧ PlaysContinuously (f r) (k+1)
  then smoothRoughness w f r k else 0

omit [DecidableEq H] pop in
private theorem settledSmooth_le (w : World H R) (f : Fin R → ℕ → Option ℝ) (b : ℕ)
    (r : Fin R) (k : ℕ) : settledSmooth w f b r k ≤ smoothRoughness w f r k := by
  unfold settledSmooth
  split
  · exact le_rfl
  · exact zero_le

omit [DecidableEq H] pop in
private theorem output_mono (w : World H R) {x y : Fin R → ℕ → ℝ≥0∞}
    (h : ∀ r k, x r k ≤ y r k) (T : Time) :
    w.accruedOutputs x T ≤ w.accruedOutputs y T := by
  refine mul_le_mul_right (sum_le_sum fun r _ => tsum_le_tsum fun k => ?_) _
  split
  · exact h _ _
  · exact le_rfl

/-- A miss is known at k. A break is booked at k but only known at
k+1. Hold back the latter until both endpoints are fixed. -/
def settledService (w : World H R) (f : Fin R → ℕ → Option ℝ) (b : ℕ) (T : Time) : ℝ≥0∞ :=
  c.missed * w.accruedOutputs (fun r k =>
    if (w.speaker r).out k ≤ w.source.handed b then (missedAt (f r) k : ℝ≥0∞) else 0) T +
  c.discontinuities * w.accruedOutputs (fun r k =>
    if (w.speaker r).out (k+1) ≤ w.source.handed b then (discontinuityAt (f r) k : ℝ≥0∞) else 0) T

omit [DecidableEq H] pop in
private theorem settledService_le (w : World H R) (f : Fin R → ℕ → Option ℝ) (b : ℕ) (T : Time) :
    settledService c w f b T ≤ serviceCost c w f T := by
  refine add_le_add (mul_le_mul_right (output_mono w (fun r k => ?_) _) _)
    (mul_le_mul_right (output_mono w (fun r k => ?_) _) _) <;>
    split <;> first | exact le_rfl | exact zero_le

omit [DecidableEq H] pop in
private theorem settledService_mono (w : World H R) (f : Fin R → ℕ → Option ℝ) (T : Time) :
    Monotone fun b => settledService c w f b T := by
  intro b b' hb
  refine add_le_add (mul_le_mul_right (output_mono w (fun r k => ?_) _) _)
    (mul_le_mul_right (output_mono w (fun r k => ?_) _) _)
  all_goals
    split
    · rename_i h
      rw [ite_eq_left (h.trans (w.source.handed_mono hb))]
    · exact zero_le

/-- Reserve the entire prefix's unavoidable callback bill before
charging any excess. The same reserve is used at every handover.
It is computed only by the proof, with no lookahead in the policy. -/
def receiverDebit (b : ℕ) (τ : Policy dep la c kn) : ℝ≥0∞ :=
  ∫⁻ p, let w := unifiedWorld dep p
        let f := τ.val.plays w la
        min (cap dep c L) ((c.roughness * w.accruedOutputs (settledSmooth w f b) n +
          (settledService c w f b n - callbackValue dep c n p)) /
            ENNReal.ofReal (n : ℝ)) ∂unifiedMeasure

theorem receiverDebit_le_price (b : ℕ) (τ : Policy dep la c kn) :
    receiverDebit dep la c L n b τ ≤ price dep la c L n τ.val := by
  refine lintegral_mono fun p => min_le_min le_rfl (ENNReal.div_le_div_right ?_ _)
  let w := unifiedWorld dep p
  let f := τ.val.plays w la
  have h : w.accruedOutputs (settledSmooth w f b) n ≤ w.accruedOutputs (w.roughnessCost f) n := by
    refine output_mono w (fun r k => (settledSmooth_le w f b r k).trans ?_) _
    unfold smoothRoughness
    split
    · exact le_rfl
    · exact zero_le
  change _ ≤ w.accruedCost f c n
  rw [World.accruedCost,add_assoc (_ + _ + _ + _)]
  exact add_le_add (le_add_left (mul_le_mul_right h _)) ((tsub_le_self ..).trans
    (settledService_le c w f b n))

theorem receiverDebit_mono (τ : Policy dep la c kn) :
    Monotone fun b => receiverDebit dep la c L n b τ := by
  intro b b' hb
  refine lintegral_mono fun p => min_le_min le_rfl (ENNReal.div_le_div_right (add_le_add
    (mul_le_mul_right (output_mono (unifiedWorld dep p) (fun r k => ?_) _) _)
    (tsub_le_tsub_right (settledService_mono c _ _ _ hb) _)) _)
  unfold settledSmooth
  split
  · rename_i h
    rw [ite_eq_left ⟨h.1.trans ((unifiedWorld dep p).source.handed_mono hb), h.2⟩]
  · exact zero_le

variable [Fintype H]

/-- Although the continuation can change the next speed across a
break, it cannot change any settled charge. -/
theorem receiverDebit_eq_of_before {b B : ℕ} (hb : b ≤ B) {τ : Policy dep la c kn}
    (hτ : before dep la c hk B τ) :
    receiverDebit dep la c L n b τ = receiverDebit dep la c L n b (live dep la c hk) := by
  refine lintegral_congr fun p => ?_
  let w := unifiedWorld dep p
  let x := (S).plays w la
  let y := τ.val.plays w la
  have he : settledSmooth w y b = settledSmooth w x b := by
    funext r k
    unfold settledSmooth
    by_cases ht : (w.speaker r).out (k+2) ≤ w.source.handed b
    · have hs (i) (hi : i ≤ k+2) : y r i = x r i :=
        CodedSolution.plays_eq_of_states (hτ.1 p) r i
          (((w.speaker r).out_strictMono.monotone hi).trans (ht.trans
            ((w.source.handed_mono hb).trans (handover_facts dep la c hk p B).1.ge)))
      have hc : PlaysContinuously (y r) (k+1) ↔ PlaysContinuously (x r) (k+1) := by
        unfold PlaysContinuously
        rw [hs _ (by omega), hs _ le_rfl]
      simp only [ht, true_and, hc]
      split
      · rename_i hj
        unfold smoothRoughness
        rw [hs k (by omega), hs (k+1) (by omega), hs (k+2) le_rfl,
          w.roughnessCost_eq_of_prefix hs (Nat.lt_succ_self k) hj]
      · rfl
    · simp only [ht,false_and,↓reduceIte]
  have hf : settledService c w y b n = settledService c w x b n := by
    have hs (r : Fin R) (k : ℕ) (ht : (w.speaker r).out k ≤ w.source.handed b)
        (i : ℕ) (hi : i ≤ k) : y r i = x r i :=
      CodedSolution.plays_eq_of_states (hτ.1 p) r i
        (((w.speaker r).out_strictMono.monotone hi).trans (ht.trans
          ((w.source.handed_mono hb).trans (handover_facts dep la c hk p B).1.ge)))
    unfold settledService
    congr 2 <;> congr 1 <;> funext r k <;> split
    · rename_i ht
      rw [missedAt_congr k (hs r k ht)]
    · rfl
    · rename_i ht
      unfold discontinuityAt PlaysContinuously
      rw [hs r (k+1) ht k k.le_succ, hs r (k+1) ht (k+1) le_rfl]
    · rfl
  change min _ ((c.roughness * w.accruedOutputs (settledSmooth w y b) n +
    (settledService c w y b n - _)) / _) =
      min _ ((c.roughness * w.accruedOutputs (settledSmooth w x b) n +
        (settledService c w x b n - _)) / _)
  rw [he,hf]

/-- Remove only this interval's new receiver charge from each
candidate's own price. Both continuation searches optimize the new price.
The callback reserve, clipping, speeds across gaps, clock alignment,
tracking, latency and the effect on future decisions remain in the comparison. -/
def residualPrice (b : ℕ) (τ : Policy dep la c kn) : ℝ≥0∞ :=
  price dep la c L n τ.val -
    (receiverDebit dep la c L n (b+1) τ - receiverDebit dep la c L n b τ)

def residualBetween (b : ℕ) : ℝ≥0∞ :=
  (⨅ τ, ⨅ _ : before dep la c hk (b+1) τ, residualPrice dep la c L n b τ) -
  (⨅ τ, ⨅ _ : afterAction dep la c hk b (live dep la c hk) τ, residualPrice dep la c L n b τ)

local notation "D" => fun j => receiverDebit dep la c L n j (live dep la c hk)

/-- Re-optimizing may change the minimizing policy. This inequality
does not assume the existence of a minimizer or splice on hidden data. -/
theorem betweenLoss_le_receiver (b : ℕ) :
    betweenLoss dep la c L n hk b ≤ residualBetween dep la c L n hk b + ((D) (b+1) - (D) b) := by
  let next := ⨅ τ, ⨅ _ : before dep la c hk (b+1) τ, residualPrice dep la c L n b τ
  let now := ⨅ τ, ⨅ _ : afterAction dep la c hk b (live dep la c hk) τ, residualPrice dep la c L n b τ
  have hv : value dep la c L n hk (b+1) ≤ next + ((D) (b+1) - (D) b) := by
    unfold next
    simp only [ENNReal.iInf_add]
    refine le_iInf fun τ => le_iInf fun h => iInf_le_of_le τ (iInf_le_of_le h ?_)
    unfold residualPrice
    rw [← receiverDebit_eq_of_before dep la c L n hk le_rfl h,
      ← receiverDebit_eq_of_before dep la c L n hk (Nat.le_succ b) h]
    exact (tsub_add_cancel_of_le ((tsub_le_self ..).trans
      (receiverDebit_le_price dep la c L n _ τ))).ge
  have hq : now ≤ chosenValue dep la c L n hk b :=
    le_iInf fun τ => le_iInf fun h =>
      iInf_le_of_le τ (iInf_le_of_le h (tsub_le_self ..))
  refine tsub_le_iff_right.mpr (hv.trans ?_)
  rw [add_right_comm]
  exact add_le_add (tsub_le_iff_right.mp (tsub_le_tsub_left hq next)) le_rfl

/-- Only the continuation comparisons remaining after the receiver
charge has been removed. The initial and sender terms are unchanged. -/
def residualDecisions : ℝ≥0∞ :=
  initialLoss dep la c L n hk +
    ∑ b ∈ range (handoversThrough (AlgConfig.ofDeployment dep) n),
      (senderLoss dep la c L n hk b + residualBetween dep la c L n hk b)

/-- A long sequence of handovers pays one prefix charge, not a
worst-case allowance times the number of decisions. -/
theorem decisionLosses_le_receiver :
    decisionLosses dep la c L n hk (senderLoss dep la c L n hk) ≤
      residualDecisions dep la c L n hk + (D) (handoversThrough (AlgConfig.ofDeployment dep) n) := by
  have hsum (B : ℕ) : (∑ j ∈ range B, ((D) (j+1) - (D) j)) ≤ (D) B := by
    induction B with
    | zero => simp
    | succ B ih =>
      rw [sum_range_succ]
      exact (add_le_add ih le_rfl).trans_eq (add_tsub_cancel_of_le
        (receiverDebit_mono dep la c L n (live dep la c hk) B.le_succ))
  unfold decisionLosses residualDecisions
  refine le_trans (add_le_add le_rfl (sum_le_sum fun j _ =>
    add_le_add le_rfl (betweenLoss_le_receiver dep la c L n hk j))) ?_
  simp only [← add_assoc]
  rw [sum_add_distrib, ← add_assoc]
  exact add_le_add le_rfl (hsum _)

/-- Charge the whole prefix once. The service rate is the expectation of
the actual play/mute excess, including skips. Its split into opportunity
loss and short runs is pathwise. A small analytic bound on the former
is still needed. -/
theorem receiverDebit_limsup_le (B : ℕ → ℕ) :
    limsup (fun j => receiverDebit dep la c L j (B j) (live dep la c hk)) atTop ≤
      c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        serviceExcessRate dep la c (kn := kn) := by
  let a (p : UnifiedSpace H R) (T : Time) :=
    let w := unifiedWorld dep p
    w.accruedOutputs (smoothRoughness w ((S).plays w la)) T
  let e := serviceExcess dep la c (kn := kn)
  have h := limsup_lintegral_le_longRun_lintegral (P := unifiedMeasure)
    (fun p t => (c.roughness : ℝ≥0∞) * a p t + e t p) tendsto_natCast_atTop_atTop
    (obs := fun j p => let w := unifiedWorld dep p
                       let f := (S).plays w la
                       min (cap dep c L) ((c.roughness * w.accruedOutputs
                         (settledSmooth w f (B j)) j +
                         (settledService c w f (B j) j - callbackValue dep c j p)) /
                           ENNReal.ofReal (j : ℝ)))
    (e := fun _ => 0) (Eventually.of_forall fun p j => by
      rw [add_zero]
      exact (min_le_right ..).trans (ENNReal.div_le_div_right (add_le_add
        (mul_le_mul_right (output_mono _ (settledSmooth_le _ _ _) _) _)
        (tsub_le_tsub_right (settledService_le c _ _ _ _) _)) _))
  have he (T : Time) : Measurable (e T) := serviceExcess_measurable dep la c T
  simp only [limsup_const,add_zero,lintegral_add_right _ (he _),
    lintegral_const_mul' _ _ ENNReal.coe_ne_top] at h
  exact h.trans ((longRun_add_le _ _).trans (add_le_add
    ((longRun_const_mul_le ENNReal.coe_ne_top _).trans
      (mul_le_mul_right (unifiedTightSolution_longRun_smooth_le dep la c hk) _)) le_rfl))

/-- An unconditional comparison with every admissible network policy.
The missed and interruption term deducts the common callback value
before integration. The residual optimizations remain open. -/
theorem excess_le_receiver {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => residualDecisions dep la c l j hk) atTop +
      (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        serviceExcessRate dep la c (kn := kn))) atTop := by
  refine (excess_le_decisions dep la c hk hτ).trans (liminf_le_liminf
    (Eventually.of_forall fun l => ?_))
  refine (limsup_le_limsup (Eventually.of_forall fun j =>
    decisionLosses_le_receiver dep la c l j hk)).trans ?_
  exact (limsup_add_le_of_nat _ _).trans (add_le_add le_rfl
    (receiverDebit_limsup_le dep la c l hk _))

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
      (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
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

/-- A fixed output slot can contribute at most a miss and a break, and
nothing when it is outside the horizon. Cap even a poor predictor by
that unconditional allowance so a constant forecast on an infinite
tail of unscored slots cannot produce infinite error. -/
def slotAllowance : ℝ≥0∞ :=
  ∫⁻ p, if ((unifiedWorld dep p).speaker r).out k < T then
    (c.missed : ℝ≥0∞) + c.discontinuities else 0 ∂unifiedMeasure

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
      simpa only [ENNReal.ofReal_add c.missed.coe_nonneg c.discontinuities.coe_nonneg,
        ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal h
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

end Handover
end Unisono.Solutions.Tight.Bellman
