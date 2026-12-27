-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.CodedActions
public import Unisono.Solutions.Adaptive.CodedEvents
public import Unisono.Solutions.Adaptive.UnifiedAlgKernel
public import Unisono.Spec.Models.UnifiedWorldKernelBridge

/-!
# The Unified Tight Coded Solution on `UnifiedWorld` (`UnifiedTightAlgorithm`)

The controller uses `UnifiedAlgKernel` at `ℝ`. The evaluator runs the same kernel at
`Float`. This sharing does not establish numerical equivalence.

* **`unifiedTightSolution`** takes the public population law `WorldPrior ℝ`, the deployment,
  lookahead, six objective weights and `TightKnobs ℝ`. It acts on host observations.
  Realized scores, disturbance parameters and future events are hidden.
  The same law is used for the controller and all physical clock bounds.
* **`unifiedTightSolution_carriesFrames`:** sends coded audio symbols strictly on sender-incident
  links (`h = dep.sender ∨ dst = dep.sender`).
* **`playSampleStep_props` & `unifiedTightSolution_withinStep`:** every continuous step satisfies
  `|y - x - 1| ≤ knobs.speedBound` deterministically, and every resume jump across a gap advances
  strictly (`x + 1 + u ≤ y`).
* **`unifiedTightSolution_withinBudget`:** every directed link obeys `(dep.messages, dep.frames)`
  per true-time second deterministically on every outcome `p : UnifiedSpace H R` via the 6-lane
  `gateOutbound` sliding window over `physRateBoundK = 10006 / 10000 > exp maxClockLogRate`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive (fecGroup codedSendOf playAt playAt_mem exists_asked_step_of_plays block_succ asked_step_eq askedNext_monotone askedNext_succ_of_asked asked_step_views states_succ_cases views_reading_sorted forall₂_sum_le)
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel

variable {H : Type} {R : ℕ}

set_option linter.concreteInstances false

theorem ceilSlots_eq (x : ℝ) : ceilSlots x = ⌈x⌉₊ := by
  change (if decide ((⌊x⌋₊ : ℝ) < x) then ⌊x⌋₊ + 1 else ⌊x⌋₊) = _
  simp only [decide_eq_true_eq]
  split
  next h => exact le_antisymm (Nat.lt_ceil.mpr h) (Nat.ceil_le_floor_add_one x)
  next h => exact le_antisymm (Nat.floor_le_ceil x) (Nat.ceil_le.mpr (le_of_not_gt h))


/-! ## Section 1: Lifting `UnifiedAlgKernel` at `K = ℝ` to a `CodedSolution` -/

/-- Construct the zero-leakage `AlgConfig` purely from `dep : Deployment H R`. -/
def AlgConfig.ofDeployment (dep : Deployment H R) : AlgConfig H R ℝ where
  rate := dep.rate
  sender := dep.sender
  host := dep.host
  device := dep.device
  messages := dep.messages
  frames := dep.frames
  devBlockSize := dep.devBlockSize
  capBuffer := dep.captureBuffer
  speakerLead := dep.speakerLead

/-- Convert `Spec.Weights` into `EvalWeights ℝ` (100% parametric in all 6 weights). -/
def EvalWeights.ofWeights (c : Weights) : EvalWeights ℝ where
  sync := (c.sync : ℝ)
  latency := (c.latency : ℝ)
  tracking := (c.tracking : ℝ)
  roughness := (c.roughness : ℝ)
  missed := (c.missed : ℝ)
  discontinuities := (c.discontinuities : ℝ)

/-- Derive protocol parameters purely from `dep`, `lookahead`, `c : Weights`, and `knobs`. -/
def tightParamsOfDeployment (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) : DerivedParams ℝ :=
  deriveParams (AlgConfig.ofDeployment dep) (lookahead : ℕ) (EvalWeights.ofWeights c) knobs

/-- Convert a `CodedTransport` observation into an `AlgObs`. -/
def toAlgObs : Observation H R (AlgMsg H R ℝ × CodedSend) → AlgObs H R ℝ
  | .handed frames reported => .handed frames reported
  | .asked r outputs reported => .asked r outputs reported
  | .received origin contents brought stamp =>
      .received origin contents.1 (brought.sort (· ≤ ·)) stamp
  | .timer => .timer

/-- Convert a `CodedTransport` event into an `AlgEvent`. -/
def toAlgEvent (e : Event H R (AlgMsg H R ℝ × CodedSend)) : AlgEvent H R ℝ :=
  ⟨e.reading, toAlgObs e.observation⟩

/-- Convert an `AlgAction` into a `CodedAction`, using the derived positive `fecK` and `capBlock`.
-/
def AlgAction.toCodedAction (k : ℕ+) (bs : ℕ) (a : AlgAction H R ℝ) :
    CodedAction H (AlgMsg H R ℝ) where
  sends := a.sends.map fun s => (s.1, s.2.1, codedSendOf k bs s.2.2)
  timers := a.timers
  plays := playAt a.plays

/-- Positive FEC group size `max 1 knobs.fecK` as `ℕ+`. -/
def DerivedParams.fecKPos (p : DerivedParams ℝ) : ℕ+ :=
  ⟨max 1 p.fecK, by omega⟩

set_option linter.concreteInstances false in
/-- **The unified tight blind adaptive coded solution (`unifiedTightSolution`)** over `ℝ` for
`UnifiedWorld`, executing the exact same `UnifiedAlgKernel.runHostStep` code simulated at
`K = Float` in `lean/UnifiedEval.lean`. -/
def unifiedTightSolution [WorldPrior ℝ] [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) : CodedSolution H R (AlgMsg H R ℝ) :=
  let cfg := AlgConfig.ofDeployment dep
  let p := tightParamsOfDeployment dep lookahead c knobs
  fun h view =>
    AlgAction.toCodedAction (DerivedParams.fecKPos p) cfg.capBlock
      (runHostStep cfg p h (view.map toAlgEvent)).2

/-! ## Section 2: Association-list & real-scalar helpers -/

section Helpers

theorem assocGet_assocSet_self {α β : Type} [DecidableEq α] (m : List (α × β)) (k : α)
    (v defV : β) :
    assocGet (assocSet m k v) k defV = v := by
  induction m with
  | nil => simp [assocSet, assocGet]
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      unfold assocSet
      split_ifs with h
      · subst h; simp [assocGet]
      · simp only [assocGet, List.find?_cons]
        have hf : decide (k' = k) = false := decide_eq_false h
        rw [hf]; exact ih

theorem assocGet_assocSet_ne {α β : Type} [DecidableEq α] (m : List (α × β)) {k₁ k₂ : α}
    (hne : k₁ ≠ k₂) (v defV : β) :
    assocGet (assocSet m k₁ v) k₂ defV = assocGet m k₂ defV := by
  induction m with
  | nil => simp [assocSet, assocGet, hne]
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      unfold assocSet
      split_ifs with h
      · subst h; simp [assocGet, hne]
      · by_cases h2 : k' = k₂
        · subst h2; simp [assocGet]
        · simp only [assocGet, List.find?_cons]
          have hf : decide (k' = k₂) = false := decide_eq_false h2
          rw [hf]; exact ih

theorem physRateBoundK_real : (physRateBoundK : ℝ) = 10006 / 10000 := rfl

theorem exp_maxClockLogRate_lt_physRateBoundK :
    Real.exp maxClockLogRate < (physRateBoundK : ℝ) := by
  rw [physRateBoundK_real]
  unfold maxClockLogRate
  have h1 : (1 - (5 / 10000 : ℝ)) ≤ Real.exp (-(5 / 10000 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(5 / 10000 : ℝ))]
  have h2 : Real.exp (5 / 10000 : ℝ) ≤ (1 - (5 / 10000 : ℝ))⁻¹ := by
    rw [← inv_inv (Real.exp (5 / 10000 : ℝ)), ← Real.exp_neg]
    exact inv_anti₀ (by norm_num) h1
  exact lt_of_le_of_lt h2 (by norm_num)

theorem unifiedWorld_clock_sub_lt_phys [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H] (dep : Deployment H R)
    (p : UnifiedSpace H R) (h : H) {t₁ t₂ : Time} (h12 : t₁ < t₂) :
    ((unifiedWorld dep p).clock h).read t₂ - ((unifiedWorld dep p).clock h).read t₁
      < (physRateBoundK : ℝ) * (t₂ - t₁) := by
  have hca := (Streaming.clockAdvance_sub_bounds
    (PathSample.continuous_hostLogRateAt _ _ (extractRegular p.1 p.2) h)
    (PathSample.abs_hostLogRateAt_le _ _ h) h12.le).2
  have hsub : ((unifiedWorld dep p).clock h).read t₂ - ((unifiedWorld dep p).clock h).read t₁
      = clockAdvance (PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) h) t₂
        - clockAdvance (PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) h) t₁ := by
    change PathSample.hostReading _ _ h t₂ - PathSample.hostReading _ _ h t₁ = _
    unfold PathSample.hostReading; ring
  rw [hsub]
  exact lt_of_le_of_lt hca (mul_lt_mul_of_pos_right exp_maxClockLogRate_lt_physRateBoundK
    (sub_pos.mpr h12))

end Helpers

/-! ## Pricing a rate-limited descent after the feedback window -/

section Descent

/-- Accumulated price in units of delay, before dividing by the step per revision. -/
def descentArea (l q z : ℝ) : ℝ := z * z * (1 / 2 * l + 1 / 3 * (q * z))

theorem carryTail_eq (b l q d z : ℝ) :
    carryTail b l q d z =
      if 0 < d then min b (descentArea l q z / d)
      else if 0 < descentArea l q z then b else 0 := by
  have h2 : (sQ 1 2 : ℝ) = 1 / 2 := by
    change ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) = _
    norm_num
  have h3 : (sQ 1 3 : ℝ) = 1 / 3 := by
    change ((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ) = _
    norm_num
  unfold carryTail
  rw [h2, h3]
  change (if decide (0 < d) then min b (descentArea l q z / d)
    else if decide (0 < descentArea l q z) then b else 0) = _
  simp only [decide_eq_true_eq]

theorem descentArea_nonneg {l q z : ℝ} (hl : 0 ≤ l) (hq : 0 ≤ q) (hz : 0 ≤ z) :
    0 ≤ descentArea l q z :=
  mul_nonneg (mul_self_nonneg z) (add_nonneg (mul_nonneg (by norm_num) hl)
    (mul_nonneg (by norm_num) (mul_nonneg hq hz)))

private theorem carryTail_mono {b l q d x y : ℝ}
    (hb : 0 ≤ b) (hl : 0 ≤ l) (hq : 0 ≤ q) (hx : 0 ≤ x) (h : x ≤ y) :
    carryTail b l q d x ≤ carryTail b l q d y := by
  have ha : descentArea l q x ≤ descentArea l q y :=
    mul_le_mul (mul_self_le_mul_self hx h)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hq)
        (by norm_num)))
      (add_nonneg (mul_nonneg (by norm_num) hl)
        (mul_nonneg (by norm_num) (mul_nonneg hq hx))) (mul_self_nonneg _)
  rw [carryTail_eq, carryTail_eq]
  split
  next hd => exact min_le_min le_rfl (div_le_div_of_nonneg_right ha hd.le)
  split
  next hp => exact (ite_eq_left (hp.trans_le ha)).symm.le
  split
  · exact hb
  · exact le_rfl

theorem beyondWindow_mono (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) :
    Monotone (beyondWindow cfg p) := by
  intro x y h
  exact carryTail_mono (le_max_left ..) (le_max_left ..) (le_max_left ..)
    (le_max_left ..) (max_le_max le_rfl (sub_le_sub (sub_le_sub h le_rfl) le_rfl))

theorem beyondWindow_nonneg (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (rise : ℝ) :
    0 ≤ beyondWindow cfg p rise := by
  unfold beyondWindow
  rw [carryTail_eq]
  split
  next hd =>
    exact le_min (le_max_left ..) (div_nonneg
      (descentArea_nonneg (le_max_left ..) (le_max_left ..) (le_max_left ..)) hd.le)
  split
  · exact le_max_left ..
  · exact le_rfl

end Descent

/-! ## Section 3: Direct sender-incident audio transport (`CarriesFramesOn`) -/

section CarriesFrames

variable [DecidableEq H]

private theorem gateOutbound_mem {p : DerivedParams ℝ} {capBlock : ℕ} {now : ℝ}
    {log : List ((AlgLane × H) × List (ℝ × ℕ))}
    {cands : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ))}
    {c : H × AlgMsg H R ℝ × Option (ℕ × ℕ)}
    (hc : c ∈ (gateOutbound p capBlock now log cands).2) :
    c ∈ cands := by
  unfold gateOutbound at hc
  have hgen : ∀ (initL : List ((AlgLane × H) × List (ℝ × ℕ)))
      (initS : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)))
      (cs : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ))),
      c ∈ (cs.foldl (fun acc x =>
        let (dst, msg, sym?) := x
        let ln := laneOfMsg msg sym?
        let (mCap, fCap) := laneBudget p ln
        let fCost := if sym?.isSome then capBlock else 0
        let recent := (assocGet acc.1 (ln, dst) []).filter fun y =>
          AlgScalar.lt (sSub now physRateBoundK) y.1
        let usedF := recent.foldl (fun s y => s + y.2) 0
        if recent.length + 1 ≤ mCap && usedF + fCost ≤ fCap then
          (assocSet acc.1 (ln, dst) (recent ++ [(now, fCost)]), x :: acc.2)
        else acc) (initL, initS)).2 → c ∈ initS ∨ c ∈ cs := by
    intro initL initS cs
    induction cs generalizing initL initS with
    | nil => intro h; exact Or.inl h
    | cons x xs ih =>
        intro h
        dsimp only [List.foldl_cons] at h
        by_cases hok :
            (decide (((assocGet initL (laneOfMsg x.2.1 x.2.2, x.1) []).filter fun y =>
                AlgScalar.lt (sSub now physRateBoundK) y.1).length + 1
                ≤ (laneBudget p (laneOfMsg x.2.1 x.2.2)).1)
              && decide (((assocGet initL (laneOfMsg x.2.1 x.2.2, x.1) []).filter fun y =>
                AlgScalar.lt (sSub now physRateBoundK) y.1).foldl (fun s y => s + y.2) 0
                + (if x.2.2.isSome then capBlock else 0)
                ≤ (laneBudget p (laneOfMsg x.2.1 x.2.2)).2)) = true
        · simp only [hok, ↓reduceIte] at h
          rcases ih _ _ h with h1 | h2
          · rcases List.mem_cons.mp h1 with rfl | htl
            · exact Or.inr (List.mem_cons_self ..)
            · exact Or.inl htl
          · exact Or.inr (List.mem_cons_of_mem x h2)
        · simp only [hok, Bool.false_eq_true, ↓reduceIte] at h
          rcases ih _ _ h with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons_of_mem x h2)
  rw [List.mem_reverse] at hc
  rcases hgen log [] cands hc with h0 | h1
  · simp at h0
  · exact h1

variable [pop : WorldPrior ℝ]

/-- Only `cfg.sender` ever emits coded audio symbols in `stepHost`. -/
theorem stepHost_symbol_sender (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (e : AlgEvent H R ℝ)
    {c : H × AlgMsg H R ℝ × Option (ℕ × ℕ)}
    (hc : c ∈ (stepHost cfg p h st e).2.sends) (hs : c.2.2.isSome) :
    h = cfg.sender := by
  by_contra hne
  unfold stepHost at hc
  dsimp only at hc
  have hmem := gateOutbound_mem hc
  simp only [hne, ↓reduceIte, List.map_nil, List.nil_append, List.mem_map] at hmem
  obtain ⟨a, -, rfl⟩ := hmem
  simp at hs

/-- **Direct sender-incident audio transport (`unifiedTightSolution_carriesFrames`):**
`unifiedTightSolution` sends coded audio symbols strictly from `dep.sender`, satisfying
`UnifiedCompared.carriesFrames`. -/
theorem unifiedTightSolution_carriesFrames (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) :
    (unifiedTightSolution dep lookahead c knobs).CarriesFramesOn
      fun h dst => h = dep.sender ∨ dst = dep.sender := by
  intro h view dst msg send hmem hne
  unfold unifiedTightSolution at hmem
  simp only [AlgAction.toCodedAction, List.mem_map] at hmem
  obtain ⟨s, hs, hseq⟩ := hmem
  have hsend : send = codedSendOf
      (DerivedParams.fecKPos (tightParamsOfDeployment dep lookahead c knobs))
      (AlgConfig.ofDeployment dep).capBlock s.2.2 := (congrArg (fun x => x.2.2) hseq).symm
  cases hs2 : s.2.2 with
  | none =>
      rw [hsend, hs2] at hne
      simp [codedSendOf, CodedSend.needs] at hne
  | some g =>
      cases hview : view.reverse with
      | nil =>
          have hv : view = [] := List.reverse_eq_nil_iff.mp hview
          rw [hv] at hs
          simp [runHostStep] at hs
      | cons last revInit =>
          have hv : view = revInit.reverse ++ [last] := by
            have := congrArg List.reverse hview
            simpa using this
          rw [hv, List.map_append, List.map_singleton] at hs
          unfold runHostStep at hs
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hs
          exact Or.inl (stepHost_symbol_sender _ _ _ _ _ hs (by simp [hs2]))

end CarriesFrames

/-! ## Section 4: Deterministic `WithinStep` and strict monotonicity across breaks -/

section StepBound

variable [DecidableEq H]

/-- Core step properties of `playSampleStep` at `K = ℝ`:
- adjacent steps satisfy `|y - x - 1| ≤ u`,
- gap resumptions advance strictly (`x + 1 + u ≤ y`),
- `last` stores the position and incoming pace iff `some y` is played. -/
theorem playSampleStep_props {u : ℝ} {ctrl : Playout ℝ} (hu : 0 ≤ u) (guard : ℝ → Bool) (target : ℝ)
    (last : Option (PlayMemory ℝ)) (k : ℕ) :
    let res := playSampleStep u ctrl guard target last k
    (match res.2 with
      | some y => ∃ v, res.1 = some (k, y, v)
      | none => res.1 = last)
    ∧ (∀ kLast xLast v y, last = some (kLast, xLast, v) → res.2 = some y →
        (k = kLast + 1 → |y - xLast - 1| ≤ u)
        ∧ (k ≠ kLast + 1 → xLast + 1 + u ≤ y)) := by
  dsimp only
  unfold playSampleStep
  cases last with
  | none =>
      split_ifs <;> refine ⟨?_, fun _ _ _ _ h _ => by cases h⟩ <;> first | rfl | exact ⟨_, rfl⟩
  | some p =>
      rcases p with ⟨kLast, xLast, v⟩
      by_cases hadj : (k == kLast + 1) = true
      · simp only [hadj, ↓reduceIte]
        have hkeq : k = kLast + 1 := beq_iff_eq.mp hadj
        split_ifs with hg
        · refine ⟨⟨_, rfl⟩, fun k' x' v' y h1 h2 => ?_⟩
          cases h1; cases h2
          refine ⟨fun _ => ?_, fun hne => absurd hkeq hne⟩
          show |xLast + 1 + regulatedPace u ctrl.gain v (target - (xLast + 1)) - xLast - 1| ≤ u
          have hsimp : xLast + 1 + regulatedPace u ctrl.gain v (target - (xLast + 1)) - xLast - 1
              = regulatedPace u ctrl.gain v (target - (xLast + 1)) := by ring
          rw [hsimp, abs_le]
          exact ⟨le_max_left _ _, max_le (neg_le_self hu) (min_le_left _ _)⟩
        · exact ⟨rfl, fun _ _ _ _ _ h2 => by cases h2⟩
      · simp only [hadj, Bool.false_eq_true, ↓reduceIte]
        have hkne : k ≠ kLast + 1 := fun h => hadj (beq_iff_eq.mpr h)
        split_ifs with hg1 hg2
        · refine ⟨⟨_, rfl⟩, fun k' x' v' y h1 h2 => ?_⟩
          cases h1; cases h2
          refine ⟨fun heq => absurd heq hkne, fun _ => ?_⟩
          show xLast + 1 + u ≤ max (xLast + (1 + u)) _
          have h1 : xLast + 1 + u = xLast + (1 + u) := by ring
          rw [h1]; exact le_max_left _ _
        · refine ⟨⟨_, rfl⟩, fun k' x' v' y h1 h2 => ?_⟩
          cases h1; cases h2
          refine ⟨fun heq => absurd heq hkne, fun _ => ?_⟩
          show xLast + 1 + u ≤ max (xLast + (1 + u)) _
          have h1 : xLast + 1 + u = xLast + (1 + u) := by ring
          rw [h1]; exact le_max_left _ _
        · exact ⟨rfl, fun _ _ _ _ _ h2 => by cases h2⟩

/-- Folding `playSampleStep` over consecutive indices `List.range' start n`: tracks exact output
indices, adjacent step bound `|y - x - 1| ≤ u`, and final `lastPlayed` value. -/
def foldPlayStep (u : ℝ) (ctrl : Playout ℝ) (guardOf : ℕ → ℝ → Bool) (targetOf : ℕ → ℝ)
    (init : Option (PlayMemory ℝ) × List (ℕ × ℝ)) (outs : List ℕ) :
    Option (PlayMemory ℝ) × List (ℕ × ℝ) :=
  outs.foldl (fun (acc : Option (PlayMemory ℝ) × List (ℕ × ℝ)) k =>
    let (nl, p?) := playSampleStep u ctrl (guardOf k) (targetOf k) acc.1 k
    match p? with
    | some x => (nl, (k, x) :: acc.2)
    | none => (nl, acc.2)) init

theorem foldPlayStep_mem_fst_lt {u : ℝ} {ctrl : Playout ℝ} (guardOf : ℕ → ℝ → Bool)
    (targetOf : ℕ → ℝ) (start : ℕ) :
    ∀ (n : ℕ) (acc : Option (PlayMemory ℝ) × List (ℕ × ℝ)),
      (∀ p ∈ acc.2, p.1 < start) →
      (∀ p ∈ (foldPlayStep u ctrl guardOf targetOf acc (List.range' start n)).2,
        p ∈ acc.2 ∨ (start ≤ p.1 ∧ p.1 < start + n)) := by
  intro n
  induction n generalizing start with
  | zero => intro acc _ p hp; exact Or.inl hp
  | succ n ih =>
      intro acc hlt p hp
      simp only [foldPlayStep, List.range'_succ, List.foldl_cons] at hp
      set res := playSampleStep u ctrl (guardOf start) (targetOf start) acc.1 start
      cases h2 : res.2 with
      | none =>
          simp only [h2] at hp
          rcases ih (start + 1) (res.1, acc.2)
              (fun q hq => Nat.lt_succ_of_lt (hlt q hq)) p hp with h1 | h2'
          · exact Or.inl h1
          · exact Or.inr ⟨by omega, by omega⟩
      | some y =>
          simp only [h2] at hp
          rcases ih (start + 1) (res.1, (start, y) :: acc.2)
              (fun q hq => by
                rcases List.mem_cons.mp hq with rfl | hq'
                · exact Nat.lt_succ_self start
                · exact Nat.lt_succ_of_lt (hlt q hq')) p hp with h1 | h2'
          · rcases List.mem_cons.mp h1 with rfl | h1'
            · exact Or.inr ⟨le_rfl, by omega⟩
            · exact Or.inl h1'
          · exact Or.inr ⟨by omega, by omega⟩

/-- Sample-by-sample state recursion for `foldPlayStep` on contiguous indices `start + j`. -/
def runPlayStep (u : ℝ) (ctrl : Playout ℝ) (g : ℕ → ℝ → Bool) (t : ℕ → ℝ) (start : ℕ)
    (init : Option (PlayMemory ℝ)) : ℕ → Option (PlayMemory ℝ)
  | 0 => init
  | j + 1 =>
      (playSampleStep u ctrl (g (start + j)) (t (start + j))
        (runPlayStep u ctrl g t start init j) (start + j)).1

private theorem runPlayStep_succ_shift (u : ℝ) (ctrl : Playout ℝ) (g : ℕ → ℝ → Bool) (t : ℕ → ℝ)
    (start : ℕ) (init : Option (PlayMemory ℝ)) (j : ℕ) :
    runPlayStep u ctrl g t start init (j + 1)
      = runPlayStep u ctrl g t (start + 1)
          (playSampleStep u ctrl (g start) (t start) init start).1 j := by
  induction j with
  | zero => simp [runPlayStep]
  | succ j ih =>
      unfold runPlayStep
      rw [ih]
      have hadd : start + (j + 1) = start + 1 + j := by omega
      rw [hadd]

private theorem playAt_none_of_gt (ls : List (ℕ × ℝ)) (k : ℕ) (hgt : ∀ e ∈ ls, k < e.1) :
    playAt ls k = none := by
  induction ls with
  | nil => rfl
  | cons a rest ih =>
      unfold playAt
      have hne : decide (a.1 = k) = false := decide_eq_false (by have := hgt a List.mem_cons_self; omega)
      simp only [List.find?_cons, hne]
      exact ih fun e he => hgt e (List.mem_cons_of_mem _ he)

/-- Exact correspondence between block `foldPlayStep` on `List.range' start len` and
sample-by-sample `runPlayStep` + `playAt`. -/
theorem foldPlayStep_range' (u : ℝ) (ctrl : Playout ℝ) (g : ℕ → ℝ → Bool) (t : ℕ → ℝ)
    (start len : ℕ) (init : Option (PlayMemory ℝ)) (acc2 : List (ℕ × ℝ)) :
    let res := foldPlayStep u ctrl g t (init, acc2) (List.range' start len)
    res.1 = runPlayStep u ctrl g t start init len
      ∧ ∃ emitted : List (ℕ × ℝ),
          res.2.reverse = acc2.reverse ++ emitted
          ∧ (∀ e ∈ emitted, start ≤ e.1 ∧ e.1 < start + len)
          ∧ ∀ j < len,
              playAt emitted (start + j)
                = (playSampleStep u ctrl (g (start + j)) (t (start + j))
                    (runPlayStep u ctrl g t start init j) (start + j)).2 := by
  induction len generalizing start init acc2 with
  | zero =>
      refine ⟨rfl, [], by simp [foldPlayStep], ?_, ?_⟩
      · intro _ h; cases h
      · intro _ hj; omega
  | succ len ih =>
      set p0 := playSampleStep u ctrl (g start) (t start) init start
      have hfold_cons : foldPlayStep u ctrl g t (init, acc2) (List.range' start (len + 1))
          = foldPlayStep u ctrl g t
              (match p0.2 with | some x => (p0.1, (start, x) :: acc2) | none => (p0.1, acc2))
              (List.range' (start + 1) len) := by
        rw [List.range'_succ]; rfl
      cases hp0 : p0.2 with
      | none =>
          obtain ⟨h1, emitted, hrev, hmem, hpa⟩ := ih (start + 1) p0.1 acc2
          rw [hfold_cons, hp0]
          refine ⟨h1.trans (runPlayStep_succ_shift u ctrl g t start init len).symm,
            emitted, hrev, fun e he => by have := hmem e he; omega, fun j hj => ?_⟩
          cases j with
          | zero =>
              rw [Nat.add_zero, runPlayStep]
              exact (playAt_none_of_gt emitted start fun e he => by have := hmem e he; omega).trans
                hp0.symm
          | succ j =>
              have hadd : start + (j + 1) = start + 1 + j := by omega
              rw [hadd, hpa j (by omega), ← hadd, runPlayStep_succ_shift]
      | some x =>
          obtain ⟨h1, emitted, hrev, hmem, hpa⟩ := ih (start + 1) p0.1 ((start, x) :: acc2)
          rw [hfold_cons, hp0]
          refine ⟨h1.trans (runPlayStep_succ_shift u ctrl g t start init len).symm,
            (start, x) :: emitted, ?_, ?_, fun j hj => ?_⟩
          · rw [hrev]; simp [List.reverse_cons]
          · intro e he
            rcases List.mem_cons.mp he with rfl | he'
            · omega
            · have := hmem e he'; omega
          · cases j with
            | zero =>
                rw [Nat.add_zero, runPlayStep]
                unfold playAt; simp only [List.find?_cons, decide_true, Option.map_some]
                exact hp0.symm
            | succ j =>
                have hadd : start + (j + 1) = start + 1 + j := by omega
                have hne : decide (start = start + (j + 1)) = false := decide_eq_false (by omega)
                unfold playAt; simp only [List.find?_cons, hne]
                change playAt emitted (start + (j + 1)) = _
                rw [hadd, hpa j (by omega), ← hadd, runPlayStep_succ_shift]

variable [pop : WorldPrior ℝ]

def runTightHost (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    (view : List (AlgEvent H R ℝ)) : AlgState H R ℝ :=
  (runHostStep cfg p h view).1

theorem runTightHost_concat (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    (view : List (AlgEvent H R ℝ)) (e : AlgEvent H R ℝ) :
    runTightHost cfg p h (view ++ [e])
      = (stepHost cfg p h (runTightHost cfg p h view) e).1 := by
  simp [runTightHost, runHostStep]

theorem unifiedTightSolution_append (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (h : H)
    (view : List (Event H R (AlgMsg H R ℝ × CodedSend)))
    (e : Event H R (AlgMsg H R ℝ × CodedSend)) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep lookahead c knobs
    unifiedTightSolution dep lookahead c knobs h (view ++ [e])
      = AlgAction.toCodedAction (DerivedParams.fecKPos p) cfg.capBlock
          (stepHost cfg p h (runTightHost cfg p h (view.map toAlgEvent)) (toAlgEvent e)).2 := by
  simp [unifiedTightSolution, runTightHost, runHostStep]

private theorem stepReceived_keeps_lastPlayed (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (h : H) (st : AlgState H R ℝ) (now : ℝ) (origin : H) (contents : AlgMsg H R ℝ)
    (brought : List ℕ) (stamp : ℝ) :
    (stepReceived cfg p h st now origin contents brought stamp).state.lastPlayed = st.lastPlayed
      ∧ (stepReceived cfg p h st now origin contents brought stamp).state.log = st.log := by
  cases contents with
  | ping t1 => simp only [stepReceived]; split_ifs <;> exact ⟨rfl, rfl⟩
  | pong t1 t2 t3 =>
      simp only [stepReceived]
      by_cases hh : h = cfg.sender
      · simp only [hh, ↓reduceIte]
        cases (updatePeerSync p.knobs p.syncSlopeCap now t1 t2 t3 stamp
          (assocGet st.peerSync origin PeerSyncState.empty)).2 <;> exact ⟨rfl, rfl⟩
      · simp only [hh, ↓reduceIte]; split_ifs <;> exact ⟨rfl, rfl⟩
  | sync info => simp only [stepReceived, applySync]; split_ifs <;> exact ⟨rfl, rfl⟩
  | audio seq first capRead tgtLat fresh info =>
      simp only [stepReceived]
      split_ifs <;> exact ⟨rfl, rfl⟩
  | feedback fbEpoch missing stats =>
      simp only [stepReceived, receiveFeedback]
      split_ifs <;> exact ⟨rfl, rfl⟩

private theorem stepHost_lastPlayed_eq_of_ne (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (h : H) (st : AlgState H R ℝ) (e : AlgEvent H R ℝ) (r : Fin R)
    (hr : ∀ outs rep, e.obs ≠ .asked r outs rep) :
    assocGet (stepHost cfg p h st e).1.lastPlayed r none = assocGet st.lastPlayed r none := by
  rcases e with ⟨now, obs⟩
  unfold stepHost
  dsimp only
  cases obs with
  | handed frames rep => simp [stepHanded]
  | asked r' outs rep =>
      have hne : r' ≠ r := fun hEq => hr outs rep (by rw [hEq])
      simp [stepAsked, assocGet_assocSet_ne _ hne]
  | received origin contents brought stamp =>
      rw [(stepReceived_keeps_lastPlayed cfg p h st now origin contents brought stamp).1]
  | timer => simp only [stepTimer]; split_ifs <;> rfl

private def tLastAt (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (knobs : TightKnobs ℝ)
    (w : World H R) (la : ℕ+) (r : Fin R) (n : ℕ) : Option (PlayMemory ℝ) :=
  let cfg := AlgConfig.ofDeployment dep
  let p := tightParamsOfDeployment dep lookahead c knobs
  assocGet (runTightHost cfg p (w.host r)
    ((((unifiedTightSolution dep lookahead c knobs).states w la n).views
      (w.host r)).map toAlgEvent)).lastPlayed r none

private theorem tLastAt_succ_of_ne (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (w : World H R) (la : ℕ+) (r : Fin R) (n : ℕ)
    (hne : earliest
      (((unifiedTightSolution dep lookahead c knobs).states w la n).toState.key w)
      ((unifiedTightSolution dep lookahead c knobs).states w la n).toState.due
      ≠ some (.asked r
        (((unifiedTightSolution dep lookahead c knobs).states w la n).askedNext r))) :
    tLastAt dep lookahead c knobs w la r (n + 1)
      = tLastAt dep lookahead c knobs w la r n := by
  obtain ⟨h, obs, hv, -, hobs⟩ :=
    states_succ_cases (unifiedTightSolution dep lookahead c knobs) w la n
  unfold tLastAt
  rw [hv]
  by_cases hh : h = w.host r
  · subst hh
    rw [Function.update_self, List.map_append, List.map_singleton]
    dsimp only
    rw [runTightHost_concat]
    refine stepHost_lastPlayed_eq_of_ne _ _ _ _ _ r fun outs rep heq => ?_
    cases obs with
    | handed _ _ => cases heq
    | received _ _ _ _ => cases heq
    | timer => cases heq
    | asked r' outs' rep' =>
        simp only [toAlgEvent, toAlgObs, AlgObs.asked.injEq] at heq
        rcases heq with ⟨rfl, -, -⟩
        exact hne (hobs r' outs' rep' rfl).2
  · rw [Function.update_of_ne (Ne.symm hh)]

private theorem tLastAt_eq_of_no_asked (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (w : World H R) (la : ℕ+) (r : Fin R) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (hno : ∀ n, n₁ ≤ n → n < n₂ →
      earliest
        (((unifiedTightSolution dep lookahead c knobs).states w la n).toState.key w)
        ((unifiedTightSolution dep lookahead c knobs).states w la n).toState.due
        ≠ some (.asked r
          (((unifiedTightSolution dep lookahead c knobs).states w la n).askedNext r))) :
    tLastAt dep lookahead c knobs w la r n₂ = tLastAt dep lookahead c knobs w la r n₁ := by
  induction n₂, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
      rw [tLastAt_succ_of_ne dep lookahead c knobs w la r n (hno n hn (Nat.lt_succ_self n)),
        ih fun j hj hjn => hno j hj (by omega)]

omit pop in
private theorem foldPlayStep_false (u : ℝ) (ctrl : Playout ℝ) (init : Option (PlayMemory ℝ)) (ks : List ℕ) :
    foldPlayStep u ctrl (fun _ _ => false) (fun _ => 0) (init, []) ks = (init, []) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
      simp only [foldPlayStep, List.foldl_cons] at ih ⊢
      have hstep : playSampleStep u ctrl (fun _ => false) 0 init k = (init, none) := by
        unfold playSampleStep
        cases init with
        | none => simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rfl
        | some q =>
            rcases q with ⟨kl, xl⟩
            simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rfl
      rw [hstep]; exact ih

omit pop in
private theorem foldl_playSampleStep_eq (u : ℝ) (ctrl : Playout ℝ)
    (g₁ g₂ : ℕ → ℝ → Bool) (t₁ t₂ : ℕ → ℝ) (init : Option (PlayMemory ℝ) × List (ℕ × ℝ)) (outs : List ℕ)
    (hg : ∀ k x, g₁ k x = g₂ k x) (ht : ∀ k, t₁ k = t₂ k) :
    outs.foldl (fun (acc : Option (PlayMemory ℝ) × List (ℕ × ℝ)) k =>
      match (playSampleStep u ctrl (g₁ k) (t₁ k) acc.1 k).2 with
      | some x => ((playSampleStep u ctrl (g₁ k) (t₁ k) acc.1 k).1, (k, x) :: acc.2)
      | none => ((playSampleStep u ctrl (g₁ k) (t₁ k) acc.1 k).1, acc.2)) init
    = foldPlayStep u ctrl g₂ t₂ init outs := by
  have hge : g₁ = g₂ := funext fun k => funext fun x => hg k x
  have hte : t₁ = t₂ := funext ht
  subst hge; subst hte
  unfold foldPlayStep
  rfl

private theorem stepHost_asked_playout (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (now : ℝ) (r : Fin R) (outs : List ℕ) (rep : ℝ) :
    ∃ (guardOf : ℕ → ℝ → Bool) (targetOf : ℕ → ℝ),
      assocGet (stepHost cfg p h st ⟨now, .asked r outs rep⟩).1.lastPlayed r none
        = (foldPlayStep p.knobs.speedBound p.playout guardOf targetOf
            (assocGet st.lastPlayed r none, []) outs).1
      ∧ (stepHost cfg p h st ⟨now, .asked r outs rep⟩).2.plays
        = (foldPlayStep p.knobs.speedBound p.playout guardOf targetOf
            (assocGet st.lastPlayed r none, []) outs).2.reverse := by
  unfold stepHost stepAsked
  dsimp only
  simp only [assocGet_assocSet_self]
  cases st.capRef with
  | none =>
      refine ⟨fun _ _ => false, fun _ => 0, ?_, ?_⟩
      · rw [foldPlayStep_false]; split_ifs <;> rfl
      · rw [foldPlayStep_false]; split_ifs <;> rfl
  | some refTri =>
      rcases refTri with ⟨ref, refRead, tgtLat⟩
      let kn := p.knobs
      let b := assocGet st.outCount r 0
      let first := outs.head?.getD 0
      let outD := cfg.outBlockDur r
      let safeRep0 := safeOutReport cfg kn r now rep
      let safeRep := sSub safeRep0
        (sDiv (sSub (AlgScalar.ofNat first) (AlgScalar.ofNat (b * cfg.outBlock r))) cfg.rate)
      let orig1 := (updateDevOrigin p.devWin outD b safeRep (assocGet st.outRing r [])).2
      let lvlOld := sMax s0 (sMin (assocGet st.prevLevels r s0) kn.maxLat)
      let lvlNew := sMax s0 (sMin (assocGet st.levels r s0) kn.maxLat)
      let swF : ℝ := AlgScalar.ofNat st.switchFrame
      let swCoolF : ℝ := AlgScalar.ofNat (levelSwitchCooldown cfg kn)
      let refF : ℝ := AlgScalar.ofNat ref
      let invRate := sDiv s1 cfg.rate
      let maxLatGuard := sAdd kn.maxLat kn.lqrClampDur
      let syncPair :=
        if h = cfg.sender then (orig1, s1)
        else match st.sync with
          | none => (orig1, s1)
          | some info =>
              let s := clampSkewK info.slope
              let inv1s := sDiv s1 (sAdd s1 s)
              let base := sAdd info.refTime
                (sMul inv1s (sSub (sSub orig1 info.off) info.refTime))
              (base, inv1s)
      let guardOf : ℕ → ℝ → Bool := fun k x =>
        let syncedOut := sAdd syncPair.1 (sMul syncPair.2 (sMul (AlgScalar.ofNat k) invRate))
        candPlayableK p.lookahead st.held x &&
        let capTimeX := sAdd refRead (sMul (sSub x refF) invRate)
        let latX := sSub syncedOut capTimeX
        let lvlX := if AlgScalar.lt x swF then lvlOld else lvlNew
        AlgScalar.le s0 latX && AlgScalar.le latX maxLatGuard
          && AlgScalar.le (AlgScalar.abs (sSub latX lvlX))
            (sMul kn.lqrGateFrac p.syncErrGate)
          && AlgScalar.le (AlgScalar.abs (sSub refF x))
            (sMul (sAdd maxLatGuard cfg.capBufDur) cfg.rate)
          && AlgScalar.le swF (sAdd x swCoolF)
      let targetOf : ℕ → ℝ := fun k =>
        let syncedOut := sAdd syncPair.1 (sMul syncPair.2 (sMul (AlgScalar.ofNat k) invRate))
        let tgtOld := sAdd refF (sMul (sSub (sSub syncedOut refRead) lvlOld) cfg.rate)
        if AlgScalar.lt tgtOld swF then tgtOld
        else sAdd refF (sMul (sSub (sSub syncedOut refRead) lvlNew) cfg.rate)
      cases st.pongFence with
      | none =>
          dsimp only
          by_cases hs : h = cfg.sender
          · simp only [hs, ↓reduceIte, Bool.not_true, Bool.or_false]
            cases hfr : syncIsFresh cfg p.knobs cfg.sender st now
            · simp only [Bool.not_false, ↓reduceIte]
              exact ⟨fun _ _ => false, fun _ => 0,
                by rw [foldPlayStep_false], by rw [foldPlayStep_false]⟩
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hfold := foldl_playSampleStep_eq p.knobs.speedBound p.playout
                guardOf guardOf targetOf targetOf
                (assocGet st.lastPlayed r none, []) outs (fun _ _ => rfl) (fun _ => rfl)
              refine ⟨guardOf, targetOf, ?_, ?_⟩
              · rw [← hfold]
                congr 1; congr 1; funext acc k
                dsimp only [guardOf, targetOf, syncPair, orig1, invRate, refF, lvlOld, lvlNew,
                  swF, swCoolF, maxLatGuard, safeRep, safeRep0, outD, first, b, kn]
                simp only [hs, ↓reduceIte]
                split <;> rename_i heq <;> simp [heq]
              · rw [← hfold]
                congr 1; congr 1; congr 1; funext acc k
                dsimp only [guardOf, targetOf, syncPair, orig1, invRate, refF, lvlOld, lvlNew,
                  swF, swCoolF, maxLatGuard, safeRep, safeRep0, outD, first, b, kn]
                simp only [hs, ↓reduceIte]
                split <;> rename_i heq <;> simp [heq]
          · simp only [hs, ↓reduceIte, Bool.not_false, Bool.or_true]
            exact ⟨fun _ _ => false, fun _ => 0,
              by rw [foldPlayStep_false], by rw [foldPlayStep_false]⟩
      | some pf =>
          rcases pf with ⟨t2, t3, t4⟩
          cases hsy : st.sync with
          | none =>
              dsimp only
              by_cases hs : h = cfg.sender
              · simp only [hs, ↓reduceIte, Bool.not_true, Bool.or_false]
                cases hfr : syncIsFresh cfg p.knobs cfg.sender st now
                · simp only [Bool.not_false, ↓reduceIte]
                  exact ⟨fun _ _ => false, fun _ => 0,
                    by rw [foldPlayStep_false], by rw [foldPlayStep_false]⟩
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  have hfold := foldl_playSampleStep_eq p.knobs.speedBound p.playout
                    guardOf guardOf targetOf targetOf
                    (assocGet st.lastPlayed r none, []) outs (fun _ _ => rfl) (fun _ => rfl)
                  refine ⟨guardOf, targetOf, ?_, ?_⟩
                  · rw [← hfold]
                    congr 1; congr 1; funext acc k
                    dsimp only [guardOf, targetOf, syncPair, orig1, invRate, refF, lvlOld, lvlNew,
                      swF, swCoolF, maxLatGuard, safeRep, safeRep0, outD, first, b, kn]
                    simp only [hs, ↓reduceIte]; split <;> rename_i heq <;> simp [heq]
                  · rw [← hfold]
                    congr 1; congr 1; congr 1; funext acc k
                    dsimp only [guardOf, targetOf, syncPair, orig1, invRate, refF, lvlOld, lvlNew,
                      swF, swCoolF, maxLatGuard, safeRep, safeRep0, outD, first, b, kn]
                    simp only [hs, ↓reduceIte]; split <;> rename_i heq <;> simp [heq]
              · simp only [hs, ↓reduceIte, Bool.not_false, Bool.or_true]
                exact ⟨fun _ _ => false, fun _ => 0,
                  by rw [foldPlayStep_false], by rw [foldPlayStep_false]⟩
          | some info =>
              dsimp only
              by_cases hm : (!syncIsFresh cfg p.knobs h st now ||
                !(if h = cfg.sender then true
                  else AlgScalar.le t4 now
                    && AlgScalar.le (sSub now t4) p.fenceAge
                    && AlgScalar.le (sSub t3 refRead)
                      (sAdd p.knobs.maxLat p.knobs.syncWin)
                    && AlgScalar.le (sSub t3 info.refTime) p.fenceAge
                    && AlgScalar.le (sSub info.refTime t3) p.fenceAge)) = true
              · simp only [hm, ↓reduceIte]
                exact ⟨fun _ _ => false, fun _ => 0,
                  by rw [foldPlayStep_false], by rw [foldPlayStep_false]⟩
              · simp only [hm, Bool.false_eq_true, ↓reduceIte]
                have hfold := foldl_playSampleStep_eq p.knobs.speedBound p.playout
                  guardOf guardOf targetOf targetOf
                  (assocGet st.lastPlayed r none, []) outs (fun _ _ => rfl) (fun _ => rfl)
                refine ⟨guardOf, targetOf, ?_, ?_⟩
                · rw [← hfold]
                  congr 1; congr 1; funext acc k
                  dsimp only [guardOf, targetOf, syncPair, orig1, invRate, refF, lvlOld, lvlNew,
                    swF, swCoolF, maxLatGuard, safeRep, safeRep0, outD, first, b, kn]
                  by_cases hs : h = cfg.sender <;>
                    (simp only [hs, hsy, ↓reduceIte]; split <;> rename_i heq <;> simp [heq])
                · rw [← hfold]
                  congr 1; congr 1; congr 1; funext acc k
                  dsimp only [guardOf, targetOf, syncPair, orig1, invRate, refF, lvlOld, lvlNew,
                    swF, swCoolF, maxLatGuard, safeRep, safeRep0, outD, first, b, kn]
                  by_cases hs : h = cfg.sender <;>
                    (simp only [hs, hsy, ↓reduceIte]; split <;> rename_i heq <;> simp [heq])

private theorem tLastAt_asked (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (w : World H R) (la : ℕ+) {r : Fin R} {b n : ℕ}
    (he : earliest
      (((unifiedTightSolution dep lookahead c knobs).states w la n).toState.key w)
      ((unifiedTightSolution dep lookahead c knobs).states w la n).toState.due
      = some (.asked r b)) :
    let σ := unifiedTightSolution dep lookahead c knobs
    let p := tightParamsOfDeployment dep lookahead c knobs
    let st := σ.states w la n
    let h := w.host r
    let t := (w.speaker r).asked b
    let ev : Event H R (AlgMsg H R ℝ × CodedSend) :=
      ⟨(w.clock h).read t, .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩
    ∃ (guardOf : ℕ → ℝ → Bool) (targetOf : ℕ → ℝ),
      tLastAt dep lookahead c knobs w la r (n + 1)
        = (foldPlayStep p.knobs.speedBound p.playout guardOf targetOf
            (tLastAt dep lookahead c knobs w la r n, []) ((w.speaker r).block b)).1
      ∧ ∀ k, (σ h (st.views h ++ [ev])).plays k
        = playAt (foldPlayStep p.knobs.speedBound p.playout guardOf targetOf
            (tLastAt dep lookahead c knobs w la r n, []) ((w.speaker r).block b)).2.reverse k := by
  intro σ p st h t ev
  obtain ⟨guardOf, targetOf, h1, h2⟩ := stepHost_asked_playout (AlgConfig.ofDeployment dep) p h
    (runTightHost (AlgConfig.ofDeployment dep) p h ((st.views h).map toAlgEvent))
    ((w.clock h).read t) r ((w.speaker r).block b) ((w.speaker r).reported b)
  refine ⟨guardOf, targetOf, ?_, fun k => ?_⟩
  · have hv := asked_step_views (unifiedTightSolution dep lookahead c knobs) w la he
    unfold tLastAt
    rw [hv, Function.update_self, List.map_append, List.map_singleton]
    dsimp only
    rw [runTightHost_concat]
    exact h1
  · dsimp only [σ]
    rw [unifiedTightSolution_append]
    exact congrArg (fun l => playAt l k) h2

/-- Within a block the receiver folds over the requested slots. Between
blocks no unrelated event changes its memory for this speaker. Thus any
two adjacent rendered samples use consecutive states of the same kernel,
even when the callback, target or clock estimate changes. -/
theorem unifiedTightSolution_receiver (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (w : World H R) (la : ℕ+) (r : Fin R) :
    let play := (unifiedTightSolution dep lookahead c knobs).plays w la r
    let ctrl := (tightParamsOfDeployment dep lookahead c knobs).playout
    ∃ before after : ℕ → ℝ → Option (PlayMemory ℝ), ∀ k x, play k = some x →
      (∃ guard target, playSampleStep knobs.speedBound ctrl guard target (before k x) k =
        (after k x, some x)) ∧
      ∀ y, play (k + 1) = some y → before (k + 1) y = after k x := by
  classical
  let σ := unifiedTightSolution dep lookahead c knobs
  let last := tLastAt dep lookahead c knobs w la r
  let d := w.speaker r
  intro play ctrl
  have asked := fun (n b : ℕ) => @tLastAt_asked H R _ _ dep lookahead c knobs w la r b n
  dsimp only at asked
  choose! g t hlast hplay using asked
  choose! B N hmem hnext hevent hslot using fun (k : ℕ) (x : ℝ) (h : play k = some x) =>
    exists_asked_step_of_plays σ w la h
  let run (n b : ℕ) := runPlayStep knobs.speedBound ctrl (g n b) (t n b) (d.first b) (last n)
  refine ⟨fun k x => run (N k x) (B k x) (k - d.first (B k x)),
    fun k x => run (N k x) (B k x) (k - d.first (B k x) + 1), ?_⟩
  intro k x hx
  have hk := hmem k x hx
  have hb := hnext k x hx
  have he := hevent k x hx
  have hslot₁ := hslot k x hx
  have hgate := hplay (N k x) (B k x) he k
  rw [hgate] at hslot₁
  obtain ⟨hr, emitted, hrev, -, hp⟩ := foldPlayStep_range' knobs.speedBound ctrl
    (g (N k x) (B k x)) (t (N k x) (B k x)) (d.first (B k x))
    (d.first (B k x + 1) - d.first (B k x)) (last (N k x)) []
  have hk' : d.first (B k x) ≤ k ∧ k < d.first (B k x + 1) :=
    (Unisono.Solutions.Adaptive.mem_block_iff ..).mp hk
  constructor
  · refine ⟨g (N k x) (B k x) k, t (N k x) (B k x) k, ?_⟩
    have ha : d.first (B k x) + (k - d.first (B k x)) = k := Nat.add_sub_of_le hk'.1
    have hpa := hp (k - d.first (B k x)) (by omega)
    rw [ha] at hpa
    change playAt (foldPlayStep knobs.speedBound ctrl _ _ (last (N k x), [])
      (List.range' (d.first (B k x)) (d.first (B k x + 1) - d.first (B k x)))).2.reverse k =
        some x at hslot₁
    rw [hrev, List.reverse_nil, List.nil_append, hpa] at hslot₁
    apply Prod.ext
    · dsimp only [run, runPlayStep]
      rw [ha]
    · exact hslot₁
  · intro y hy
    dsimp only
    have hb₂ := hnext (k + 1) y hy
    have he₂ := hevent (k + 1) y hy
    rcases block_succ hk (hmem (k + 1) y hy) with heq | ⟨heq, hf⟩
    · rw [heq] at hb₂ he₂ ⊢
      rw [asked_step_eq σ w la hb₂ he₂ hb he,
        show k + 1 - d.first (B k x) = k - d.first (B k x) + 1 by omega]
    · rw [heq] at hf hb₂ he₂ ⊢
      change d.first (B k x + 1) = k + 1 at hf
      rw [hf, Nat.sub_self,
        show k - d.first (B k x) + 1 = d.first (B k x + 1) - d.first (B k x) by omega]
      have hn : N k x + 1 ≤ N (k + 1) y := by
        by_contra h
        have hm := askedNext_monotone σ w la r (show N (k + 1) y ≤ N k x by omega)
        dsimp only at hm
        rw [hb, hb₂] at hm
        omega
      have hsame : last (N (k + 1) y) = last (N k x + 1) :=
        tLastAt_eq_of_no_asked dep lookahead c knobs w la r hn fun n h₁ h₂ ha => by
          have hl := askedNext_monotone σ w la r h₁
          have hu := askedNext_monotone σ w la r h₂.le
          dsimp only at hl hu
          change earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due =
            some (.asked r ((σ.states w la n).askedNext r)) at ha
          rw [askedNext_succ_of_asked σ w la he] at hl
          rw [hb₂] at hu
          have hbn := le_antisymm hu hl
          rw [hbn] at ha
          exact h₂.ne (asked_step_eq σ w la hbn ha hb₂ he₂)
      exact hsame.trans ((hlast _ _ he).trans hr)

/-- Any consecutive plays respect the speed interval on every world. -/
theorem unifiedTightSolution_adj_step (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (hu0 : 0 ≤ knobs.speedBound) (w : World H R) (la : ℕ+) (r : Fin R)
    {k : ℕ} {x y : ℝ}
    (hx : (unifiedTightSolution dep lookahead c knobs).plays w la r k = some x)
    (hy : (unifiedTightSolution dep lookahead c knobs).plays w la r (k + 1) = some y) :
    |y - x - 1| ≤ knobs.speedBound := by
  obtain ⟨before, after, h⟩ := unifiedTightSolution_receiver dep lookahead c knobs w la r
  obtain ⟨⟨g, t, hstep⟩, hnext⟩ := h k x hx
  obtain ⟨g', t', hstep'⟩ := (h _ _ hy).1
  let ctrl := (tightParamsOfDeployment dep lookahead c knobs).playout
  have hp := (playSampleStep_props (ctrl := ctrl) hu0 g t (before k x) k).1
  rw [hstep] at hp
  obtain ⟨v, hv⟩ := hp
  change after k x = some (k,x,v) at hv
  rw [hnext y hy, hv] at hstep'
  exact ((playSampleStep_props (ctrl := ctrl) hu0 g' t' (some (k,x,v)) (k+1)).2
    k x v y rfl (congrArg Prod.snd hstep')).1 rfl

/-- **Deterministic speed bound (`unifiedTightSolution_withinStep`):** on every world `w` (and
hence every outcome of `UnifiedWorld`), adjacent played samples of every speaker satisfy
`|y - x - 1| ≤ knobs.speedBound` whenever `0 ≤ knobs.speedBound`. -/
theorem unifiedTightSolution_withinStep (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (hu0 : 0 ≤ knobs.speedBound) (w : World H R) (la : ℕ+) :
    (unifiedTightSolution dep lookahead c knobs).WithinStep w la knobs.speedBound :=
  fun r _ _ _ hx hy _ _ =>
    unifiedTightSolution_adj_step dep lookahead c knobs hu0 w la r hx hy

omit pop in
private theorem foldPlayStep_strictMono {u : ℝ} {ctrl : Playout ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (guardOf : ℕ → ℝ → Bool) (targetOf : ℕ → ℝ) (start : ℕ) :
    ∀ (n : ℕ) (acc : Option (PlayMemory ℝ) × List (ℕ × ℝ)),
      (∀ a, acc.1 = some a → a.1 < start) →
      (∀ q ∈ acc.2, q.1 < start) →
      let res := foldPlayStep u ctrl guardOf targetOf acc (List.range' start n)
      (∀ a, res.1 = some a → a.1 < start + n)
      ∧ (∀ a, acc.1 = some a → ∃ a', res.1 = some a' ∧ a.1 ≤ a'.1 ∧ a.2.1 ≤ a'.2.1)
      ∧ (∀ q ∈ res.2, q ∉ acc.2 → ∃ a', res.1 = some a' ∧ q.1 ≤ a'.1 ∧ q.2 ≤ a'.2.1)
      ∧ (∀ k y, (k, y) ∈ res.2 → (k, y) ∉ acc.2 →
          (∀ a, acc.1 = some a → a.2.1 < y)
          ∧ (∀ i x, (i, x) ∈ res.2 → (i, x) ∉ acc.2 → i < k → x < y)) := by
  intro n
  induction n generalizing start with
  | zero =>
      intro acc ha_lt _
      refine ⟨fun a ha => by simpa using ha_lt a ha,
        fun a ha => ⟨a, ha, le_rfl, le_rfl⟩,
        fun _ h1 h2 => absurd h1 h2,
        fun _ _ h1 h2 => absurd h1 h2⟩
  | succ n ih =>
      intro acc ha_lt hl_lt
      simp only [foldPlayStep, List.range'_succ, List.foldl_cons]
      have hprop := playSampleStep_props (ctrl := ctrl) hu0 (guardOf start)
        (targetOf start) acc.1 start
      set res0 := playSampleStep u ctrl (guardOf start) (targetOf start) acc.1 start
      cases h2 : res0.2 with
      | none =>
          have hres0_eq : res0.1 = acc.1 := by have := hprop.1; rw [h2] at this; exact this
          have hrec := ih (start + 1) (res0.1, acc.2)
            (fun a ha => Nat.lt_succ_of_lt (ha_lt a (hres0_eq ▸ ha)))
            (fun q hq => Nat.lt_succ_of_lt (hl_lt q hq))
          obtain ⟨g1, g2, g3, g4⟩ := hrec
          refine ⟨fun a ha => by have := g1 a ha; omega,
            fun a ha => g2 a (hres0_eq.symm ▸ ha), g3, fun k y hky hnot => ?_⟩
          obtain ⟨ga, gb⟩ := g4 k y hky hnot
          exact ⟨fun a ha => ga a (hres0_eq.symm ▸ ha), gb⟩
      | some z =>
          obtain ⟨v, hres0_eq⟩ : ∃ v, res0.1 = some (start, z, v) := by
            have := hprop.1; rw [h2] at this; exact this
          have hstep_a : ∀ a, acc.1 = some a → a.2.1 < z := fun a ha => by
            have hp2 := hprop.2 a.1 a.2.1 a.2.2 z ha h2
            by_cases heq : start = a.1 + 1
            · linarith [(abs_le.mp (hp2.1 heq)).1]
            · linarith [hp2.2 heq]
          set acc1 : Option (PlayMemory ℝ) × List (ℕ × ℝ) := (res0.1, (start, z) :: acc.2)
          have hrec := ih (start + 1) acc1
            (fun a ha => by rw [hres0_eq] at ha; injection ha with h; rw [← h]; exact Nat.lt_succ_self _)
            (fun q hq => by
              rcases List.mem_cons.mp hq with rfl | htl
              · exact Nat.lt_succ_self start
              · exact Nat.lt_succ_of_lt (hl_lt q htl))
          obtain ⟨g1, g2, g3, g4⟩ := hrec
          refine ⟨fun a ha => by have := g1 a ha; omega,
            fun a ha => ?_,
            fun q hq hnot => ?_,
            fun k y hky hnot => ?_⟩
          · obtain ⟨a', ha', h1, h2'⟩ := g2 (start, z, v) hres0_eq
            have hlt_a : a.1 < start := ha_lt a ha
            exact ⟨a', ha', by omega, (hstep_a a ha).le.trans h2'⟩
          · by_cases hq1 : q ∈ acc1.2
            · rcases List.mem_cons.mp hq1 with rfl | htl
              · exact g2 (start, z, v) hres0_eq
              · exact absurd htl hnot
            · exact g3 q hq hq1
          · by_cases hky1 : (k, y) ∈ acc1.2
            · rcases List.mem_cons.mp hky1 with hEq | htl
              · injection hEq with hk_eq hy_eq; rw [hk_eq, hy_eq]
                refine ⟨hstep_a, fun i x hix hnotx hilt => ?_⟩
                rcases foldPlayStep_mem_fst_lt guardOf targetOf (start + 1) n acc1
                    (fun q hq => by
                      rcases List.mem_cons.mp hq with rfl | htl'
                      · exact Nat.lt_succ_self start
                      · exact Nat.lt_succ_of_lt (hl_lt q htl'))
                    (i, x) hix with hm | ⟨hge, _⟩
                · rcases List.mem_cons.mp hm with h0 | htl'
                  · injection h0 with hi0 _; omega
                  · exact absurd htl' hnotx
                · omega
              · exact absurd htl hnot
            · obtain ⟨ga, gb⟩ := g4 k y hky hky1
              have hzy : z < y := ga (start, z, v) hres0_eq
              refine ⟨fun a ha => (hstep_a a ha).trans hzy, fun i x hix hnotx hilt => ?_⟩
              by_cases hix1 : (i, x) ∈ acc1.2
              · rcases List.mem_cons.mp hix1 with hEq | htl
                · injection hEq with hi_eq hx_eq; subst hi_eq; subst hx_eq
                  exact hzy
                · exact absurd htl hnotx
              · exact gb i x hix hix1 hilt

private theorem tLastAt_mono_inv (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (hu0 : 0 ≤ knobs.speedBound) (hu1 : knobs.speedBound < 1)
    (w : World H R) (la : ℕ+) (r : Fin R) :
    ∀ n : ℕ,
      (∀ a, tLastAt dep lookahead c knobs w la r n = some a →
        a.1 < (w.speaker r).first (((unifiedTightSolution dep lookahead c knobs).states w la n).askedNext r))
      ∧ (∀ m ≤ n, ∀ a, tLastAt dep lookahead c knobs w la r m = some a →
        ∃ a', tLastAt dep lookahead c knobs w la r n = some a' ∧ a.1 ≤ a'.1 ∧ a.2.1 ≤ a'.2.1) := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set p := tightParamsOfDeployment dep lookahead c knobs
  have hsp : p.knobs.speedBound = knobs.speedBound := rfl
  intro n
  induction n with
  | zero =>
      have ht0 : tLastAt dep lookahead c knobs w la r 0 = none := by
        simp [tLastAt, CodedSolution.states, CodedState.start, State.start,
          runTightHost, runHostStep, AlgState.init, assocGet]
      refine ⟨fun a ha => ?_, fun m hm a ha => ?_⟩
      · rw [ht0] at ha; cases ha
      · obtain rfl : m = 0 := by omega
        rw [ht0] at ha; cases ha
  | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih
      by_cases he : earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due
          = some (.asked r ((σ.states w la n).askedNext r))
      · obtain ⟨g, tg, hl, _⟩ := tLastAt_asked dep lookahead c knobs w la he
        set b := (σ.states w la n).askedNext r
        have hlt_b := (w.speaker r).first_strictMono (Nat.lt_add_one b)
        have hmono := foldPlayStep_strictMono (ctrl := p.playout) (hsp ▸ hu0) (hsp ▸ hu1) g tg
          ((w.speaker r).first b) ((w.speaker r).first (b + 1) - (w.speaker r).first b)
          (tLastAt dep lookahead c knobs w la r n, [])
          ih1 (fun _ h => by cases h)
        have hsucc_b : (σ.states w la (n + 1)).askedNext r = b + 1 :=
          askedNext_succ_of_asked σ w la he
        refine ⟨fun a ha => ?_, fun m hm a ha => ?_⟩
        · rw [hl] at ha; rw [hsucc_b]; have := hmono.1 a ha; omega
        · by_cases hmn : m = n + 1
          · subst hmn; exact ⟨a, ha, le_rfl, le_rfl⟩
          · obtain ⟨a1, ha1, h11, h12⟩ := ih2 m (by omega) a ha
            obtain ⟨a2, ha2, h21, h22⟩ := hmono.2.1 a1 ha1
            exact ⟨a2, hl ▸ ha2, h11.trans h21, h12.trans h22⟩
      · have hsame := tLastAt_succ_of_ne dep lookahead c knobs w la r n he
        have hb_mono : (σ.states w la n).askedNext r ≤ (σ.states w la (n + 1)).askedNext r :=
          askedNext_monotone σ w la r (Nat.le_succ n)
        refine ⟨fun a ha => ?_, fun m hm a ha => ?_⟩
        · rw [hsame] at ha
          exact lt_of_lt_of_le (ih1 a ha) ((w.speaker r).first_strictMono.monotone hb_mono)
        · by_cases hmn : m = n + 1
          · subst hmn; exact ⟨a, ha, le_rfl, le_rfl⟩
          · rw [hsame]; exact ih2 m (by omega) a ha

/-- At any step `n` of a run, any recorded `lastPlayed` index for speaker `r` lies strictly
before `(w.speaker r).first ((σ.states w la n).askedNext r)`. -/
theorem unifiedTightSolution_lastPlayed_lt_first (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (knobs : TightKnobs ℝ) (hu0 : 0 ≤ knobs.speedBound) (hu1 : knobs.speedBound < 1)
    (w : World H R) (la : ℕ+) (r : Fin R) (n : ℕ) {a : PlayMemory ℝ}
    (ha : assocGet (runTightHost (AlgConfig.ofDeployment dep)
        (tightParamsOfDeployment dep lookahead c knobs) (w.host r)
        ((((unifiedTightSolution dep lookahead c knobs).states w la n).views (w.host r)).map
          toAlgEvent)).lastPlayed r none = some a) :
    a.1 < (w.speaker r).first
      (((unifiedTightSolution dep lookahead c knobs).states w la n).askedNext r) :=
  (tLastAt_mono_inv dep lookahead c knobs hu0 hu1 w la r n).1 a ha

/-- **Deterministic strict monotonicity of played capture positions
(`unifiedTightSolution_plays_strictMono`):** whenever `0 ≤ knobs.speedBound < 1`, any two played
samples `i < k` of speaker `r` satisfy `x < y` (even across hardware xruns!). -/
theorem unifiedTightSolution_plays_strictMono (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (hu0 : 0 ≤ knobs.speedBound) (hu1 : knobs.speedBound < 1)
    (w : World H R) (la : ℕ+) (r : Fin R) {i k : ℕ} {x y : ℝ}
    (hik : i < k)
    (hx : (unifiedTightSolution dep lookahead c knobs).plays w la r i = some x)
    (hy : (unifiedTightSolution dep lookahead c knobs).plays w la r k = some y) :
    x < y := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set p := tightParamsOfDeployment dep lookahead c knobs
  have hsp : p.knobs.speedBound = knobs.speedBound := rfl
  obtain ⟨b₁, n₁, hi₁, hb₁, he₁, hx'⟩ := exists_asked_step_of_plays σ w la hx
  obtain ⟨b₂, n₂, hk₂, hb₂, he₂, hy'⟩ := exists_asked_step_of_plays σ w la hy
  have hi_bounds : (w.speaker r).first b₁ ≤ i ∧ i < (w.speaker r).first (b₁ + 1) := by
    simp only [PlaybackDevice.block, List.mem_range'] at hi₁
    obtain ⟨m, hm, hm_eq⟩ := hi₁
    have hlt := (w.speaker r).first_strictMono (Nat.lt_add_one b₁)
    omega
  have hk_bounds : (w.speaker r).first b₂ ≤ k ∧ k < (w.speaker r).first (b₂ + 1) := by
    simp only [PlaybackDevice.block, List.mem_range'] at hk₂
    obtain ⟨m, hm, hm_eq⟩ := hk₂
    have hlt := (w.speaker r).first_strictMono (Nat.lt_add_one b₂)
    omega
  have hb_le : b₁ ≤ b₂ := by
    by_contra hcon
    have hlt : b₂ + 1 ≤ b₁ := by omega
    have hmono := (w.speaker r).first_strictMono.monotone hlt
    omega
  obtain ⟨g₂, tg₂, _, hp₂⟩ := tLastAt_asked dep lookahead c knobs w la he₂
  rw [hp₂] at hy'
  have hyM := List.mem_reverse.mp (playAt_mem hy')
  have hinv₂ := tLastAt_mono_inv dep lookahead c knobs hu0 hu1 w la r n₂
  have hmono₂ := foldPlayStep_strictMono (ctrl := p.playout) (hsp ▸ hu0) (hsp ▸ hu1) g₂ tg₂
    ((w.speaker r).first b₂) ((w.speaker r).first (b₂ + 1) - (w.speaker r).first b₂)
    (tLastAt dep lookahead c knobs w la r n₂, [])
    (fun a ha => hb₂ ▸ hinv₂.1 a ha) (fun _ h => by cases h)
  obtain ⟨ha2_fn, hb2_fn⟩ := hmono₂.2.2.2 k y hyM (fun h => by cases h)
  by_cases hbeq : b₁ = b₂
  · subst hbeq
    obtain rfl := asked_step_eq σ w la hb₁ he₁ hb₂ he₂
    rw [hp₂] at hx'
    have hxM := List.mem_reverse.mp (playAt_mem hx')
    exact hb2_fn i x hxM (fun h => by cases h) hik
  · have hb_lt : b₁ < b₂ := by omega
    have hn_le : n₁ + 1 ≤ n₂ := by
      by_contra hcon
      have hm := askedNext_monotone σ w la r (show n₂ ≤ n₁ by omega)
      dsimp only at hm; omega
    obtain ⟨g₁, tg₁, hl₁, hp₁⟩ := tLastAt_asked dep lookahead c knobs w la he₁
    rw [hp₁] at hx'
    have hxM := List.mem_reverse.mp (playAt_mem hx')
    have hinv₁ := tLastAt_mono_inv dep lookahead c knobs hu0 hu1 w la r n₁
    have hmono₁ := foldPlayStep_strictMono (ctrl := p.playout) (hsp ▸ hu0) (hsp ▸ hu1) g₁ tg₁
      ((w.speaker r).first b₁) ((w.speaker r).first (b₁ + 1) - (w.speaker r).first b₁)
      (tLastAt dep lookahead c knobs w la r n₁, [])
      (fun a ha => hb₁ ▸ hinv₁.1 a ha) (fun _ h => by cases h)
    obtain ⟨a₁, ha₁, _, hx_le_a₁⟩ := hmono₁.2.2.1 (i, x) hxM (fun h => by cases h)
    obtain ⟨a₂, ha₂, _, ha₁_le_a₂⟩ := hinv₂.2 (n₁ + 1) hn_le a₁ (hl₁.symm ▸ ha₁)
    have ha₂_lt_y : a₂.2.1 < y := ha2_fn a₂ ha₂
    linarith

end StepBound

/-! ## Section 5: Deterministic per-link network budget (`WithinBudget`) -/

section BudgetBound

variable [DecidableEq H]

private def tSendCost (cfg : AlgConfig H R ℝ) (o : Option (ℕ × ℕ)) : ℕ :=
  if o.isSome then cfg.capBlock else 0

variable [pop : WorldPrior ℝ]

private def tRunSendsStep (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    (acc : AlgState H R ℝ × List (ℝ × H × AlgMsg H R ℝ × Option (ℕ × ℕ)))
    (e : AlgEvent H R ℝ) :
    AlgState H R ℝ × List (ℝ × H × AlgMsg H R ℝ × Option (ℕ × ℕ)) :=
  let r := stepHost cfg p h acc.1 e
  (r.1, acc.2 ++ r.2.sends.map (Prod.mk e.reading))

private def tRunSends (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    (view : List (AlgEvent H R ℝ)) : List (ℝ × H × AlgMsg H R ℝ × Option (ℕ × ℕ)) :=
  (view.foldl (tRunSendsStep cfg p h) (AlgState.init p.knobs.latGrid, [])).2

private theorem tRunSends_fst (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    (view : List (AlgEvent H R ℝ)) :
    (view.foldl (tRunSendsStep cfg p h) (AlgState.init p.knobs.latGrid, [])).1
      = runTightHost cfg p h view := by
  induction view using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, runTightHost_concat]
      simp [tRunSendsStep, ih]

private theorem tRunSends_append (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    (view : List (AlgEvent H R ℝ)) (e : AlgEvent H R ℝ) :
    tRunSends cfg p h (view ++ [e])
      = tRunSends cfg p h view
        ++ (stepHost cfg p h (runTightHost cfg p h view) e).2.sends.map (Prod.mk e.reading) := by
  unfold tRunSends
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [tRunSendsStep, tRunSends_fst]

private def tLaneSends (cfg : AlgConfig H R ℝ) (l : AlgLane) (j : H)
    (G : List (ℝ × H × AlgMsg H R ℝ × Option (ℕ × ℕ))) : List (ℝ × ℕ) :=
  (G.filter fun x => decide (laneOfMsg x.2.2.1 x.2.2.2 = l ∧ x.2.1 = j)).map fun x =>
    (x.1, tSendCost cfg x.2.2.2)

omit pop in
private theorem foldl_add_snd_eq_sum (xs : List (ℝ × ℕ)) (init : ℕ) :
    xs.foldl (fun s y => s + y.2) init = init + (xs.map Prod.snd).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      omega

omit pop in
private theorem gateOutbound_fits (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (now : ℝ)
    (log : List ((AlgLane × H) × List (ℝ × ℕ)))
    (G : List (ℝ × H × AlgMsg H R ℝ × Option (ℕ × ℕ)))
    (cands : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)))
    (hge : ∀ x ∈ G, x.1 ≤ now)
    (hlog : ∀ l j, ((tLaneSends cfg l j G).filter fun y =>
        decide (now - (physRateBoundK : ℝ) < y.1)).Sublist (assocGet log (l, j) []))
    (hcap : ∀ l j (T : ℝ),
        let w := (tLaneSends cfg l j G).filter fun y =>
          decide (y.1 ≤ T ∧ T - (physRateBoundK : ℝ) < y.1)
        w.length ≤ (laneBudget p l).1 ∧ (w.map Prod.snd).sum ≤ (laneBudget p l).2) :
    let res := gateOutbound p cfg.capBlock now log cands
    let G' := G ++ res.2.map (Prod.mk now)
    (∀ l j, ((tLaneSends cfg l j G').filter fun y =>
        decide (now - (physRateBoundK : ℝ) < y.1)).Sublist (assocGet res.1 (l, j) []))
    ∧ (∀ l j (T : ℝ),
        let w := (tLaneSends cfg l j G').filter fun y =>
          decide (y.1 ≤ T ∧ T - (physRateBoundK : ℝ) < y.1)
        w.length ≤ (laneBudget p l).1 ∧ (w.map Prod.snd).sum ≤ (laneBudget p l).2) := by
  -- Prove by induction on `cands` tracking `(log, sentRev)`
  have hfold : ∀ (cs : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)))
      (log0 : List ((AlgLane × H) × List (ℝ × ℕ)))
      (sent0 : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ))),
      (∀ x ∈ G ++ sent0.reverse.map (Prod.mk now), x.1 ≤ now) →
      (∀ l j, ((tLaneSends cfg l j (G ++ sent0.reverse.map (Prod.mk now))).filter fun y =>
          decide (now - (physRateBoundK : ℝ) < y.1)).Sublist (assocGet log0 (l, j) [])) →
      (∀ l j (T : ℝ),
          let w := (tLaneSends cfg l j (G ++ sent0.reverse.map (Prod.mk now))).filter fun y =>
            decide (y.1 ≤ T ∧ T - (physRateBoundK : ℝ) < y.1)
          w.length ≤ (laneBudget p l).1 ∧ (w.map Prod.snd).sum ≤ (laneBudget p l).2) →
      let out := cs.foldl (fun (acc : List ((AlgLane × H) × List (ℝ × ℕ)) ×
          List (H × AlgMsg H R ℝ × Option (ℕ × ℕ))) c =>
        let (dst, msg, sym?) := c
        let ln := laneOfMsg msg sym?
        let (mCap, fCap) := laneBudget p ln
        let fCost := if sym?.isSome then cfg.capBlock else 0
        let recent := (assocGet acc.1 (ln, dst) []).filter fun x =>
          AlgScalar.lt (sSub now physRateBoundK) x.1
        let usedF := recent.foldl (fun s x => s + x.2) 0
        if recent.length + 1 ≤ mCap && usedF + fCost ≤ fCap then
          (assocSet acc.1 (ln, dst) (recent ++ [(now, fCost)]), c :: acc.2)
        else acc) (log0, sent0)
      (∀ l j, ((tLaneSends cfg l j (G ++ out.2.reverse.map (Prod.mk now))).filter fun y =>
          decide (now - (physRateBoundK : ℝ) < y.1)).Sublist (assocGet out.1 (l, j) []))
      ∧ (∀ l j (T : ℝ),
          let w := (tLaneSends cfg l j (G ++ out.2.reverse.map (Prod.mk now))).filter fun y =>
            decide (y.1 ≤ T ∧ T - (physRateBoundK : ℝ) < y.1)
          w.length ≤ (laneBudget p l).1 ∧ (w.map Prod.snd).sum ≤ (laneBudget p l).2) := by
    intro cs
    induction cs with
    | nil => intro log0 sent0 _ hl hc; exact ⟨hl, hc⟩
    | cons c cs ih =>
        intro log0 sent0 hge0 hl0 hc0
        rcases c with ⟨dst, msg, sym?⟩
        dsimp only [List.foldl_cons]
        set ln := laneOfMsg msg sym?
        set fCost := if sym?.isSome then cfg.capBlock else 0
        set recent := (assocGet log0 (ln, dst) []).filter fun x =>
          AlgScalar.lt (sSub now physRateBoundK) x.1
        set usedF := recent.foldl (fun s x => s + x.2) 0
        by_cases hok : (decide (recent.length + 1 ≤ (laneBudget p ln).1)
            && decide (usedF + fCost ≤ (laneBudget p ln).2)) = true
        · simp only [hok, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          obtain ⟨hmlen, hfcost⟩ := hok
          dsimp only [usedF] at hfcost
          rw [foldl_add_snd_eq_sum, zero_add] at hfcost
          set G0 := G ++ sent0.reverse.map (Prod.mk now)
          have hG1 : G ++ ((dst, msg, sym?) :: sent0).reverse.map (Prod.mk now)
              = G0 ++ [(now, dst, msg, sym?)] := by
            simp [G0, List.reverse_cons, List.map_append, List.append_assoc]
          have hge1 : ∀ x ∈ G ++ ((dst, msg, sym?) :: sent0).reverse.map (Prod.mk now),
              x.1 ≤ now := by
            rw [hG1]
            intro x hx
            rcases List.mem_append.mp hx with h0 | h1
            · exact hge0 x h0
            · simp only [List.mem_singleton] at h1; rw [h1]
          have hphysPos : (0 : ℝ) < (physRateBoundK : ℝ) := by
            rw [physRateBoundK_real]; norm_num
          have hltNow : now - (physRateBoundK : ℝ) < now := by linarith
          refine ih _ _ hge1 (fun l j => ?_) (fun l j T => ?_)
          · rw [hG1]
            unfold tLaneSends
            rw [List.filter_append, List.map_append, List.filter_append]
            by_cases hlj : ln = l ∧ dst = j
            · rcases hlj with ⟨rfl, rfl⟩
              rw [assocGet_assocSet_self]
              have hnew : (([(now, dst, msg, sym?)].filter fun x =>
                  decide (laneOfMsg x.2.2.1 x.2.2.2 = ln ∧ x.2.1 = dst)).map fun x =>
                    (x.1, tSendCost cfg x.2.2.2)).filter
                  (fun y => decide (now - (physRateBoundK : ℝ) < y.1))
                  = [(now, fCost)] := by
                simp [ln, fCost, tSendCost, hltNow]
              rw [hnew]
              refine List.Sublist.append ?_ (List.Sublist.refl _)
              have hsub := hl0 ln dst
              have hf := hsub.filter (fun y : ℝ × ℕ => decide (now - (physRateBoundK : ℝ) < y.1))
              rw [List.filter_filter] at hf
              have hid : ((tLaneSends cfg ln dst G0).filter fun y =>
                    decide (now - (physRateBoundK : ℝ) < y.1)
                      && decide (now - (physRateBoundK : ℝ) < y.1))
                  = (tLaneSends cfg ln dst G0).filter fun y =>
                      decide (now - (physRateBoundK : ℝ) < y.1) := by
                refine List.filter_congr fun y _ => by simp
              rw [hid] at hf
              exact hf
            · have hne : (ln, dst) ≠ (l, j) := fun heq => hlj ⟨congrArg Prod.fst heq,
                congrArg Prod.snd heq⟩
              rw [assocGet_assocSet_ne _ hne]
              have hnil : ([(now, dst, msg, sym?)].filter fun x =>
                  decide (laneOfMsg x.2.2.1 x.2.2.2 = l ∧ x.2.1 = j)) = [] := by
                simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
                split_ifs with h
                · exact absurd ⟨h.1, h.2⟩ hlj
                · rfl
              rw [hnil]; simp only [List.map_nil, List.filter_nil, List.append_nil]
              exact hl0 l j
          · dsimp only
            rw [hG1]
            unfold tLaneSends
            rw [List.filter_append, List.map_append, List.filter_append]
            by_cases hlj : ln = l ∧ dst = j
            · rcases hlj with ⟨rfl, rfl⟩
              by_cases hT : now ≤ T ∧ T - (physRateBoundK : ℝ) < now
              · have hnew : (([(now, dst, msg, sym?)].filter fun x =>
                    decide (laneOfMsg x.2.2.1 x.2.2.2 = ln ∧ x.2.1 = dst)).map fun x =>
                      (x.1, tSendCost cfg x.2.2.2)).filter
                    (fun y => decide (y.1 ≤ T ∧ T - (physRateBoundK : ℝ) < y.1))
                    = [(now, fCost)] := by
                  simp [ln, fCost, tSendCost, hT.1, hT.2]
                rw [hnew]
                have hsubW : ((tLaneSends cfg ln dst G0).filter fun y =>
                    decide (y.1 ≤ T ∧ T - (physRateBoundK : ℝ) < y.1)).Sublist recent := by
                  have h1 : ((tLaneSends cfg ln dst G0).filter fun y =>
                      decide (y.1 ≤ T ∧ T - (physRateBoundK : ℝ) < y.1)).Sublist
                      ((tLaneSends cfg ln dst G0).filter fun y =>
                        decide (now - (physRateBoundK : ℝ) < y.1)) := by
                    refine List.monotone_filter_right _ fun y hy => ?_
                    simp only [decide_eq_true_eq] at hy ⊢
                    linarith [hT.1, hy.2]
                  have h2 := (hl0 ln dst).filter
                    (fun y : ℝ × ℕ => decide (now - (physRateBoundK : ℝ) < y.1))
                  rw [List.filter_filter] at h2
                  have hid : ((tLaneSends cfg ln dst G0).filter fun y =>
                        decide (now - (physRateBoundK : ℝ) < y.1)
                          && decide (now - (physRateBoundK : ℝ) < y.1))
                      = (tLaneSends cfg ln dst G0).filter fun y =>
                          decide (now - (physRateBoundK : ℝ) < y.1) :=
                    List.filter_congr fun _ _ => by simp
                  rw [hid] at h2
                  exact h1.trans h2
                have hlenW := hsubW.length_le
                have hsumW : (((tLaneSends cfg ln dst G0).filter fun y =>
                    decide (y.1 ≤ T ∧ T - (physRateBoundK : ℝ) < y.1)).map Prod.snd).sum
                    ≤ (recent.map Prod.snd).sum :=
                  (hsubW.map Prod.snd).sum_le_sum (fun _ _ => Nat.zero_le _)
                simp only [List.length_append, List.length_singleton, List.map_append,
                  List.map_singleton, List.sum_append, List.sum_singleton]
                unfold tLaneSends at hlenW hsumW
                exact ⟨by omega, by omega⟩
              · have hnew : (([(now, dst, msg, sym?)].filter fun x =>
                    decide (laneOfMsg x.2.2.1 x.2.2.2 = ln ∧ x.2.1 = dst)).map fun x =>
                      (x.1, tSendCost cfg x.2.2.2)).filter
                    (fun y => decide (y.1 ≤ T ∧ T - (physRateBoundK : ℝ) < y.1))
                    = [] := by
                  simp [ln, hT]
                rw [hnew, List.append_nil]
                exact hc0 ln dst T
            · have hnil : ([(now, dst, msg, sym?)].filter fun x =>
                  decide (laneOfMsg x.2.2.1 x.2.2.2 = l ∧ x.2.1 = j)) = [] := by
                simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
                split_ifs with h
                · exact absurd ⟨h.1, h.2⟩ hlj
                · rfl
              rw [hnil]; simp only [List.map_nil, List.filter_nil, List.append_nil]
              exact hc0 l j T
        · simp only [hok, Bool.false_eq_true, ↓reduceIte]
          exact ih log0 sent0 hge0 hl0 hc0
  simpa [gateOutbound] using hfold cands log [] (by simpa using hge) (by simpa using hlog)
    (by simpa using hcap)

private theorem tRunSends_fits (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    {view : List (AlgEvent H R ℝ)} (hsort : view.Pairwise fun a b => a.reading ≤ b.reading) :
    let st := runTightHost cfg p h view
    let G := tRunSends cfg p h view
    (∀ x ∈ G, ∀ e, (∀ y ∈ view, y.reading ≤ e) → x.1 ≤ e)
    ∧ (∀ l j (now : ℝ), (∀ y ∈ view, y.reading ≤ now) →
        ((tLaneSends cfg l j G).filter fun y =>
          decide (now - (physRateBoundK : ℝ) < y.1)).Sublist (assocGet st.log (l, j) []))
    ∧ (∀ l j (T : ℝ),
        let w := (tLaneSends cfg l j G).filter fun y =>
          decide (y.1 ≤ T ∧ T - (physRateBoundK : ℝ) < y.1)
        w.length ≤ (laneBudget p l).1 ∧ (w.map Prod.snd).sum ≤ (laneBudget p l).2) := by
  induction view using List.reverseRecOn with
  | nil =>
      exact ⟨(fun _ h => by cases h), (fun _ _ _ _ => List.nil_sublist _),
        (fun _ _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)⟩
  | append_singleton xs e ih =>
      rcases e with ⟨now, obs⟩
      have hxs : xs.Pairwise fun a b => a.reading ≤ b.reading :=
        (List.pairwise_append.mp hsort).1
      have hle_e : ∀ y ∈ xs, y.reading ≤ now := fun y hy =>
        (List.pairwise_append.mp hsort).2.2 y hy ⟨now, obs⟩ (List.mem_singleton_self _)
      obtain ⟨hge_xs, hlog_xs, hcap_xs⟩ := ih hxs
      let o : AlgOutcome H R ℝ := match obs with
        | .handed frames reported =>
            stepHanded cfg p h (runTightHost cfg p h xs) now frames reported
        | .asked r outputs reported =>
            stepAsked cfg p h (runTightHost cfg p h xs) now r outputs reported
        | .received origin contents brought stamp =>
            stepReceived cfg p h (runTightHost cfg p h xs) now origin contents
              brought stamp
        | .timer => stepTimer cfg p h (runTightHost cfg p h xs) now
      let cands : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)) :=
        (if h = cfg.sender then o.audio else []).map (fun a => (a.1, a.2.1, some a.2.2))
          ++ o.ctrl.map fun (c : H × AlgMsg H R ℝ) => (c.1, c.2, none)
      have hkeep : o.state.log = (runTightHost cfg p h xs).log := by
        dsimp only [o]
        cases obs with
        | handed _ _ => rfl
        | asked _ _ _ => rfl
        | received o' c' b' s' => exact (stepReceived_keeps_lastPlayed cfg p h _ _ o' c' b' s').2
        | timer => simp only [stepTimer]; split_ifs <;> rfl
      have hlog_eq : (stepHost cfg p h (runTightHost cfg p h xs) ⟨now, obs⟩).1.log
          = (gateOutbound p cfg.capBlock now (runTightHost cfg p h xs).log cands).1 := by
        unfold stepHost; dsimp only
        cases obs <;> (dsimp only [o, cands] at hkeep ⊢; rw [hkeep])
      have hgate := gateOutbound_fits cfg p now (runTightHost cfg p h xs).log
        (tRunSends cfg p h xs) cands
        (fun x hx => hge_xs x hx now hle_e)
        (fun l j => hlog_xs l j now hle_e) hcap_xs
      have hGeq : tRunSends cfg p h (xs ++ [⟨now, obs⟩])
          = tRunSends cfg p h xs
            ++ (gateOutbound p cfg.capBlock now (runTightHost cfg p h xs).log cands).2.map
              (Prod.mk now) := by
        rw [tRunSends_append]
        unfold stepHost; dsimp only
        cases obs <;> (dsimp only [o, cands] at hkeep ⊢; rw [hkeep])
      refine ⟨?_, ?_, ?_⟩
      · intro x hx now' hnow
        rw [hGeq] at hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hge_xs x h1 now' fun y hy => hnow y (List.mem_append_left _ hy)
        · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h2
          exact hnow ⟨now, obs⟩ (List.mem_append_right _ (List.mem_singleton_self _))
      · intro l j now' hnow
        rw [runTightHost_concat, hlog_eq, hGeq]
        have he_le : now ≤ now' :=
          hnow ⟨now, obs⟩ (List.mem_append_right _ (List.mem_singleton_self _))
        exact (List.monotone_filter_right _ fun y hy => by
            simp only [decide_eq_true_eq] at hy ⊢; linarith).trans (hgate.1 l j)
      · intro l j T
        rw [hGeq]
        exact hgate.2 l j T

private theorem tSent_forall₂_runSends (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (w : World H R) (la : ℕ+) (i : H) (n : ℕ) :
    List.Forall₂ (fun (s : Sent H) (x : ℝ × H × AlgMsg H R ℝ × Option (ℕ × ℕ)) =>
        (w.clock i).read s.time = x.1 ∧ s.destination = x.2.1
          ∧ s.frames ≤ tSendCost (AlgConfig.ofDeployment dep) x.2.2.2)
      (((unifiedTightSolution dep lookahead c knobs).states w la n).sent.filter
        fun s => s.origin = i)
      (tRunSends (AlgConfig.ofDeployment dep)
        (tightParamsOfDeployment dep lookahead c knobs) i
        ((((unifiedTightSolution dep lookahead c knobs).states w la n).views i).map
          toAlgEvent)) := by
  induction n with
  | zero => exact List.Forall₂.nil
  | succ n ih =>
      obtain ⟨h, obs, hv, hs, -⟩ :=
        states_succ_cases (unifiedTightSolution dep lookahead c knobs) w la n
      rw [hv, hs, List.filter_append]
      by_cases hh : h = i
      · subst hh
        rw [Function.update_self, List.map_append, List.map_singleton, tRunSends_append,
          unifiedTightSolution_append]
        refine List.rel_append ih ?_
        rw [List.filter_eq_self.2 fun s hs => ?_]
        · simp only [AlgAction.toCodedAction, List.map_map]
          rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
          intro x _
          refine ⟨rfl, rfl, ?_⟩
          rcases x with ⟨dst, msg, sym?⟩
          cases sym? with
          | none => simp [CodedSend.authorize, codedSendOf, CodedSend.cost, tSendCost]
          | some g =>
              simp only [codedSendOf, tSendCost, Option.isSome_some, ↓reduceIte]
              set fk := DerivedParams.fecKPos (tightParamsOfDeployment dep lookahead c knobs)
              have hle : ∀ (H0 : Finset ℕ), (CodedSend.authorize H0 (CodedSend.fec (fecGroup
                  fk (AlgConfig.ofDeployment dep).capBlock g.1) g.2)).cost
                  ≤ (fecGroup fk (AlgConfig.ofDeployment dep).capBlock g.1).maxBlockSize := by
                intro H0
                unfold CodedSend.authorize
                dsimp only
                split_ifs <;> simp [CodedSend.cost]
              refine (hle _).trans (Finset.sup_le fun j _ => ?_)
              simp only [fecGroup, Nat.card_Ico]
              have : (g.1 * (fk : ℕ) + j + 1) * (AlgConfig.ofDeployment dep).capBlock
                  - (g.1 * (fk : ℕ) + j) * (AlgConfig.ofDeployment dep).capBlock
                  = (AlgConfig.ofDeployment dep).capBlock := by
                rw [← Nat.sub_mul]; simp
              omega
        · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hs; simp
      · rw [Function.update_of_ne (Ne.symm hh),
          (List.filter_eq_nil_iff (l := List.map _ _)).2 fun s hs => ?_, List.append_nil]
        · exact ih
        · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hs; simpa using hh

omit pop in
private theorem sum_filter_algLanes {α : Type} (lane : α → AlgLane) (f : α → ℕ)
    (q : α → Bool) (xs : List α) :
    ((xs.filter q).map f).sum
      = ((xs.filter fun x => q x && decide (lane x = .ping)).map f).sum
        + ((xs.filter fun x => q x && decide (lane x = .pong)).map f).sum
        + ((xs.filter fun x => q x && decide (lane x = .sync)).map f).sum
        + ((xs.filter fun x => q x && decide (lane x = .feedback)).map f).sum
        + ((xs.filter fun x => q x && decide (lane x = .audioFresh)).map f).sum
        + ((xs.filter fun x => q x && decide (lane x = .audioRetx)).map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      by_cases hq : q x = true
      · cases hl : lane x <;>
          simp [hq, hl, ih] <;> omega
      · simp only [List.filter_cons, hq, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih]

/-- **Deterministic per-link network budget (`unifiedTightSolution_withinBudget`):** on **every**
outcome `p : UnifiedSpace H R` of `UnifiedWorld`, every directed link carries at most
`(dep.messages, dep.frames)` per true-time second. -/
theorem unifiedTightSolution_withinBudget [TimingSupport pop] (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) :
    (unifiedTightSolution dep lookahead c knobs).WithinBudget
      (unifiedWorld dep p) la dep.messages dep.frames := by
  set dp := tightParamsOfDeployment dep lookahead c knobs
  set cfg := AlgConfig.ofDeployment dep
  set w := unifiedWorld dep p
  have hlanes : dp.pingMsgs + dp.pongMsgs + dp.syncMsgs + dp.fbMsgs
      + dp.freshMsgs + dp.retxMsgs = dep.messages
      ∧ dp.freshFrames + dp.retxFrames = dep.frames :=
    deriveParams_lanes cfg (lookahead : ℕ) (EvalWeights.ofWeights c) knobs
  have hclock : ∀ i t, (w.clock i).read (t + 1) - (w.clock i).read t < (physRateBoundK : ℝ) :=
    fun i t => by
    have h1 := unifiedWorld_clock_sub_lt_phys dep p i (lt_add_of_pos_right t zero_lt_one)
    rwa [add_sub_cancel_left, mul_one] at h1
  intro n i j t
  dsimp only
  set st := (unifiedTightSolution dep lookahead c knobs).states w la n
  set G := tRunSends cfg dp i ((st.views i).map toAlgEvent)
  set q : ℝ × H × AlgMsg H R ℝ × Option (ℕ × ℕ) → Bool := fun x =>
    decide (x.2.1 = j ∧ (w.clock i).read t ≤ x.1 ∧ x.1 < (w.clock i).read (t + 1))
  have hmono := (w.clock i).strictMono
  have hF := List.rel_filter
    (p := fun s : Sent H => decide (s.destination = j ∧ t ≤ s.time ∧ s.time < t + 1)) (q := q)
    (fun s x hsx => by
      obtain ⟨h1, h2, -⟩ := hsx
      simp only [q, decide_eq_true_eq]
      rw [← h1, ← h2, hmono.le_iff_le, hmono.lt_iff_lt])
    (tSent_forall₂_runSends dep lookahead c knobs w la i n)
  have hwin : (st.sent.filter fun s => s.origin = i ∧ s.destination = j ∧ t ≤ s.time
      ∧ s.time < t + 1) = (st.sent.filter fun s => s.origin = i).filter
        fun s => decide (s.destination = j ∧ t ≤ s.time ∧ s.time < t + 1) := by
    rw [List.filter_filter]
    refine List.filter_congr fun s _ => ?_
    by_cases ho : s.origin = i <;> simp [ho]
  have hfits := (tRunSends_fits cfg dp i
    ((List.pairwise_map (f := toAlgEvent)).2
      (views_reading_sorted (unifiedTightSolution dep lookahead c knobs) w la i n).1)).2.2
  have hlane : ∀ l, (G.filter fun x => q x && decide (laneOfMsg x.2.2.1 x.2.2.2 = l)).length
        ≤ (laneBudget dp l).1
      ∧ ((G.filter fun x => q x && decide (laneOfMsg x.2.2.1 x.2.2.2 = l)).map
        fun x => tSendCost cfg x.2.2.2).sum ≤ (laneBudget dp l).2 := by
    intro l
    have hsub : ((G.filter fun x => q x && decide (laneOfMsg x.2.2.1 x.2.2.2 = l)).map
        fun x => (x.1, tSendCost cfg x.2.2.2)).Sublist
        ((tLaneSends cfg l j G).filter fun x =>
          decide (x.1 ≤ (w.clock i).read (t + 1)
            ∧ (w.clock i).read (t + 1) - (physRateBoundK : ℝ) < x.1)) := by
      unfold tLaneSends
      rw [List.filter_map, List.filter_filter]
      refine (List.monotone_filter_right _ fun x hx => ?_).map _
      simp only [q, Bool.and_eq_true, decide_eq_true_eq, Function.comp_apply] at hx ⊢
      obtain ⟨⟨hj, h1, h2⟩, hl⟩ := hx
      have hlt : (w.clock i).read (t + 1) - (physRateBoundK : ℝ) < x.1 := by
        linarith [hclock i t, h1]
      exact ⟨⟨le_of_lt h2, hlt⟩, hl, hj⟩
    obtain ⟨h1, h2⟩ := hfits l j ((w.clock i).read (t + 1))
    refine ⟨?_, ?_⟩
    · have hl := hsub.length_le; rw [List.length_map] at hl; exact hl.trans h1
    · have hs := (hsub.map Prod.snd).sum_le_sum (fun _ _ => Nat.zero_le _)
      rw [List.map_map] at hs
      exact hs.trans h2
  rw [hwin]
  refine ⟨?_, (forall₂_sum_le (fun s x hsx => hsx.2.2) hF).trans ?_⟩
  · have hsum1 : ∀ (xs : List (ℝ × H × AlgMsg H R ℝ × Option (ℕ × ℕ))),
        (xs.map fun _ => (1 : ℕ)).sum = xs.length := by
      intro xs
      induction xs with
      | nil => simp
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
    rw [hF.length_eq, ← hsum1,
      sum_filter_algLanes (fun x => laneOfMsg x.2.2.1 x.2.2.2) (fun _ => 1) q G,
      hsum1, hsum1, hsum1, hsum1, hsum1, hsum1, ← hlanes.1]
    have h1 := (hlane .ping).1; have h2 := (hlane .pong).1; have h3 := (hlane .sync).1
    have h4 := (hlane .feedback).1; have h5 := (hlane .audioFresh).1
    have h6 := (hlane .audioRetx).1
    simp only [laneBudget] at h1 h2 h3 h4 h5 h6
    omega
  · change ((G.filter q).map fun x => tSendCost cfg x.2.2.2).sum ≤ dep.frames
    rw [sum_filter_algLanes (fun x => laneOfMsg x.2.2.1 x.2.2.2) _ q G, ← hlanes.2]
    have h1 := (hlane .ping).2; have h2 := (hlane .pong).2; have h3 := (hlane .sync).2
    have h4 := (hlane .feedback).2; have h5 := (hlane .audioFresh).2
    have h6 := (hlane .audioRetx).2
    simp only [laneBudget] at h1 h2 h3 h4 h5 h6
    omega

end BudgetBound

end Unisono.Solutions.Tight
