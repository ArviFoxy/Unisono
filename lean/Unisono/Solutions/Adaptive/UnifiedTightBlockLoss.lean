-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.CodedRecovery
public import Unisono.Solutions.Adaptive.UnifiedTightInputLoss
public import Unisono.Solutions.Adaptive.UnifiedTightWindowRun
import Unisono.Spec.Topologies

/-!
# From physical receipts to delivery failures at playback

Price each attempted window using the grid level on its side of the
receiver's switch. A request can arrive before that deadline or leave
extra time. The two corrections compare the same set of alternatives,
including the regulator's second position on resumption.
-/
@[expose] public noncomputable section

set_option linter.concreteInstances false

namespace Unisono.Solutions.Tight

open scoped ENNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

variable {H : Type} {R : ℕ}

private theorem frame_range (la : ℕ+) {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    |(j : ℝ) - x| < (la : ℕ) ↔
      ⌊x⌋₊ - ((la : ℕ) - 1) ≤ j ∧
      j ≤ ⌊x⌋₊ + (if (⌊x⌋₊ : ℝ) < x then (la : ℕ) else (la : ℕ) - 1) := by
  have hla := la.pos
  have hf := Nat.floor_le hx
  have hc := Nat.lt_floor_add_one x
  rw [abs_lt]
  have hl : -(↑(la : ℕ) : ℝ) < (j : ℝ) - x ↔ ⌊x⌋₊ < j + (la : ℕ) := by
    constructor
    · intro h
      exact_mod_cast (show (⌊x⌋₊ : ℝ) < (j : ℝ) + (la : ℕ) by linarith only [hf,h])
    · intro h
      have h' : (⌊x⌋₊ : ℝ) + 1 ≤ (j : ℝ) + (la : ℕ) := by exact_mod_cast Nat.succ_le_of_lt h
      linarith only [hc,h']
  rw [hl]
  refine and_congr (by omega) ?_
  split
  next h =>
    constructor
    · intro h'
      have hle : j < ⌊x⌋₊ + (la : ℕ) + 1 := by
        exact_mod_cast (show (j : ℝ) < (⌊x⌋₊ : ℝ) + (la : ℕ) + 1 by linarith only [hc,h'])
      omega
    · intro h'
      have hle : (j : ℝ) ≤ (⌊x⌋₊ : ℝ) + (la : ℕ) := by exact_mod_cast h'
      linarith only [h,hle]
  next h =>
    rw [show j ≤ ⌊x⌋₊ + ((la : ℕ) - 1) ↔ j < ⌊x⌋₊ + (la : ℕ) by omega]
    rw [← Nat.cast_lt (α := ℝ), Nat.cast_add, sub_lt_iff_lt_add, add_comm _ x, le_antisymm hf (not_lt.mp h)]

private theorem div_range {bs lo hi b : ℕ} (hbs : 0 < bs) (h : lo ≤ hi) :
    lo / bs ≤ b ∧ b ≤ hi / bs ↔ ∃ j, lo ≤ j ∧ j ≤ hi ∧ j / bs = b := by
  constructor
  · rintro ⟨hl,hh⟩
    refine ⟨max lo (b*bs), le_max_left _ _, max_le h ((Nat.le_div_iff_mul_le hbs).mp hh),
      le_antisymm (Nat.le_of_lt_succ ?_) ((Nat.le_div_iff_mul_le hbs).mpr (le_max_right _ _))⟩
    apply (Nat.div_lt_iff_lt_mul hbs).mpr
    exact max_lt ((Nat.div_lt_iff_lt_mul hbs).mp (Nat.lt_succ_of_le hl))
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hbs)
  · rintro ⟨j,hl,hh,rfl⟩
    exact ⟨Nat.div_le_div_right hl, Nat.div_le_div_right hh⟩

theorem blockRange_spec (la : ℕ+) {bs : ℕ} (hbs : 0 < bs) {x : ℝ} (hx : 0 ≤ x) (b : ℕ) :
    let range := blockRange bs (la : ℕ) x
    b ∈ List.range' range.1 (range.2 + 1 - range.1) ↔
      ∃ j : ℕ, |(j : ℝ) - x| < (la : ℕ) ∧ j / bs = b := by
  intro range
  rw [List.mem_range'_1]
  have he : range = ((⌊x⌋₊ - ((la : ℕ) - 1)) / bs,
      (⌊x⌋₊ + (if (⌊x⌋₊ : ℝ) < x then (la : ℕ) else (la : ℕ) - 1)) / bs) := by
    simp only [range, blockRange, show AlgScalar.floorNat x = ⌊x⌋₊ from rfl,
      show (AlgScalar.lt (AlgScalar.ofNat ⌊x⌋₊) x = true) ↔ (⌊x⌋₊ : ℝ) < x from decide_eq_true_iff]
  rw [show (range.1 ≤ b ∧ b < range.1 + (range.2 + 1 - range.1)) ↔
    range.1 ≤ b ∧ b ≤ range.2 by omega, he, div_range hbs (by omega)]
  simp only [frame_range la hx, and_assoc]

/-- A remote host can gain frames only on arrival. The event queue
ranks every request ahead of a same-time arrival, including FEC. -/
private theorem remote_gain_lt_asked [DecidableEq H] {Msg : Type} (σ : CodedSolution H R Msg)
    (w : World H R) (la : ℕ+) (r : Fin R) (h : H) (hr : h ≠ w.sender) (i k : ℕ)
    (hg : k ∈ (σ.states w la (i+1)).held h)
    (hn : k ∉ (σ.states w la i).held h) :
    σ.eventTime w la i < (w.speaker r).asked ((σ.states w la i).askedNext r) := by
  let st := σ.states w la i
  obtain ⟨e,he⟩ := earliest_exists (st.toState.key w) st.toState.due_ne_nil
  change k ∈ (st.step σ w la).held h at hg
  change k ∉ st.held h at hn
  unfold CodedState.step at hg
  rw [he] at hg
  cases e with
  | handed b => simp [CodedState.handle_held, hr, hn] at hg
  | asked r' b =>
    by_cases hh : h = w.host r'
    · subst h; simp [CodedState.handle_held, Observation.frames, hn] at hg
    · simp [CodedState.handle_held, hh, hn] at hg
  | timer j =>
    cases he' : st.timers[j]? with
    | none => simp [he', hn] at hg
    | some u =>
      by_cases hh : h = u.host
      · subst h; simp [he', CodedState.handle_held, Observation.frames, hn] at hg
      · simp [he', CodedState.handle_held, hh, hn] at hg
  | arrival j =>
    have ht : σ.eventTime w la i = (st.toState.key w (.arrival j)).1 := by
      unfold CodedSolution.eventTime
      rw [he]
    rw [ht]
    rcases (earliest_spec_lex _ _ _ he).2 (.asked r (st.askedNext r))
        (st.toState.asked_mem_due r) with hlt | ⟨_,hrank⟩
    · exact hlt
    · simp only [State.key] at hrank
      have := r.isLt
      omega

/-- Local capture may precede a request at the same time. -/
def receiptTest (remote : Bool) (a t : ℝ) : Bool :=
  if remote then AlgScalar.lt a t else AlgScalar.le a t

def receiptLower (remote : Bool) (s : Service) : ℕ :=
  (!(if remote then s.strict else s.inclusive)).toNat

private theorem noRequest_lower (remote : Bool) : receiptLower remote ⟨true,true,true⟩ = 0 := by
  cases remote <;> rfl

section Receipts
variable [DecidableEq H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (p : UnifiedSpace H R) (r : Fin R)

include hk in
private theorem held_iff_first_frame [population : WorldPrior ℝ] [TimingSupport population] (n j b : ℕ)
    (hj : j / (AlgConfig.ofDeployment dep).capBlock = b) :
    let σ := unifiedTightSolution dep la c kn
    let held := (σ.states (unifiedWorld dep p) la n).held (dep.host r)
    j ∈ held ↔ b * (AlgConfig.ofDeployment dep).capBlock ∈ held := by
  have hb : 0 < (AlgConfig.ofDeployment dep).capBlock := by
    rw [capBlock_eq]; exact dep.devBlockSize_pos none
  have he := hj.trans (Nat.mul_div_cancel b hb).symm
  have h := (tightHeldInv_run dep la c hk p la (lt_of_le_of_lt
    (Nat.zero_le r.val) r.isLt) n).transport_whole (dep.host r)
  exact ⟨fun h' => h _ h' _ he, fun h' => h _ h' _ he.symm⟩

/-- The state at step n excludes that event. Earlier receipt times
suffice and later times are impossible, with no assumption about ties. -/
theorem blockReceipt_bounds [WorldPrior ℝ] (kn : TightKnobs ℝ) (w : World H R) (b n : ℕ)
    (ht : (unifiedTightSolution dep la c kn).eventTime w la n =
      (w.speaker r).asked (((unifiedTightSolution dep la c kn).states w la n).askedNext r)) :
    let σ := unifiedTightSolution dep la c kn
    let first := blockReceipt dep la c kn w r b
    let held := b * (AlgConfig.ofDeployment dep).capBlock ∈ (σ.states w la n).held (dep.host r)
    (first.any (fun t => decide (t < σ.eventTime w la n)) → held) ∧
    (held → first.any (fun t => receiptTest (decide (dep.host r ≠ w.sender)) t (σ.eventTime w la n))) := by
  intro σ first held
  let k := b * (AlgConfig.ofDeployment dep).capBlock
  have hh : held → ∃ i, k ∈ (σ.states w la (i+1)).held (dep.host r) ∧ i < n := by
    intro h
    cases n with
    | zero => cases h
    | succ i => exact ⟨i,h,Nat.lt_succ_self i⟩
  dsimp only [first, blockReceipt]
  split
  next he =>
    constructor
    · intro ht
      have ht' : σ.eventTime w la (Nat.find he) < σ.eventTime w la n := of_decide_eq_true ht
      have hi : Nat.find he < n := lt_of_not_ge fun h =>
        (not_lt_of_ge (σ.eventTime_mono w la h)) ht'
      exact Unisono.Solutions.Adaptive.codedSolution_held_mono σ w la (dep.host r)
        (Nat.succ_le_of_lt hi) (Nat.find_spec he)
    · intro h
      obtain ⟨i,hi,hin⟩ := hh h
      have hle := (Nat.find_min' he hi).trans hin.le
      by_cases hr : dep.host r = w.sender
      · have hn : ¬decide (dep.host r ≠ w.sender) = true := fun h => (of_decide_eq_true h) hr
        rw [Option.any_some, receiptTest, ite_eq_right hn]
        exact decide_eq_true (σ.eventTime_mono w la hle)
      have hnew : k ∉ (σ.states w la (Nat.find he)).held (dep.host r) := by
        intro hg
        obtain ⟨j,hj,hlt⟩ : ∃ j, k ∈ (σ.states w la (j+1)).held (dep.host r) ∧ j < Nat.find he := by
          generalize Nat.find he = m at hg ⊢
          cases m with
          | zero => cases hg
          | succ j => exact ⟨j,hg,Nat.lt_succ_self j⟩
        exact Nat.find_min he hlt hj
      have hc := remote_gain_lt_asked σ w la r _ hr _ k (Nat.find_spec he) hnew
      have hm := (w.speaker r).asked_mono
        (Unisono.Solutions.Adaptive.askedNext_monotone σ w la r hle)
      rw [Option.any_some, receiptTest, ite_eq_left (decide_eq_true hr)]
      exact decide_eq_true ((hc.trans_le hm).trans_eq ht.symm)
  next he =>
    refine ⟨by simp, fun h => ?_⟩
    obtain ⟨i,hi,_⟩ := hh h
    exact (he ⟨i,hi⟩).elim

include hk in
/-- A single receipt timestamp represents every frame in a block, even
after a parity recovery or an eviction from the controller's cache. -/
theorem demandAt_receipt_bounds [population : WorldPrior ℝ] [TimingSupport population] (n sw : ℕ)
    (ht : (unifiedTightSolution dep la c kn).eventTime (unifiedWorld dep p) la n =
      ((unifiedWorld dep p).speaker r).asked
        (((unifiedTightSolution dep la c kn).states (unifiedWorld dep p) la n).askedNext r))
    (old new x : ℝ) :
    let w := unifiedWorld dep p
    let σ := unifiedTightSolution dep la c kn
    let t := σ.eventTime w la n
    let got := blockReceipt dep la c kn w r
    let win := demandAt (AlgConfig.ofDeployment dep).capBlock (la : ℕ) sw old new x
    let delivered := (playable la ((σ.states w la n).held (dep.host r)) (some x)).isSome
    (win.any (·.ready (fun b _ => (got b).any (fun a => AlgScalar.lt a t))) → delivered) ∧
    (delivered → win.any (·.ready (fun b _ => (got b).any (fun a =>
      receiptTest (decide (dep.host r ≠ dep.sender)) a t)))) := by
  intro w σ t got win delivered
  have hb : 0 < (AlgConfig.ofDeployment dep).capBlock := by
    rw [capBlock_eq]; exact dep.devBlockSize_pos none
  have hd : delivered = true ↔ 0 ≤ x ∧ ∀ j : ℕ, |(j : ℝ) - x| < (la : ℕ) →
      j ∈ (σ.states w la n).held (dep.host r) := by
    dsimp only [delivered, playable]
    split
    next h => exact iff_of_true rfl h
    next h => exact iff_of_false (by decide) h
  rw [hd]
  dsimp only [win, demandAt]
  split
  next h =>
    have h' : x < 0 := of_decide_eq_true h
    simp [not_le.mpr h']
  next h =>
    have hx : 0 ≤ x := not_lt.mp fun ht => h (decide_eq_true ht)
    simp only [Option.any_some, BlockDemand.ready, List.all_eq_true]
    constructor
    · intro hs
      refine ⟨hx, fun j hj => ?_⟩
      let b := j / (AlgConfig.ofDeployment dep).capBlock
      exact (held_iff_first_frame dep la c hk p r n j b rfl).mpr
        ((blockReceipt_bounds dep la c r kn w b n ht).1
          (hs b ((blockRange_spec la hb hx b).mpr ⟨j,hj,rfl⟩)))
    · intro hs b hb'
      obtain ⟨j,hj,he⟩ := (blockRange_spec la hb hx b).mp hb'
      exact (blockReceipt_bounds dep la c r kn w b n ht).2
        ((held_iff_first_frame dep la c hk p r n j b he).mp (hs.2 j hj))

end Receipts

/-- Testing both recorded windows gives the same answer as the
regulator's own search, even when the two positions coincide. -/
theorem requests_served (u : ℝ) (ctrl : Playout ℝ) (target : ℝ) (last : Option (PlayMemory ℝ)) (k : ℕ)
    (window : ℝ → Option (BlockDemand ℝ)) (ok : ℕ → ℝ → Bool) :
    (requests u ctrl target last k window).any (fun q => served q ok) =
      (availablePosition u ctrl target last k (fun x => (window x).any (·.ready ok))).isSome := by
  let g := fun x => (window x).any (·.ready ok)
  cases last with
  | none =>
    simp only [requests, availablePosition, playSampleStep]
    split_ifs <;> simp_all [served, show ∀ x : ℝ, AlgScalar.lt x x = false from
      fun x => decide_eq_false (lt_irrefl x)]
  | some prev =>
    rcases prev with ⟨i,z,v⟩
    by_cases hi : k == i+1
    · simp only [requests, availablePosition, playSampleStep, hi, ↓reduceIte]
      split_ifs <;> simp_all [served, show ∀ x : ℝ, AlgScalar.lt x x = false from
        fun x => decide_eq_false (lt_irrefl x)]
    let lo := z + (1+u)
    let a := max lo (min (z + ((k-i : ℕ) : ℝ) * (1+u)) target)
    let b := resumeFallback ctrl.lagFrames lo (z + ((k-i : ℕ) : ℝ) * (1+u)) target
      (jumpRoom ctrl v.2 (k-i))
    let balance := jumpBalance ctrl u z v.2 (k-i)
    have hrefl : AlgScalar.lt a a = false := decide_eq_false (lt_irrefl a)
    simp only [requests, availablePosition, playSampleStep, hi, ↓reduceIte]
    change served (window a, (if (AlgScalar.lt a a || AlgScalar.lt a a) then
        (some (k,a,v.1,balance a), some a) else if (AlgScalar.lt a b || AlgScalar.lt b a) then
        (some (k,b,v.1,balance b), some b) else (some (i,z,v), none)).2.bind window) ok =
      (if g a then (some (k,a,v.1,balance a), some a) else if g b then
        (some (k,b,v.1,balance b), some b) else (some (i,z,v), none)).2.isSome
    rw [hrefl]
    by_cases hab : a = b
    · rw [← hab, hrefl]
      split_ifs <;> simp_all [served, g]
    have hne : (AlgScalar.lt a b || AlgScalar.lt b a) = true := by
      rw [Bool.or_eq_true]
      exact (lt_or_gt_of_ne hab).imp (fun h => decide_eq_true h) (fun h => decide_eq_true h)
    rw [hne]
    split_ifs <;> simp_all [served, g]

private theorem candidate_delivery_iff (u : ℝ) (ctrl : Playout ℝ) (target : ℝ) (last : Option (PlayMemory ℝ)) (k : ℕ)
    (cache delivered guard : ℝ → Bool) (h : ∀ x, cache x → delivered x) :
    candidateFailure u ctrl target last k cache delivered guard = some .delivery ↔
      (availablePosition u ctrl target last k (fun _ => true)).isSome ∧
      ¬(availablePosition u ctrl target last k delivered).isSome := by
  have hm := (availablePosition_spec u ctrl target last k delivered cache h).1
  change (availablePosition u ctrl target last k cache).isSome →
    (availablePosition u ctrl target last k delivered).isSome at hm
  have has : (availablePosition u ctrl target last k (fun _ => true)).isSome = true ↔
      ¬(last.isNone && AlgScalar.lt target s0) = true := by
    cases last with
    | none => simp only [availablePosition, playSampleStep]; split_ifs <;> simp_all
    | some a => rcases a with ⟨i,z,v⟩; simp only [availablePosition, playSampleStep]; split_ifs <;> simp
  rw [has]
  unfold candidateFailure
  cases ha : availablePosition u ctrl target last k cache with
  | none => split_ifs <;> simp_all
  | some x =>
    have hs := hm (by rw [ha]; rfl)
    simp only [hs, not_true_eq_false, and_false, iff_false]
    split_ifs <;> simp

def noRequest : Service := ⟨true,true,true⟩

private theorem service_upper_eq (s : Service) : s.upper = (!s.strict).toNat := by
  rcases s with ⟨_ | _,_ | _,_⟩ <;> rfl

private theorem request_service_bounds (remote : Bool) (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ)
    (r : Fin R) (capture : ℕ → ℝ) (first : ℕ → Option ℝ) (asked u : ℝ) (ctrl : Playout ℝ) (target : ℝ)
    (last : Option (PlayMemory ℝ)) (k : ℕ) (cache delivered guard : ℝ → Bool)
    (window : ℝ → Option (BlockDemand ℝ)) (h : ∀ x, cache x → delivered x)
    (hw : ∀ x,
      ((window x).any (·.ready (fun b _ => (first b).any (fun a => AlgScalar.lt a asked))) → delivered x) ∧
      (delivered x → (window x).any (·.ready (fun b _ => (first b).any (fun a => receiptTest remote a asked))))) :
    let charge := if candidateFailure u ctrl target last k cache delivered guard =
      some .delivery then 1 else 0
    let cost := ((requests u ctrl target last k window).map
      (service cfg tp r capture first asked)).getD noRequest
    receiptLower remote cost ≤ charge ∧ charge ≤ cost.upper := by
  let strict := fun b (_ : ℝ) => (first b).any (fun a => AlgScalar.lt a asked)
  let incl := fun b (_ : ℝ) => (first b).any (fun a => receiptTest remote a asked)
  let q := requests u ctrl target last k window
  have hs : (q.any (fun d => served d strict)) →
      (availablePosition u ctrl target last k delivered).isSome := by
    unfold q
    rw [requests_served]
    exact (availablePosition_spec u ctrl target last k delivered _ fun x => (hw x).1).1
  have hi : (availablePosition u ctrl target last k delivered).isSome →
      (q.any (fun d => served d incl)) := by
    unfold q
    rw [requests_served]
    exact (availablePosition_spec u ctrl target last k _ delivered fun x => (hw x).2).1
  have he : q.isSome = (availablePosition u ctrl target last k (fun _ => true)).isSome := by
    simp only [q, requests, Option.isSome_map]
  dsimp only
  rw [if_congr (candidate_delivery_iff _ _ _ _ _ _ _ _ h) rfl rfl, ← he]
  change receiptLower remote ((q.map (service cfg tp r capture first asked)).getD noRequest) ≤ _ ∧
    _ ≤ ((q.map (service cfg tp r capture first asked)).getD noRequest).upper
  rw [service_upper_eq]
  cases hq : q with
  | none => simp [noRequest, noRequest_lower]
  | some d =>
    rw [hq, Option.any_some] at hs hi
    change (served d strict → _) at hs
    have hl : receiptLower remote (service cfg tp r capture first asked d) =
        (!(served d incl)).toNat := by cases remote <;> rfl
    simp only [Option.isSome_some, true_and, Option.map_some, Option.getD_some, hl]
    change (!(served d incl)).toNat ≤ _ ∧ _ ≤ (!(served d strict)).toNat
    split
    next hn =>
      have hf := Bool.eq_false_iff.mpr (mt hs hn)
      rw [hf]
      cases served d incl <;> decide
    next hn =>
      rw [hi (not_not.mp hn)]
      exact ⟨le_rfl,Nat.zero_le _⟩

def InputCheck.delivery : InputCheck → ℕ
  | .fresh x => if x = some .delivery then 1 else 0
  | _ => 0

variable [DecidableEq H]

def blockRequests (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (now : ℝ) (r : Fin R) (start len : ℕ) (report : ℝ)
    (k : ℕ) : Option (Requests ℝ) :=
  if syncIsFresh cfg tp.knobs h st now then
    let orig := stepAskedOrig1 cfg tp st now r (List.range' start len) report
    let last := previousProposal cfg tp h st r orig start k
    requestAt cfg tp h st now r orig last k
  else none

def blockService (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (now : ℝ) (r : Fin R) (start len : ℕ) (report : ℝ)
    (capture : ℕ → ℝ) (first : ℕ → Option ℝ) (asked : ℝ) (k : ℕ) : Service :=
  ((blockRequests cfg tp h st now r start len report k).map
    (service cfg tp r capture first asked)).getD noRequest

private theorem blockService_bounds (remote : Bool) (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (now : ℝ) (r : Fin R) (start len : ℕ) (report : ℝ)
    (capture : ℕ → ℝ) (first : ℕ → Option ℝ) (asked : ℝ) (k : ℕ) (delivered : ℝ → Bool)
    (hc : ∀ x, candPlayableK tp.lookahead st.held x → delivered x)
    (hw : ∀ old new x : ℝ,
      let win := demandAt cfg.capBlock tp.lookahead st.switchFrame old new x
      (win.any (·.ready (fun b _ => (first b).any (fun a => AlgScalar.lt a asked))) → delivered x) ∧
      (delivered x → win.any (·.ready (fun b _ => (first b).any (fun a => receiptTest remote a asked))))) :
    let s := blockService cfg tp h st now r start len report capture first asked k
    let d := (checkBlock cfg tp h st now r start len report delivered k).delivery
    receiptLower remote s ≤ d ∧ d ≤ s.upper := by
  dsimp only [checkBlock, blockService, blockRequests]
  cases hf : syncIsFresh cfg tp.knobs h st now
  · exact ⟨le_of_eq (noRequest_lower remote),le_rfl⟩
  simp only [↓reduceIte, InputCheck.delivery, freshMuteAt, requestAt]
  cases hb : stepAskedFenceOk cfg tp h st now
  · exact ⟨le_of_eq (noRequest_lower remote),le_rfl⟩
  cases hs : st.capRef with
  | none => exact ⟨le_of_eq (noRequest_lower remote),le_rfl⟩
  | some info =>
    rcases info with ⟨ref,read,lat⟩
    simp only [↓reduceIte]
    exact request_service_bounds remote cfg tp r capture first asked _ _ _ _ k _ delivered _ _ hc (hw _ _)

section Run
variable (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}

/-- The callback deadline is in true time. Its clock reading is used
only for computing the regulator inputs. -/
def requestedServiceAt [population : WorldPrior ℝ] [TimingSupport population] (kn : TightKnobs ℝ) (p : UnifiedSpace H R) (r : Fin R) (k b n : ℕ)
    (cutoff : ℝ) : Service :=
  let w := unifiedWorld dep p
  let d := w.speaker r
  let h := dep.host r
  let cfg := AlgConfig.ofDeployment dep
  if d.asked b < d.out k then
    blockService cfg (tightParamsOfDeployment dep la c kn) h
      (tightHostStateAt dep la c kn w la h n) ((w.clock h).read (d.asked b)) r (d.first b)
      (d.first (b+1) - d.first b) (d.reported b) (fun j => w.source.capture (j * cfg.capBlock))
      (blockReceipt dep la c kn w r) cutoff k
  else noRequest

def requestedService [population : WorldPrior ℝ] [TimingSupport population] (kn : TightKnobs ℝ) (p : UnifiedSpace H R) (r : Fin R) (k b n : ℕ) : Service :=
  requestedServiceAt dep la c kn p r k b n (((unifiedWorld dep p).speaker r).asked b)

private theorem requestedService_bounds [population : WorldPrior ℝ] [TimingSupport population] (hk : TightKnobsValid kn) (p : UnifiedSpace H R)
    (r : Fin R) (k b n : ℕ)
    (hbn : ((unifiedTightSolution dep la c kn).states (unifiedWorld dep p) la n).askedNext r = b)
    (he : earliest
      (((unifiedTightSolution dep la c kn).states (unifiedWorld dep p) la n).toState.key
        (unifiedWorld dep p))
      ((unifiedTightSolution dep la c kn).states (unifiedWorld dep p) la n).toState.due
        = some (.asked r b)) :
    let s := requestedService dep la c kn p r k b n
    let d := (checkRequested dep la c kn p r k b n).delivery
    receiptLower (decide (dep.host r ≠ dep.sender)) s ≤ d ∧ d ≤ s.upper := by
  let σ := unifiedTightSolution dep la c kn
  let w := unifiedWorld dep p
  let tp := tightParamsOfDeployment dep la c kn
  have ht : σ.eventTime w la n = (w.speaker r).asked b := by
    unfold CodedSolution.eventTime
    rw [he]; rfl
  dsimp only [requestedService, requestedServiceAt, checkRequested]
  split
  · apply blockService_bounds
    · intro x hx
      rw [playable_of_candPlayableK_run dep la c hk p
        (lt_of_le_of_lt (Nat.zero_le r.val) r.isLt) _ n hx]
      rfl
    · intro old new x
      have ha : tp.lookahead = (la : ℕ) := max_eq_right la.pos
      have ht' : σ.eventTime w la n = (w.speaker r).asked ((σ.states w la n).askedNext r) := by
        rw [hbn]; exact ht
      have hw := demandAt_receipt_bounds dep la c hk p r n
        (tightHostStateAt dep la c kn w la (dep.host r) n).switchFrame ht' old new x
      dsimp only at hw
      rw [ht] at hw
      unfold tp at ha
      rw [ha]
      exact hw
  · exact ⟨le_of_eq (noRequest_lower _),le_rfl⟩

variable [Fintype H]

def outputService [population : WorldPrior ℝ] [TimingSupport population] (hk : TightKnobsValid kn) (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : Service :=
  let b := ((unifiedWorld dep p).speaker r).blockOf k
  let n := Classical.choose (unifiedTightSolution_exists_asked_step dep la c hk p la r b)
  requestedService dep la c kn p r k b n

/-- The grid term counts failures of the entire requested window at the
receiver's commanded grid point. Extra time is credited only when some
attempt has every block strictly before the callback. -/
theorem outputService_delivery_bounds [population : WorldPrior ℝ] [TimingSupport population] (hk : TightKnobsValid kn)
    (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) :
    let s := outputService dep la c hk p r k
    let d := (outputCheck dep la c hk p r k).delivery
    receiptLower (decide (dep.host r ≠ dep.sender)) s ≤ d ∧ d ≤ s.gridMiss + s.early - s.slack := by
  let b := ((unifiedWorld dep p).speaker r).blockOf k
  have h := Classical.choose_spec (unifiedTightSolution_exists_asked_step dep la c hk p la r b)
  exact requestedService_bounds dep la c hk p r k b _ h.1 h.2

/-- On remote speakers the delivery category equals the signed grid
charge exactly. Equal-time arrivals never rescue a remote request. -/
theorem outputService_remote_eq [population : WorldPrior ℝ] [TimingSupport population] (hk : TightKnobsValid kn) (p : UnifiedSpace H R) (r : Fin R)
    (k : ℕ) (hr : dep.host r ≠ dep.sender) :
    let s := outputService dep la c hk p r k
    (outputCheck dep la c hk p r k).delivery = s.gridMiss + s.early - s.slack := by
  obtain ⟨hl,hu⟩ := outputService_delivery_bounds dep la c hk p r k
  rw [decide_eq_true hr, receiptLower, ite_eq_left rfl, ← service_upper_eq] at hl
  exact le_antisymm hu hl

/-- Replace the transport category once. Timing failures after checking
both restart positions stay in the mute count on both sides. -/
def blockMinimum [population : WorldPrior ℝ] [TimingSupport population] (hk : TightKnobsValid kn) (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : ℕ :=
  let a := outputCheck dep la c hk p r k
  a.minimum - a.delivery +
    receiptLower (decide (dep.host r ≠ dep.sender)) (outputService dep la c hk p r k)

def blockMaximum [population : WorldPrior ℝ] [TimingSupport population] (hk : TightKnobsValid kn) (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : ℕ :=
  let w := unifiedWorld dep p
  let f := (unifiedTightSolution dep la c kn).plays w la r
  let a := outputCheck dep la c hk p r k
  let s := outputService dep la c hk p r k
  a.maximum - a.delivery + (s.gridMiss + s.early - s.slack) + extraCapAt dep w r f k

theorem missedAt_block_bounds [population : WorldPrior ℝ] [TimingSupport population] (hk : TightKnobsValid kn)
    (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) :
    let f := (unifiedTightSolution dep la c kn).plays (unifiedWorld dep p) la r
    blockMinimum dep la c hk p r k ≤ missedAt f k ∧
    missedAt f k ≤ blockMaximum dep la c hk p r k := by
  have hi := missedAt_input_bounds dep la c hk p r k
  have hs := outputService_delivery_bounds dep la c hk p r k
  have hd (a : InputCheck) : a.delivery ≤ a.minimum := by
    cases a with
    | fresh q =>
      cases q with
      | none => decide
      | some x => cases x <;> decide
    | _ => decide
  have := hd (outputCheck dep la c hk p r k)
  dsimp only [blockMinimum, blockMaximum] at *
  omega

/-- Unconditional bounds on missed audio under the full prior. Keep the
grid debit and credit together inside the integral and limsup. The rates
still depend on the controller's causal history and physical receipts. -/
theorem unifiedTightSolution_longRun_missed_block_bounds [population : WorldPrior ℝ] [TimingSupport population] (hk : TightKnobsValid kn) :
    let missed := tightOutputRate dep la c kn (fun _ _ f k => missedAt f k)
    inputRate dep (blockMinimum dep la c hk) ≤ missed ∧
    missed ≤ inputRate dep (blockMaximum dep la c hk) := by
  let m := fun (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) =>
    missedAt ((unifiedTightSolution dep la c kn).plays (unifiedWorld dep p) la r) k
  exact ⟨inputRate_mono dep (b := m) fun p r k => (missedAt_block_bounds dep la c hk p r k).1,
    inputRate_mono dep (a := m) fun p r k => (missedAt_block_bounds dep la c hk p r k).2⟩

end Run

/-- Even with clock drift, a request cannot precede the first output
by more than the hardware lead in units of the slowest clock. Device
jitter, FIFO backlogs and host pauses may only move it later. -/
theorem requestFloor_le_asked [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (p : UnifiedSpace H R) (r : Fin R) (b : ℕ) :
    let d := (unifiedWorld dep p).speaker r
    requestFloor (AlgConfig.ofDeployment dep) r (d.out (d.first b)) ≤ d.asked b := by
  intro d
  have h := unifiedWorld_out_sub_asked_le_of_le dep p r
    (b' := b) (k := b * dep.devBlockSize (some (dep.device r))) le_rfl
  rw [sub_self, zero_div, zero_add] at h
  change d.out (d.first b) - Real.exp maxClockLogRateK * dep.speakerLead r ≤ d.asked b
  rw [maxClockLogRateK_eq]
  exact sub_le_comm.mp h

omit [DecidableEq H] in
theorem served_mono (q : Requests ℝ) {a b : ℕ → ℝ → Bool}
    (h : ∀ i l, a i l → b i l) (ha : served q a) : served q b := by
  have hh (opt : Option (BlockDemand ℝ)) : opt.any (·.ready a) → opt.any (·.ready b) := by
    cases opt with
    | none => exact id
    | some w =>
      simp only [Option.any_some, BlockDemand.ready, List.all_eq_true]
      exact fun hw i hi => h i _ (hw i hi)
  simp only [served, Bool.or_eq_true] at ha ⊢
  exact ha.imp (hh _) (hh _)

omit [DecidableEq H] in
private theorem service_upper_anti (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ) (r : Fin R)
    (capture : ℕ → ℝ) (first : ℕ → Option ℝ) (q : Requests ℝ) {a b : ℝ} (h : a ≤ b) :
    (service cfg tp r capture first b q).upper ≤ (service cfg tp r capture first a q).upper := by
  rw [service_upper_eq, service_upper_eq]
  let ok := fun (t : ℝ) (i : ℕ) (_ : ℝ) => (first i).any (fun z => AlgScalar.lt z t)
  change (!(served q (ok b))).toNat ≤ (!(served q (ok a))).toNat
  cases ha : served q (ok a) with
  | false => cases served q (ok b) <;> decide
  | true =>
    have hm : served q (ok b) := by
      refine served_mono q (a := ok a) ?_ ha
      intro i l
      dsimp only [ok]
      cases first i with
      | none => exact id
      | some z => exact fun hz => decide_eq_true (lt_of_lt_of_le (of_decide_eq_true hz) h)
    rw [hm]

section GridCorrections
omit [DecidableEq H]

private theorem changed_block (q : Requests ℝ) (a b : ℕ → ℝ → Bool)
    (ha : served q a) (hb : ¬ served q b) :
    ∃ w, (q.1 = some w ∨ q.2 = some w) ∧
      ∃ j, w.blocks.1 ≤ j ∧ j ≤ w.blocks.2 ∧ a j w.level ∧ ¬b j w.level := by
  have h : ∃ w, (q.1 = some w ∨ q.2 = some w) ∧ w.ready a ∧ ¬w.ready b := by
    simp only [served, Bool.or_eq_true, Option.any_eq_true] at ha hb
    rcases ha with ⟨w,hw,ha⟩ | ⟨w,hw,ha⟩
    · exact ⟨w, .inl hw, ha, fun h => hb (.inl ⟨w,hw,h⟩)⟩
    · exact ⟨w, .inr hw, ha, fun h => hb (.inr ⟨w,hw,h⟩)⟩
  obtain ⟨w,hw,h1,h2⟩ := h
  refine ⟨w,hw,?_⟩
  simp only [BlockDemand.ready, List.all_eq_true, List.mem_range'_1] at h1 h2
  by_contra hn
  apply h2
  intro j hj
  by_contra hf
  exact hn ⟨j,hj.1,by omega,h1 j hj,hf⟩

/-- A scheduled early charge requires a received block whose service
time falls between the two deadlines. Nominal lead cancels, leaving only its
clock-drift correction. The actual time of first receipt must lie inside
the resulting interval, so a permanently missing block cannot witness it. -/
theorem scheduled_early_window (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ)
    (r : Fin R) (capture : ℕ → ℝ) (first : ℕ → Option ℝ) (start : ℝ) (q : Requests ℝ)
    (he : (service cfg tp r capture first (requestFloor cfg r start) q).early = 1) :
    ∃ w, (q.1 = some w ∨ q.2 = some w) ∧ ∃ j t, w.blocks.1 ≤ j ∧ j ≤ w.blocks.2 ∧
      first j = some t ∧ requestFloor cfg r start ≤ t ∧
      t - requestFloor cfg r start + (start - capture j) + cfg.outBlockDur r +
          (tp.lookahead : ℝ) / cfg.rate + tp.knobs.delayPad ≤
        w.level + (Real.exp maxClockLogRate - 1) * cfg.speakerLead r := by
  have hg (s : Service) (hs : s.early = 1) : s.grid ∧ ¬s.strict := by
    simp [Service.early] at hs
    exact ⟨hs.1, Bool.eq_false_iff.mp hs.2⟩
  obtain ⟨ha,hb⟩ := hg _ he
  obtain ⟨w,hw,j,hl,hu,h1,h2⟩ := changed_block q _ _ ha hb
  cases ht : first j with
  | none => rw [ht] at h1; contradiction
  | some t =>
    rw [ht, Option.any_some] at h1 h2
    refine ⟨w,hw,j,t,hl,hu,ht,not_lt.mp (fun h => h2 (decide_eq_true h)),?_⟩
    have hd : (t - capture j + cfg.speakerLead r + cfg.outBlockDur r) +
        ((tp.lookahead : ℝ) / cfg.rate + tp.knobs.delayPad) ≤ w.level := of_decide_eq_true h1
    have hf : requestFloor cfg r start = start - Real.exp maxClockLogRate * cfg.speakerLead r := by
      change start - Real.exp maxClockLogRateK * cfg.speakerLead r = _
      rw [maxClockLogRateK_eq]
    rw [hf]
    linarith only [hd]

/-- The slack credit requires a block exceeding the priced delay but
already available before the cutoff, in a window that can serve the request. -/
theorem service_slack_window (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ)
    (r : Fin R) (capture : ℕ → ℝ) (first : ℕ → Option ℝ) (cutoff : ℝ) (q : Requests ℝ)
    (he : (service cfg tp r capture first cutoff q).slack = 1) :
    ∃ w, (q.1 = some w ∨ q.2 = some w) ∧ ∃ j t, w.blocks.1 ≤ j ∧ j ≤ w.blocks.2 ∧
      first j = some t ∧ w.level < physicalDelay cfg tp r (capture j) t ∧ t < cutoff := by
  have hg (s : Service) (hs : s.slack = 1) : s.strict ∧ ¬s.grid := by
    simp [Service.slack] at hs
    exact ⟨hs.2, Bool.eq_false_iff.mp hs.1⟩
  obtain ⟨ha,hb⟩ := hg _ he
  obtain ⟨w,hw,j,hl,hu,h1,h2⟩ := changed_block q _ _ ha hb
  cases ht : first j with
  | none => rw [ht] at h1; contradiction
  | some t =>
    rw [ht, Option.any_some] at h1 h2
    exact ⟨w,hw,j,t,hl,hu,ht,lt_of_not_ge (fun h => h2 (decide_eq_true h)),of_decide_eq_true h1⟩

end GridCorrections

section Schedule
variable [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}

/-- Score the very same attempts against the earliest possible callback.
The service cutoff now depends only on the output schedule and hardware. -/
def scheduledService [population : WorldPrior ℝ] [TimingSupport population] (hk : TightKnobsValid kn) (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : Service :=
  let d := (unifiedWorld dep p).speaker r
  let b := d.blockOf k
  let n := Classical.choose (unifiedTightSolution_exists_asked_step dep la c hk p la r b)
  requestedServiceAt dep la c kn p r k b n
    (requestFloor (AlgConfig.ofDeployment dep) r (d.out (d.first b)))

theorem outputService_le_scheduled [population : WorldPrior ℝ] [TimingSupport population] (hk : TightKnobsValid kn)
    (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) :
    (outputService dep la c hk p r k).upper ≤ (scheduledService dep la c hk p r k).upper := by
  let b := ((unifiedWorld dep p).speaker r).blockOf k
  have h := requestFloor_le_asked dep p r b
  dsimp only [outputService, requestedService, scheduledService, requestedServiceAt]
  split
  · dsimp only [blockService]
    generalize blockRequests (AlgConfig.ofDeployment dep) _ _ _ _ _ _ _ _ _ = q
    cases q with
    | none => exact le_rfl
    | some q => exact service_upper_anti _ _ _ _ _ q h
  · exact le_rfl

def scheduledMaximum [population : WorldPrior ℝ] [TimingSupport population] (hk : TightKnobsValid kn) (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : ℕ :=
  let w := unifiedWorld dep p
  let f := (unifiedTightSolution dep la c kn).plays w la r
  let a := outputCheck dep la c hk p r k
  let s := scheduledService dep la c hk p r k
  a.maximum - a.delivery + (s.gridMiss + s.early - s.slack) + extraCapAt dep w r f k

theorem unifiedTightSolution_longRun_missed_scheduled [population : WorldPrior ℝ] [TimingSupport population] (hk : TightKnobsValid kn) :
    tightOutputRate dep la c kn (fun _ _ f k => missedAt f k) ≤
      inputRate dep (scheduledMaximum dep la c hk) := by
  refine (unifiedTightSolution_longRun_missed_block_bounds dep la c hk).2.trans
    (inputRate_mono dep fun p r k => ?_)
  exact Nat.add_le_add_right (Nat.add_le_add_left (outputService_le_scheduled dep la c hk p r k) _) _

end Schedule

section Histogram

omit [DecidableEq H]

/-- The square-root bucket computation and the direct deadline test
agree even on the grid edges, including zero and the overflow bucket. -/
theorem gridBucket_le_iff {m d : ℝ} {g j : ℕ} (hm : 0 < m) (hj : j ≤ max 1 g) :
    gridBucket (max 1 g) m d ≤ j ↔ d ≤ gridPoint (max 1 g) m j := by
  let n := max 1 g
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have he : max 1 n = n := max_eq_right (le_max_left _ _)
  let z := Real.sqrt (d / m) * n
  let G := gridPoint n m
  have test (i : ℕ) : d ≤ G i ↔ z ≤ (i : ℝ) := by
    unfold G gridPoint z
    rw [he, ← le_div_iff₀ hn, Real.sqrt_le_iff, and_iff_right
      (div_nonneg (Nat.cast_nonneg _) hn.le), div_le_iff₀ hm, sq, mul_comm _ m]
    rfl
  have htop : G n = m := by
    unfold G gridPoint
    rw [he]
    change m * (((n : ℝ) / n) * ((n : ℝ) / n)) = m
    rw [div_self hn.ne', one_mul, mul_one]
  have hjn : (j : ℝ) ≤ n := Nat.cast_le.mpr hj
  unfold gridBucket
  rw [he]
  split
  next h =>
    have hd : d ≤ 0 := of_decide_eq_true h
    have hg : 0 ≤ G j := by
      unfold G gridPoint
      rw [he]
      exact mul_nonneg hm.le (mul_self_nonneg _)
    exact iff_of_true (Nat.zero_le _) (hd.trans hg)
  split
  next h =>
    have hd : m < d := of_decide_eq_true h
    have hg : ¬d ≤ G j := fun hle =>
      hd.not_ge (htop ▸ (test n).mpr (((test j).mp hle).trans hjn))
    exact iff_of_false (not_le.mpr (Nat.lt_succ_of_le hj)) hg
  next h =>
    have hd : d ≤ m := not_lt.mp fun ht => h (decide_eq_true ht)
    change min n (if AlgScalar.le d (G ⌊z⌋₊) then ⌊z⌋₊ else ⌊z⌋₊ + 1) ≤ j ↔ d ≤ G j
    have hz : 0 ≤ z := mul_nonneg (Real.sqrt_nonneg _) hn.le
    rw [test j, min_le_iff]
    split
    next h =>
      have heq := le_antisymm ((test _).mp (of_decide_eq_true h)) (Nat.floor_le hz)
      rw [heq, Nat.cast_le, Nat.floor_natCast]
      exact or_iff_right_of_imp fun hnj => (Nat.floor_le_of_le
        ((test n).mp (htop.symm ▸ hd))).trans hnj
    next h =>
      have hf : (⌊z⌋₊ : ℝ) < z := lt_of_not_ge fun hle => h (decide_eq_true ((test _).mpr hle))
      constructor
      · rintro (hnj|hle)
        · exact ((test n).mp (htop.symm ▸ hd)).trans (Nat.cast_le.mpr hnj)
        · have hj' : (⌊z⌋₊ : ℝ) + 1 ≤ j := by exact_mod_cast hle
          exact (Nat.lt_floor_add_one _).le.trans hj'
      · intro hle
        exact .inr (Nat.succ_le_of_lt (Nat.cast_lt.mp (hf.trans_le hle)))

private def byDeadline (s : AlgSpeakerStats ℝ) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (j + 1), s.counts.getD i 0

private theorem increment_counts (xs : List ℕ) (b j : ℕ) (hb : b < xs.length) :
    (∑ i ∈ Finset.range (j+1), (xs.set b (xs.getD b 0 + 1)).getD i 0) =
      (∑ i ∈ Finset.range (j+1), xs.getD i 0) + if b ≤ j then 1 else 0 := by
  have he (i : ℕ) : (xs.set b (xs.getD b 0 + 1)).getD i 0 =
      xs.getD i 0 + if b = i then 1 else 0 := by
    by_cases hi : b = i
    · subst i
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hb, ite_eq_left rfl]; rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hi, ite_eq_right hi,
        Nat.add_zero, List.getD_eq_getElem?_getD]
  simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

private theorem physicalBlock_increment (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ)
    (r : Fin R) (c : ℝ) (t : Option ℝ) (s : AlgSpeakerStats ℝ) {j : ℕ}
    (hm : 0 < tp.knobs.maxLat) (hj : j ≤ max 1 tp.knobs.latGrid)
    (hlen : s.counts.length = max 1 tp.knobs.latGrid + 1) :
    let t' := physicalBlock cfg tp r c t s
    let level := gridPoint (max 1 tp.knobs.latGrid) tp.knobs.maxLat j
    t'.counts.length = s.counts.length ∧ t'.total = s.total + 1 ∧
      byDeadline t' j = byDeadline s j +
        (t.any (fun a => AlgScalar.le (physicalDelay cfg tp r c a) level)).toNat := by
  cases t with
  | none => exact ⟨rfl,rfl,rfl⟩
  | some a =>
    let g := max 1 tp.knobs.latGrid
    let d := physicalDelay cfg tp r c a
    let b := gridBucket g tp.knobs.maxLat d
    have he : (AlgScalar.le d (gridPoint g tp.knobs.maxLat j)).toNat = if b ≤ j then 1 else 0 := by
      have hb : b ≤ j ↔ d ≤ gridPoint g tp.knobs.maxLat j := gridBucket_le_iff hm hj
      change (decide (d ≤ gridPoint g tp.knobs.maxLat j)).toNat = _
      by_cases h : b ≤ j
      · rw [ite_eq_left h, decide_eq_true (hb.mp h)]; rfl
      · rw [ite_eq_right h, decide_eq_false (mt hb.mpr h)]; rfl
    dsimp only [physicalBlock, Option.any_some]
    rw [he]
    unfold recordDelay
    dsimp only
    split
    · refine ⟨List.length_set, rfl, ?_⟩
      exact increment_counts s.counts b j (by rw [hlen]; exact Nat.lt_succ_of_le (by assumption))
    next hb =>
      have h : ¬ b ≤ j := fun hbj => hb (hbj.trans hj)
      rw [ite_eq_right h]; exact ⟨rfl,rfl,rfl⟩

theorem fold_physical_bad (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ)
    (r : Fin R) (cap : ℕ → ℝ) (first : ℕ → Option ℝ) (xs : List ℕ) {j : ℕ}
    (hm : 0 < tp.knobs.maxLat) (hj : j ≤ max 1 tp.knobs.latGrid) :
    let level := gridPoint (max 1 tp.knobs.latGrid) tp.knobs.maxLat j
    let step := fun s i => physicalBlock cfg tp r (cap i) (first i) s
    let s := xs.foldl step (AlgSpeakerStats.empty tp.knobs.latGrid)
    windowBadBlocks s j = (xs.map fun i =>
      (!(first i).any fun a => AlgScalar.le (physicalDelay cfg tp r (cap i) a) level).toNat).sum := by
  intro level step s
  let ok := fun i => (first i).any (fun a => AlgScalar.le (physicalDelay cfg tp r (cap i) a) level)
  have aux (l : List ℕ) :
      let a := l.foldl step (AlgSpeakerStats.empty tp.knobs.latGrid)
      a.counts.length = max 1 tp.knobs.latGrid + 1 ∧
        byDeadline a j + (l.map fun i => (!(ok i)).toNat).sum = a.total := by
    induction l using List.reverseRecOn with
    | nil =>
      have hz : byDeadline (AlgSpeakerStats.empty tp.knobs.latGrid) j = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have h : i < max 1 tp.knobs.latGrid + 1 := lt_of_lt_of_le (Finset.mem_range.mp hi)
          (Nat.succ_le_succ hj)
        simp [AlgSpeakerStats.empty, List.getD_eq_getElem?_getD, h]
      simp [AlgSpeakerStats.empty]
      exact hz
    | append_singleton l i ih =>
      let a := l.foldl step (AlgSpeakerStats.empty tp.knobs.latGrid)
      obtain ⟨hl,ha⟩ := ih
      obtain ⟨hlen,ht,hadd⟩ := physicalBlock_increment cfg tp r (cap i) (first i) a hm hj hl
      change byDeadline (step a i) j = byDeadline a j + (ok i).toNat at hadd
      change (step a i).total = a.total + 1 at ht
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append,
        List.map_singleton, List.sum_append, List.sum_singleton]
      refine ⟨hlen.trans hl, ?_⟩
      rw [hadd, ht, add_add_add_comm, ha]
      cases ok i <;> rfl
  have ha := (aux xs).2
  change byDeadline s j + _ = s.total at ha
  change s.total - min s.total (byDeadline s j) = (xs.map fun i => (!(ok i)).toNat).sum
  omega

end Histogram

section CommitmentLoss
open MeasureTheory

variable (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ) (w : World H R)

/-- Count physical failures at the committed grid deadline, once per
speaker and source block, using the first coded transport receipt. -/
def lateAtCommand [WorldPrior ℝ] (t : AlgState H R ℝ) (lo hi : ℕ) (r : Fin R) : ℕ :=
  let cfg := AlgConfig.ofDeployment dep
  let p := tightParamsOfDeployment dep la c kn
  ((List.range' lo (hi-lo)).map fun b =>
    (!(blockReceipt dep la c kn w r b).any fun a =>
      AlgScalar.le (physicalDelay cfg p r (w.source.capture (b * cfg.capBlock)) a)
        (storedGrid p t r)).toNat).sum

private theorem deliveredWindow_total [WorldPrior ℝ] (lo hi : ℕ) (r : Fin R) :
    (deliveredWindow dep la c kn w lo hi r).total = hi-lo := by
  let cfg := AlgConfig.ofDeployment dep
  let p := tightParamsOfDeployment dep la c kn
  let step := fun s b => physicalBlock cfg p r (w.source.capture (b * cfg.capBlock))
    (blockReceipt dep la c kn w r b) s
  have h (l : List ℕ) : (l.foldl step (AlgSpeakerStats.empty kn.latGrid)).total = l.length := by
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l b ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
      have hs (s : AlgSpeakerStats ℝ) : (step s b).total = s.total + 1 := by
        unfold step physicalBlock
        split
        · rfl
        · unfold recordDelay
          dsimp only
          split <;> rfl
      rw [hs, ih]
  exact (h (List.range' lo (hi-lo))).trans (List.length_range' ..)

/-- Price the levels with the identical anchor search but no missing
packets. The signed fractional adjustment is accounted for separately. -/
def onTimeScore (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (t : AlgState H R ℝ) : ℝ :=
  evalBayesErmScore cfg p (fun _ => onTimeTable p.knobs.latGrid) t.lastTarget (storedGrid p t)

/-- Physical score at the stored grid command, independent of the
historical table and of the rival used in a comparison. -/
def deliveredScore (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (t : AlgState H R ℝ) (future : Fin R → AlgSpeakerStats ℝ) : ℝ :=
  evalBayesErmScore cfg p (fun r => rawTable p.knobs.latGrid (future r)) t.lastTarget (storedGrid p t)

private theorem applied_sub_onTime [WorldPrior ℝ] (hk : TightKnobsValid kn) (t : AlgState H R ℝ) (lo hi : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let future := deliveredWindow dep la c kn w lo hi
    deliveredScore cfg p t future - onTimeScore cfg p t =
      ∑ r, gridPenalty cfg p * ((lateAtCommand dep la c kn w t lo hi r : ℝ) / ((hi-lo : ℕ) : ℝ)) := by
  intro cfg p future
  let g := max 1 kn.latGrid
  let i := fun r => gridFloorIdx g kn.maxLat (assocGet t.levels r 0)
  have hi' (r : Fin R) : i r ≤ g := by
    unfold i gridFloorIdx
    rw [show max 1 g = g from max_eq_right (le_max_left _ _)]
    dsimp only
    split <;> omega
  have hgrid (r : Fin R) : storedGrid p t r = gridPoint (max 1 p.knobs.latGrid)
      p.knobs.maxLat (i r) ∧ i r ≤ max 1 p.knobs.latGrid := ⟨rfl, hi' r⟩
  dsimp only [deliveredScore, onTimeScore]
  rw [score_table_sub cfg p t.lastTarget _ _ _ hgrid
    hk.maxLat_pos c.sync.coe_nonneg]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hz : (onTimeTable kn.latGrid : List ℝ).getD (i r) 1 = 0 := by
    have hl : i r < max 1 kn.latGrid + 1 := Nat.lt_succ_of_le (hi' r)
    simp [onTimeTable, List.getD_eq_getElem?_getD, hl]
    rfl
  change gridPenalty cfg p * (((rawTable kn.latGrid (future r)).getD (i r) 1) -
    (onTimeTable kn.latGrid).getD (i r) 1) = _
  rw [rawTable_getD _ _ (hi' r), hz, sub_zero, observedMiss, deliveredWindow_total]
  have hb : windowBadBlocks (future r) (i r) = lateAtCommand dep la c kn w t lo hi r :=
    fold_physical_bad cfg p r (fun b => w.source.capture (b * cfg.capBlock))
      (blockReceipt dep la c kn w r) (List.range' lo (hi-lo)) hk.maxLat_pos (hi' r)
  rw [hb]

/-- Charge only blocks assigned to a decision by the event horizon.
Uncovered blocks still need their own charge for a playback bound. -/
def commitmentLateCount [WorldPrior ℝ] (lo hi N n : ℕ) : ℕ :=
  let s := senderAt dep la c kn w
  if committed (s n) (s (n+1)) then
    let a := commitmentRange dep la c kn w lo hi N n
    ∑ r, lateAtCommand dep la c kn w (s (n+1)) a.1 a.2 r
  else 0

private theorem late_scale [WorldPrior ℝ] (t : AlgState H R ℝ) (lo hi : ℕ) (r : Fin R) (pen den : ℝ) :
    let m : ℝ := lateAtCommand dep la c kn w t lo hi r
    let n : ℝ := ((hi-lo : ℕ) : ℝ)
    pen / den * m = n / den * (pen * (m / n)) := by
  intro m n
  by_cases h : hi-lo = 0
  · have hz : m = 0 := by simp [m, lateAtCommand, h]
    rw [hz, zero_div, mul_zero, mul_zero, mul_zero]
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr h
  rw [show n / den * (pen * (m / n)) = pen / den * m * (n / n) by ring,
    div_self hn, mul_one]

theorem commitmentLateCount_eq [WorldPrior ℝ] (hk : TightKnobsValid kn) (lo hi N n : ℕ) (j : Fin R → ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let t := senderAt dep la c kn w (n+1)
    let d := deliveryComparison dep la c kn w lo hi N n j
    gridPenalty cfg p / (((hi-lo)*R : ℕ) : ℝ) * (commitmentLateCount dep la c kn w lo hi N n : ℝ)
      = d.weight * (d.terms.applied - onTimeScore cfg p t) := by
  intro cfg p t d
  dsimp only [d, commitmentLateCount, deliveryComparison]
  split
  · dsimp only [storedTerms, compareWindow]
    rw [evalBayesErmScoreList_eq, ← deliveredScore, applied_sub_onTime dep la c kn w hk,
      Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => late_scale dep la c kn w t _ _ r _ _
  · rw [Nat.cast_zero, mul_zero, zero_mul]

omit [DecidableEq H] in
/-- Re-score an offer without changing its membership or the fee
attached by the sender. With a zero price this also proves the result
for the unpriced benchmark on the very same set. -/
private theorem menuMinimum_image (p : DerivedParams ℝ) (prev : List (Fin R × ℝ))
    (best base : Fin R → ℝ) (inc : ℝ) (fee score : (Fin R → ℝ) → ℝ) (price : ℝ → ℝ) :
    IsLeast ((fun a => score a.1 + price a.2) '' pricedOffers p prev best base inc fee)
      (menuMinimum p prev best base (price inc) (fun x => price (fee x)) score) := by
  rw [pricedOffers, Set.image_insert_eq, Set.image_image]
  exact minimumWithCaps_isLeast (max 1 p.knobs.latGrid)
    (fun j => let x := cappedLevels p prev best j; score x + price (fee x)) _

/-- Take the maximum of the adverse relative errors after crediting
each rival's forecast deficit. This removes common changes in score
and charges nothing when every rival stays behind the chosen offer. -/
def MenuLoss.Margins (loss : MenuLoss ℝ) (offers : Set ((Fin R → ℝ) × ℝ))
    (raw : Fin R → ℝ) (winnerFee reachable : ℝ) (forecast delivered : (Fin R → ℝ) → ℝ) : Prop :=
  let shift := fun x => delivered x - forecast x
  let margin := fun a : (Fin R → ℝ) × ℝ => forecast a.1 + a.2 - (forecast raw + winnerFee)
  (∀ a ∈ offers, 0 ≤ margin a) ∧
    IsGreatest ((fun a => shift raw - shift a.1 - margin a) '' offers) loss.regret ∧
    0 ≤ loss.regret ∧ loss.regret ≤ loss.beforeMargin ∧
    0 ≤ loss.regret + loss.priceShift ∧ 0 ≤ loss.search ∧ 0 ≤ loss.descent ∧
    IsLeast ((fun a => delivered a.1 - reachable) '' offers) loss.search ∧
    0 ≤ loss.commonCap ∧ 0 ≤ loss.lowerEndpoint ∧ 0 ≤ loss.forecastCeiling

omit [DecidableEq H] in
private theorem menuLoss_margins [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (renewal : ℝ) (prev : List (Fin R × ℝ)) (best base raw : Fin R → ℝ)
    (forecast future : (Fin R → ℝ) → ℝ) (winnerFee : ℝ) (caps : CapMinima ℝ)
    (reachable benchmark : ℝ) :
    let inc := proposalPrice cfg p renewal prev best base forecast
    let fee := offerPrice cfg p renewal prev best forecast
    let offers := pricedOffers p prev best base inc fee
    let delivered := fun x => future (projectOffer cfg p prev x)
    let loss := menuLoss cfg p renewal prev best base raw forecast future winnerFee caps reachable benchmark
    (raw,winnerFee) ∈ offers →
    forecast raw + winnerFee = minimumOffer cfg p renewal prev best base forecast →
    benchmark ≤ reachable → reachable ≤ caps.ceiling → caps.ceiling ≤ caps.independent →
    (∀ a ∈ offers, caps.independent ≤ delivered a.1) →
    MenuLoss.Margins loss offers raw winnerFee reachable forecast delivered := by
  intro inc fee offers delivered loss hw he hb hceil hlow href
  let shift := fun x => delivered x - forecast x
  let margin := fun a : (Fin R → ℝ) × ℝ => forecast a.1 + a.2 - (forecast raw + winnerFee)
  let priced := menuMinimum p prev best base inc fee delivered
  let free := menuMinimum p prev best base 0 (fun _ => 0)
  have hm (a) (ha : a ∈ offers) : 0 ≤ margin a := by
    refine sub_nonneg.mpr (he.trans_le ?_)
    exact (menuMinimum_image p prev best base inc fee forecast id).2 ⟨a,ha,rfl⟩
  have hp := menuMinimum_image p prev best base inc fee delivered id
  have hf (f) : IsLeast ((fun a => f a.1) '' offers) (free f) := by
    simpa only [add_zero] using menuMinimum_image p prev best base inc fee f (fun _ => 0)
  obtain ⟨a,ha,ea⟩ := hp.1
  change delivered a.1 + a.2 = priced at ea
  have bound (b) (hb : b ∈ offers) : priced ≤ delivered b.1 + b.2 :=
    hp.2 ⟨b,hb,rfl⟩
  have search : loss.search = free delivered - reachable := by
    change (free delivered - caps.independent) + ((caps.independent - caps.ceiling) +
      (caps.ceiling - reachable)) = _
    rw [sub_add_sub_cancel, sub_add_sub_cancel]
  have common : 0 ≤ free delivered - caps.independent := by
    obtain ⟨b,hb,eb⟩ := (hf delivered).1
    exact sub_nonneg.mpr ((href _ hb).trans_eq eb)
  unfold MenuLoss.Margins
  rw [search]
  change (∀ a ∈ offers, 0 ≤ margin a) ∧
    IsGreatest ((fun b => shift raw - shift b.1 - margin b) '' offers)
      (delivered raw + winnerFee - priced) ∧
    0 ≤ delivered raw + winnerFee - priced ∧
    delivered raw + winnerFee - priced ≤ shift raw - free shift ∧
    0 ≤ delivered raw + winnerFee - priced + (priced - free delivered - winnerFee) ∧
    0 ≤ free delivered - reachable ∧ 0 ≤ reachable - benchmark ∧
    IsLeast ((fun x => delivered x.1 - reachable) '' offers) (free delivered - reachable) ∧
    0 ≤ free delivered - caps.independent ∧ 0 ≤ caps.independent - caps.ceiling ∧
    0 ≤ caps.ceiling - reachable
  refine ⟨hm, ⟨⟨a,ha,?_⟩, ?_⟩, sub_nonneg.mpr (bound _ hw), ?_, ?_, ?_,
    sub_nonneg.mpr hb, ?_, common, sub_nonneg.mpr hlow, sub_nonneg.mpr hceil⟩
  · dsimp only [margin, shift]
    linarith only [ea]
  · rintro _ ⟨b,hb,rfl⟩
    dsimp only [margin, shift]
    linarith only [bound _ hb]
  · have h := hm _ ha
    have ht : free shift ≤ shift a.1 := (hf shift).2 ⟨a,ha,rfl⟩
    unfold margin at h
    unfold shift at ht ⊢
    linarith only [ea,h,ht]
  · have h : free delivered ≤ delivered raw := (hf delivered).2 ⟨_,hw,rfl⟩
    linarith only [h]
  · exact sub_nonneg.mpr (hceil.trans (hlow.trans (sub_nonneg.mp common)))
  · obtain ⟨b,hb,eb⟩ := (hf delivered).1
    refine ⟨⟨b,hb,congrArg (· - reachable) eb⟩, ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact sub_le_sub ((hf delivered).2 ⟨y,hy,rfl⟩) le_rfl

/-- The offer set, forecast and fees are computed before delivery.
Only the scoring table and the benchmark look at the later receipts. -/
structure OfferReview (R : ℕ) where
  offers : Set ((Fin R → ℝ) × ℝ)
  raw : Fin R → ℝ
  fee : ℝ
  forecast : (Fin R → ℝ) → ℝ
  delivered : (Fin R → ℝ) → ℝ
  best : Fin R → ℝ
  base : Fin R → ℝ
  caps : CapMinima ℝ
  waiting : WaitingCost ℝ
  joint : ℝ
  reachable : ℝ
  benchmark : ℝ
  loss : MenuLoss ℝ

def senderReview [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) (receipts : Fin R → List ℝ) : OfferReview R :=
  let win := decisionStats p s t
  let q := fun r => speakerMissFactor cfg p t.edges t.lastTarget r (win r)
  let score := evalBayesErmScore cfg p q t.lastTarget
  let renewal := probeRenewal cfg p t.edges
  let best := chooseBayesErm cfg p t.edges t.lastTarget win
  let base := chooseLevelsHystBase cfg p t.edges t.lastTarget win s.levels
  let x := refineLevels cfg p renewal s.levels best base score
  let inc := proposalPrice cfg p renewal s.levels best base score
  let price := offerPrice cfg p renewal s.levels best score
  let fee := selectedFee x.2 inc (price x.1)
  let future := evalBayesErmScore cfg p receipts t.lastTarget
  let start := projectOffer cfg p s.levels best
  let joint := future start - future (chooseLater cfg p receipts t.lastTarget start)
  let caps := capMinima cfg p s.levels best base receipts t.lastTarget
  let reachable := future (chooseReachable cfg p s.levels receipts t.lastTarget)
  let ref := future (chooseTableLevels cfg p receipts t.lastTarget)
  ⟨pricedOffers p s.levels best base inc price, x.1, fee, score,
    fun y => future (projectOffer cfg p s.levels y), best, base, caps,
    waitingCost cfg p s.levels q receipts t.lastTarget best, joint, reachable, ref,
    menuLoss cfg p renewal s.levels best base x.1 score future fee caps reachable ref⟩

omit [DecidableEq H] in
/-- Allow proposals above the forecast whenever the limiter makes the
excess invisible. Clipping them to the forecast leaves the same applied
vector, including on coordinates held up by the drain floor. -/
private theorem ceiling_image [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (best base : Fin R → ℝ) (score : (Fin R → ℝ) → ℝ)
    (hm : 0 < p.knobs.maxLat) (hb : best ∈ gridCommands p R) :
    let P := projectOffer cfg p prev
    (fun x => score (P x)) '' ceilingOffers p best base =
      (fun x => score (P x)) '' insert base {y | y ∈ gridCommands p R ∧ P y ≤ P best} := by
  intro P
  have clip (y) : P (y ⊓ best) = P y ⊓ P best := (projectOffer_pair cfg p prev y best).1
  rw [ceilingOffers, Set.image_insert_eq, Set.image_insert_eq]
  congr 1
  apply Set.Subset.antisymm
  · apply Set.image_mono
    rintro y ⟨hy,hle⟩
    exact ⟨hy,inf_eq_left.mp ((clip y).symm.trans (congrArg P (inf_eq_left.mpr hle)))⟩
  rintro _ ⟨y,⟨hy,hle⟩,rfl⟩
  exact ⟨y ⊓ best, ⟨(gridCommands_pair p y best hm hy hb).1,fun _ => min_le_right _ _⟩,
    congrArg score ((clip y).trans (inf_eq_left.mpr hle))⟩

private theorem senderReview_best_grid [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) (receipts : Fin R → List ℝ) (hs : 0 ≤ p.weights.sync) :
    (senderReview cfg p s t receipts).best ∈ gridCommands p R := by
  obtain ⟨_,j,hj,_⟩ := chooseBayesErm_total_le cfg p t.edges t.lastTarget
    (decisionStats p s t) (j₀ := 0) (Nat.zero_le _) hs
  exact ⟨j,hj⟩

/-- Both intermediate minima are attained on the same delivered
table, and the lower endpoints can only restrict the available actions.
The incumbent remains an option even when it exceeds a forecast ceiling. -/
theorem senderReview_capMinima [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) (receipts : Fin R → List ℝ)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let m := senderReview cfg p s t receipts
    let P := projectOffer cfg p s.levels
    IsLeast (m.delivered '' separateOffers p s.levels m.best m.base) m.caps.independent ∧
      IsLeast (m.delivered '' insert m.base
        {y | y ∈ gridCommands p R ∧ P y ≤ P m.best}) m.caps.ceiling ∧
      m.caps.ceiling ≤ m.caps.independent := by
  intro m P
  let win := decisionStats p s t
  have he := ceiling_image cfg p s.levels m.best m.base
    (evalBayesErmScore cfg p receipts t.lastTarget) hm (senderReview_best_grid cfg p s t receipts hs)
  obtain ⟨h₁,h₂,h₃⟩ := capMinima_spec cfg p s.levels m.best m.base receipts t.lastTarget
    (fun lower => cappedLevels_grid_mem cfg p t.edges t.lastTarget win lower hs) hm hs
  exact ⟨h₁, he ▸ h₂, h₃⟩

/-- Even a selector with perfect receipts cannot beat this part of
the reachable gap by repricing or changing caps. Some speaker's
applied command must exceed the applied forecast. -/
theorem senderReview_ceiling_barrier [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) (receipts : Fin R → List ℝ)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let m := senderReview cfg p s t receipts
    let P := projectOffer cfg p s.levels
    ∀ y ∈ gridCommands p R, m.delivered y - m.reachable < m.loss.forecastCeiling →
      ∃ r, P m.best r < P y r := by
  intro m P y hy h
  by_contra hno
  have hle : ∀ r, P y r ≤ P m.best r := fun r => le_of_not_gt fun h' => hno ⟨r,h'⟩
  have hb : m.caps.ceiling ≤ m.delivered y :=
    (senderReview_capMinima cfg p s t receipts hm hs).2.1.2
      ⟨y,Set.mem_insert_of_mem _ ⟨hy,hle⟩,rfl⟩
  exact h.not_ge (sub_le_sub hb le_rfl)

/-- The ceiling loss is recoverable from the projected forecast by
a move that only raises deadlines. Even if the best hindsight vector
also lowers some coordinates, raising just its higher coordinates
suffices to recover at least this much. The unpriced forecast weakly
prefers the original proposal. Only the witness uses later receipts. -/
theorem senderReview_ceiling_raise [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) (receipts : Fin R → List ℝ)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let m := senderReview cfg p s t receipts
    ∃ y ∈ gridCommands p R, m.best ≤ y ∧ m.forecast m.best ≤ m.forecast y ∧
      projectOffer cfg p s.levels y = projectOffer cfg p s.levels m.best ⊔
        chooseReachable cfg p s.levels receipts t.lastTarget ∧
      m.loss.forecastCeiling ≤ m.delivered m.best - m.delivered y := by
  intro m
  obtain ⟨⟨x,hx,ex⟩,_⟩ := chooseReachable_minimum cfg p s.levels receipts t.lastTarget hm hs
  have e : m.delivered x = m.reachable :=
    congrArg (evalBayesErmScore cfg p receipts t.lastTarget) ex
  have hb : m.best ∈ gridCommands p R := senderReview_best_grid cfg p s t receipts hs
  obtain ⟨hl,hh⟩ := gridCommands_pair p m.best x hm hb hx
  refine ⟨m.best ⊔ x,hh,le_sup_left,?_,?_,?_⟩
  · obtain ⟨_,hj⟩ := hh
    exact forecast_min_le cfg p t.edges t.lastTarget (decisionStats p s t) _ hj hm hs
  · rw [(projectOffer_pair cfg p s.levels m.best x).2, ex]
  have hle : projectOffer cfg p s.levels (m.best ⊓ x) ≤ projectOffer cfg p s.levels m.best :=
    (projectOffer_pair cfg p s.levels m.best x).1.trans_le inf_le_left
  have hlow : m.caps.ceiling ≤ m.delivered (m.best ⊓ x) :=
    (senderReview_capMinima cfg p s t receipts hm hs).2.1.2
      ⟨_,Set.mem_insert_of_mem _ ⟨hl,hle⟩,rfl⟩
  have hpair : m.delivered (m.best ⊓ x) + m.delivered (m.best ⊔ x) ≤
      m.delivered m.best + m.delivered x :=
    projectedScore_submodular cfg p s.levels receipts t.lastTarget m.best x hb hx hm hs
  change m.caps.ceiling - m.reachable ≤ _
  linarith only [hpair,hlow,e]

/-- The upward comparison vector is the same one used in the native
audit. Starting at the projected forecast, keep only increases made
by the reachable hindsight winner. -/
theorem senderReview_waiting_step [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) (receipts : Fin R → List ℝ)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let m := senderReview cfg p s t receipts
    let x := projectOffer cfg p s.levels m.best
    let z := x ⊔ chooseReachable cfg p s.levels receipts t.lastTarget
    let D := evalBayesErmScore cfg p receipts t.lastTarget
    z ∈ laterCommands p x ∧ m.loss.forecastCeiling ≤ D x - D z := by
  intro m x z D
  obtain ⟨y,⟨_,hy⟩,_,_,ey,hg⟩ := senderReview_ceiling_raise cfg p s t receipts hm hs
  have hz : z ∈ gridCommands p R := by
    rw [show z = projectOffer cfg p s.levels y from ey.symm]
    exact projectOffer_grid_mem cfg p s.levels y hy
  have e : m.delivered y = D z := congrArg D ey
  exact ⟨⟨hz,le_sup_left⟩,hg.trans_eq (congrArg (D x - ·) e)⟩

/-- Account exactly for the part of the loss ascribed to the
forecast ceiling. Split the signed error over the *same* interval
into forecast versus reports, reports versus physical history, and
change between physical history and future. The forecast margin
and the extra gain from the upward comparison are both credits. -/
theorem senderReview_waiting_balance [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) (reported past receipts : Fin R → List ℝ)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let m := senderReview cfg p s t receipts
    let q := fun r => speakerMissFactor cfg p t.edges t.lastTarget r (decisionStats p s t r)
    let x := projectOffer cfg p s.levels m.best
    let z := x ⊔ chooseReachable cfg p s.levels receipts t.lastTarget
    let D := evalBayesErmScore cfg p receipts t.lastTarget
    let margin := m.forecast z - m.forecast x + m.waiting.refit
    let slack := D x - D z - m.loss.forecastCeiling
    0 ≤ m.waiting.refit ∧ 0 ≤ margin ∧ 0 ≤ slack ∧
      m.loss.forecastCeiling + margin + slack = m.waiting.refit +
        waitingError cfg p q reported x z + waitingError cfg p reported past x z +
        waitingError cfg p past receipts x z := by
  intro m q x z D margin slack
  obtain ⟨hz,hg⟩ := senderReview_waiting_step cfg p s t receipts hm hs
  obtain ⟨_,hb⟩ := senderReview_best_grid cfg p s t receipts hs
  have hx : x ∈ gridCommands p R := projectOffer_grid_mem cfg p s.levels m.best hb
  have h := (forecastRefit_greatest cfg p s.levels q t.lastTarget hm hs).2
  have h₀ : m.forecast x - m.forecast x ≤ m.waiting.refit := h ⟨x,⟨hx,le_rfl⟩,rfl⟩
  have h₁ : m.forecast x - m.forecast z ≤ m.waiting.refit := h ⟨z,hz,rfl⟩
  refine ⟨(sub_self _).symm.trans_le h₀,?_,sub_nonneg.mpr hg,?_⟩
  · unfold margin
    linarith only [h₁]
  · have e (a b) := waitingError_eq cfg p a b t.lastTarget x z hx hz.1 hm hs
    rw [← e, ← e, ← e]
    change _ + (evalBayesErmScore cfg p q t.lastTarget z -
      evalBayesErmScore cfg p q t.lastTarget x + m.waiting.refit) +
      (D x - D z - m.loss.forecastCeiling) = _
    unfold D
    ring

/-- Keep the new synchronization cost in the maximization. The exact
gain from jointly raising deadlines dominates the ceiling loss, but
never exceeds either of the two separate allowances. -/
theorem senderReview_joint_bounds [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) (receipts : Fin R → List ℝ)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let m := senderReview cfg p s t receipts
    m.loss.forecastCeiling ≤ m.joint ∧ m.joint ≤ m.waiting.bound := by
  intro m
  let q := fun r => speakerMissFactor cfg p t.edges t.lastTarget r (decisionStats p s t r)
  let x := projectOffer cfg p s.levels m.best
  obtain ⟨_,hb⟩ := senderReview_best_grid cfg p s t receipts hs
  have hx : x ∈ gridCommands p R := projectOffer_grid_mem cfg p s.levels m.best hb
  obtain ⟨hy,h⟩ := chooseLater_minimum cfg p receipts t.lastTarget hx hm hs
  obtain ⟨hz,hg⟩ := senderReview_waiting_step cfg p s t receipts hm hs
  exact ⟨hg.trans (sub_le_sub le_rfl (h _ hz)),
    waitingGain_le cfg p s.levels q receipts t.lastTarget hm hs _ hy⟩

/-- Split the playback term using a rule fitted on an arbitrary list
of other observations. The fit minimizes the residual on its own data.
On the scored decision the residual remains nonnegative, while the
transfer gain can be negative even for an optimal fit. -/
theorem senderReview_fit [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) (receipts : Fin R → List ℝ)
    (ds : List (WaitingSample ℝ)) (hw : ∀ d ∈ ds, 0 ≤ d.weight)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let m := senderReview cfg p s t receipts
    let x := projectOffer cfg p s.levels m.best
    let fit := fitLater cfg p ds x
    let best := chooseLater cfg p receipts t.lastTarget x
    let D := evalBayesErmScore cfg p receipts t.lastTarget
    let loss := fun y => waitingTotal ds fun d =>
      let q := fun r : Fin R => d.rows.getD r.val []
      waitingScore cfg p d y - waitingScore cfg p d (chooseLater cfg p q d.target x)
    IsLeast (loss '' laterCommands p x) (loss fit) ∧
      0 ≤ D fit - D best ∧ m.joint = (D x - D fit) + (D fit - D best) := by
  intro m x fit best D loss
  obtain ⟨_,hb⟩ := senderReview_best_grid cfg p s t receipts hs
  have hx : x ∈ gridCommands p R := projectOffer_grid_mem cfg p s.levels m.best hb
  have hy : fit ∈ laterCommands p x := (fitLater_minimum cfg p ds hw hx hm hs).1
  exact ⟨(fitLater_balance cfg p ds hw hx hm hs).2.1, sub_nonneg.mpr
    ((chooseLater_minimum cfg p receipts t.lastTarget hx hm hs).2 fit hy),
    (sub_add_sub_cancel (D x) (D fit) (D best)).symm⟩

theorem senderReview_joint_sample [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) (receipts : Fin R → List ℝ) (weight : ℝ) :
    let m := senderReview cfg p s t receipts
    let x := projectOffer cfg p s.levels m.best
    observedWaitingGain cfg p x ⟨weight,t.lastTarget,(List.finRange R).map receipts⟩ = m.joint := by
  have e : (fun r : Fin R => ((List.finRange R).map receipts).getD r.val []) = receipts :=
    funext (finRange_map_getD receipts [])
  dsimp only [observedWaitingGain,waitingScore]
  rw [e]
  rfl

/-- The ceiling term in the actual sender's regret is bounded using
only upward intervals from the projected forecast. The observed
hindsight optimum is needed to prove this comparison, but does not
appear in either branch of the bound. -/
theorem senderReview_ceiling_le [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) (receipts : Fin R → List ℝ)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let m := senderReview cfg p s t receipts
    m.loss.forecastCeiling ≤ m.waiting.bound := by
  obtain ⟨h₁,h₂⟩ := senderReview_joint_bounds cfg p s t receipts hm hs
  exact h₁.trans h₂

/-- Compare the actual choices with the full reachable grid, then the
unrestricted grid. Only the evaluator sees the physical receipt table. -/
theorem senderReview_margins [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) (receipts : Fin R → List ℝ)
    (hmax : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let m := senderReview cfg p s t receipts
    MenuLoss.Margins m.loss m.offers m.raw m.fee m.reachable m.forecast m.delivered := by
  let win := decisionStats p s t
  have hw := chooseLevelsHystRaw_minimum cfg p t.edges t.lastTarget win s.levels hmax hs
  obtain ⟨hi,he,horder⟩ := senderReview_capMinima cfg p s t receipts hmax hs
  dsimp only [senderReview] at hi he horder ⊢
  apply menuLoss_margins
  · exact hw.2.2
  · exact hw.1
  · exact table_min_le_reachable cfg p s.levels receipts t.lastTarget hmax hs
  · obtain ⟨y,hy,ey⟩ := he.1
    refine le_trans ?_ ey.le
    apply (chooseReachable_minimum cfg p s.levels receipts t.lastTarget hmax hs).2 y
    rcases hy with rfl | ⟨hg,_⟩
    · exact chooseLevelsHystBase_grid_mem cfg p t.edges t.lastTarget win s.levels hs
    · exact hg
  · exact horder
  intro a ha
  refine hi.2 ⟨a.1,?_,rfl⟩
  rcases ha with rfl | ⟨k,hk,rfl⟩
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨fun _ => k, fun _ => hk, rfl⟩

/-- A rival can overtake the chosen command only by overcoming its
original score deficit. Ties use the fee of the actual winning offer. -/
theorem senderReview_regret_eq_zero_iff [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) (receipts : Fin R → List ℝ)
    (hmax : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let m := senderReview cfg p s t receipts
    let shift := fun x => m.delivered x - m.forecast x
    m.loss.regret = 0 ↔ ∀ a ∈ m.offers, shift m.raw - shift a.1 ≤
      m.forecast a.1 + a.2 - (m.forecast m.raw + m.fee) := by
  intro m shift
  obtain ⟨_,hmax',hn,_⟩ := senderReview_margins cfg p s t receipts hmax hs
  constructor
  · intro hz a ha
    exact sub_nonpos.mp ((hmax'.2 ⟨a,ha,rfl⟩).trans_eq hz)
  · intro h
    obtain ⟨a,ha,he⟩ := hmax'.1
    exact le_antisymm (he.symm.trans_le (sub_nonpos.mpr (h a ha))) hn

/-- Exactly how good the restricted search can be. Its gap is at most
b iff one offered vector is within b of every raw grid command after
applying the same limiter. The rival need not be a common cap. -/
theorem senderReview_search_le_iff [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) (receipts : Fin R → List ℝ) (b : ℝ)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let m := senderReview cfg p s t receipts
    m.loss.search ≤ b ↔ ∃ a ∈ m.offers, ∀ y ∈ gridCommands p R,
      m.delivered a.1 ≤ m.delivered y + b := by
  intro m
  obtain ⟨_,_,_,_,_,_,_,hleast,_⟩ := senderReview_margins cfg p s t receipts hm hs
  obtain ⟨⟨x,hx,he⟩,hy⟩ := chooseReachable_minimum cfg p s.levels receipts t.lastTarget hm hs
  constructor
  · intro h
    obtain ⟨a,ha,ea⟩ := hleast.1
    have lt : m.delivered a.1 - m.reachable ≤ b := ea.trans_le h
    refine ⟨a,ha,fun y h => ?_⟩
    exact (sub_le_iff_le_add'.mp lt).trans (add_le_add (hy y h) le_rfl)
  · rintro ⟨a,ha,hle⟩
    have ex : m.delivered x = m.reachable :=
      congrArg (evalBayesErmScore cfg p receipts t.lastTarget) he
    have ht := hle x hx
    rw [ex] at ht
    exact (hleast.2 ⟨a,ha,rfl⟩).trans (sub_le_iff_le_add'.mpr ht)

/-- The first decision and any decision for which the sender permits
an immediate decrease have no loss from the descent limiter. -/
theorem senderReview_descent_eq_zero [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) (receipts : Fin R → List ℝ)
    (h : (s.levels.isEmpty || allowDownwardJump cfg p) = true) :
    (senderReview cfg p s t receipts).loss.descent = 0 := by
  have he : chooseReachable cfg p s.levels receipts t.lastTarget =
      chooseTableLevels cfg p receipts t.lastTarget := by
    unfold chooseReachable reachableIndex
    rw [ite_eq_left h]
    rfl
  let f := evalBayesErmScore cfg p receipts t.lastTarget
  change f (chooseReachable cfg p s.levels receipts t.lastTarget) -
    f (chooseTableLevels cfg p receipts t.lastTarget) = 0
  rw [he, sub_self]

/-- Restore the unrestricted benchmark, then account separately for
missing offers, ranking errors and the signed effect of pricing. -/
def OfferReview.score (m : OfferReview R) (ranking : ℝ) : ℝ :=
  m.loss.score m.benchmark ranking

/-- Replace just the missing cost above the forecast ceiling.
Keep the signed fee correction and the actual ranking regret. -/
def OfferReview.ceilingScore (m : OfferReview R) (bound : ℝ) : ℝ :=
  {m.loss with forecastCeiling := bound}.score m.benchmark m.loss.regret

def OfferReview.waitingScore (m : OfferReview R) : ℝ := m.ceilingScore m.waiting.bound

theorem OfferReview.ceilingScore_mono (m : OfferReview R) : Monotone m.ceilingScore :=
  fun _ _ h => add_le_add (add_le_add le_rfl
    (add_le_add (add_le_add le_rfl (add_le_add le_rfl h)) le_rfl)) le_rfl

theorem senderReview_score_joint [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) (receipts : Fin R → List ℝ)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let m := senderReview cfg p s t receipts
    m.score m.loss.regret ≤ m.ceilingScore m.joint ∧ m.ceilingScore m.joint ≤ m.waitingScore := by
  intro m
  obtain ⟨h₁,h₂⟩ := senderReview_joint_bounds cfg p s t receipts hm hs
  exact ⟨m.ceilingScore_mono h₁, m.ceilingScore_mono h₂⟩

theorem senderReview_score_le_waiting [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) (receipts : Fin R → List ℝ)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let m := senderReview cfg p s t receipts
    m.score m.loss.regret ≤ m.waitingScore := by
  obtain ⟨h₁,h₂⟩ := senderReview_score_joint cfg p s t receipts hm hs
  exact h₁.trans h₂

omit [DecidableEq H] in
private theorem menuLoss_total [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (renewal : ℝ) (prev : List (Fin R × ℝ)) (best base raw : Fin R → ℝ)
    (forecast future : (Fin R → ℝ) → ℝ) (winnerFee : ℝ) (caps : CapMinima ℝ)
    (reachable benchmark : ℝ) :
    let loss := menuLoss cfg p renewal prev best base raw forecast future winnerFee caps reachable benchmark
    let actual := future (projectOffer cfg p prev raw)
    actual - reachable = loss.search + (loss.regret + loss.priceShift) ∧
      actual = loss.score benchmark loss.regret := by
  have balance (paid free actual : ℝ) :
      let search := (free - caps.independent) +
        ((caps.independent - caps.ceiling) + (caps.ceiling - reachable))
      let excess := (actual + winnerFee - paid) + (paid - free - winnerFee)
      actual - reachable = search + excess ∧
        actual = benchmark + (search + (reachable - benchmark)) + excess := by
    dsimp only
    constructor <;> ring
  exact balance _ _ _

/-- The largest possible improvement over the chosen command on this
tenure is attained. It includes search and the unpriced cost of ranking,
but no descent loss since every rival faces the same limiter. -/
theorem senderReview_greatest [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) (receipts : Fin R → List ℝ)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let m := senderReview cfg p s t receipts
    IsGreatest ((fun y => m.delivered m.raw - m.delivered y) '' gridCommands p R)
      (m.loss.search + (m.loss.regret + m.loss.priceShift)) ∧
      m.delivered m.raw = m.score m.loss.regret ∧
      m.score m.loss.regret ≤ m.score m.loss.beforeMargin := by
  intro m
  obtain ⟨_,_,_,h,_⟩ := senderReview_margins cfg p s t receipts hm hs
  obtain ⟨⟨x,hx,he⟩,hy⟩ := chooseReachable_minimum cfg p s.levels receipts t.lastTarget hm hs
  let f := evalBayesErmScore cfg p receipts t.lastTarget
  have ex : m.delivered x = m.reachable := congrArg f he
  have balance : m.delivered m.raw - m.reachable =
      m.loss.search + (m.loss.regret + m.loss.priceShift) ∧
      m.delivered m.raw = m.score m.loss.regret :=
    menuLoss_total cfg p (probeRenewal cfg p t.edges) s.levels
      m.best m.base m.raw m.forecast f m.fee m.caps m.reachable m.benchmark
  refine ⟨?_, balance.2, add_le_add le_rfl (add_le_add h le_rfl)⟩
  rw [← balance.1]
  refine ⟨⟨x,hx,congrArg (m.delivered m.raw - ·) ex⟩, ?_⟩
  rintro _ ⟨y,hgrid,rfl⟩
  exact sub_le_sub le_rfl (hy y hgrid)

/-- Split a best rival around the actual choice. Each ordered rival
is feasible and improves the delivered score weakly. Their combined
gain covers the entire attainable gain, without assuming separable
speaker decisions or changing the physical receipts. -/
theorem senderReview_directional_gain [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) (receipts : Fin R → List ℝ)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let m := senderReview cfg p s t receipts
    let gain := fun y => m.delivered m.raw - m.delivered y
    ∃ a ∈ gridCommands p R, ∃ b ∈ gridCommands p R, a ≤ m.raw ∧ m.raw ≤ b ∧
      0 ≤ gain a ∧ 0 ≤ gain b ∧
      m.loss.search + (m.loss.regret + m.loss.priceShift) ≤ gain a + gain b := by
  intro m gain
  have hx : m.raw ∈ gridCommands p R :=
    chooseLevelsHystRaw_grid_mem cfg p t.edges t.lastTarget (decisionStats p s t) s.levels hs
  obtain ⟨⟨y,hy,ey⟩,h⟩ := (senderReview_greatest cfg p s t receipts hm hs).1
  let g := m.loss.search + (m.loss.regret + m.loss.priceShift)
  change gain y = g at ey
  obtain ⟨ha,hb⟩ := gridCommands_pair p m.raw y hm hx hy
  have la : gain (m.raw ⊓ y) ≤ g := h ⟨_,ha,rfl⟩
  have lb : gain (m.raw ⊔ y) ≤ g := h ⟨_,hb,rfl⟩
  have lg : g ≤ gain (m.raw ⊓ y) + gain (m.raw ⊔ y) := by
    have hp : m.delivered (m.raw ⊓ y) + m.delivered (m.raw ⊔ y) ≤
        m.delivered m.raw + m.delivered y :=
      projectedScore_submodular cfg p s.levels receipts t.lastTarget m.raw y hx hy hm hs
    rw [← ey]
    unfold gain
    linarith only [hp]
  exact ⟨_,ha,_,hb,inf_le_left,le_sup_left,by linarith only [lb,lg],by linarith only [la,lg],lg⟩

/-- Exact test for zero attainable gain over a decision's tenure.
It suffices to check decreases and increases separately. Either test
may move many speakers and many grid steps at once. -/
theorem senderReview_directional_iff [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) (receipts : Fin R → List ℝ)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let m := senderReview cfg p s t receipts
    m.loss.search + (m.loss.regret + m.loss.priceShift) = 0 ↔
      ∀ y ∈ gridCommands p R, (y ≤ m.raw ∨ m.raw ≤ y) → m.delivered m.raw ≤ m.delivered y := by
  intro m
  have h := (senderReview_greatest cfg p s t receipts hm hs).1
  constructor
  · intro ez y hy _
    exact sub_nonpos.mp ((h.2 ⟨y,hy,rfl⟩).trans_eq ez)
  intro he
  obtain ⟨a,ha,b,hb,la,lb,na,_,hsum⟩ := senderReview_directional_gain cfg p s t receipts hm hs
  exact le_antisymm (hsum.trans (add_nonpos (sub_nonpos.mpr (he a ha (.inl la)))
    (sub_nonpos.mpr (he b hb (.inr lb))))) (na.trans (h.2 ⟨a,ha,rfl⟩))

/-- Use the same score on the grid point stored by the sender. -/
theorem senderReview_transfer [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) (future : Fin R → AlgSpeakerStats ℝ)
    (hmax : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync)
    (hgrid : storedGrid p t =
      chooseLevelsGrid cfg p t.edges t.lastTarget (decisionStats p s t) s.levels) :
    let m := senderReview cfg p s t (fun r => rawTable p.knobs.latGrid (future r))
    deliveredScore cfg p t future = m.score m.loss.regret ∧
      m.score m.loss.regret ≤ m.score m.loss.beforeMargin := by
  intro m
  rw [deliveredScore, hgrid]
  exact (senderReview_greatest cfg p s t
    (fun r => rawTable p.knobs.latGrid (future r)) hmax hs).2

/-- Local minimum transferred to the forecast at the stored command.
The raw minimizer can be changed by the descent limiter. Keep that
change signed and remove the winning fee before pricing late blocks. -/
def senderOfferExcess [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) : ℝ :=
  let win := decisionStats p s t
  let score := evalBayesErmScore cfg p
    (fun r => speakerMissFactor cfg p t.edges t.lastTarget r (win r)) t.lastTarget
  let renewal := probeRenewal cfg p t.edges
  let best := chooseBayesErm cfg p t.edges t.lastTarget win
  let base := chooseLevelsHystBase cfg p t.edges t.lastTarget win s.levels
  let x := refineLevels cfg p renewal s.levels best base score
  let low := minimumOffer cfg p renewal s.levels best base score
  let fee := selectedFee x.2 (proposalPrice cfg p renewal s.levels best base score)
    (offerPrice cfg p renewal s.levels best score x.1)
  let limited := chooseLevelsGrid cfg p t.edges t.lastTarget win s.levels
  offerExcess low fee (score best) (score limited) (score x.1)

private theorem senderOfferExcess_eq [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) (past future : Fin R → AlgSpeakerStats ℝ) (alt : Fin R → ℝ)
    (hmax : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync)
    (hgrid : storedGrid p t =
      chooseLevelsGrid cfg p t.edges t.lastTarget (decisionStats p s t) s.levels) :
    senderOfferExcess cfg p s t = (storedTerms cfg p s t past future alt).hysteresis := by
  let win := decisionStats p s t
  have he := (chooseLevelsHystRaw_minimum cfg p t.edges t.lastTarget win s.levels hmax hs).1
  dsimp only [senderOfferExcess, storedTerms, compareWindow]
  rw [evalBayesErmScoreList_eq, evalBayesErmScoreList_eq, hgrid, ← he]
  have transfer (a b x f : ℝ) : offerExcess (x + f) f b a x = a - b := by
    change x + f - f - b + (a - x) = _
    ring
  exact transfer _ _ _ _

/-- Compare the stored command to any common cap on the very same
future receipts. Local search contributes no positive regret. The
remaining terms are the fee difference, the limiter, the prior, the
reporting error and drift. A cap may be chosen in hindsight. This is
a comparison on one tenure, with its actual starting state held fixed. -/
theorem sender_future_gap_le_cap [WorldPrior ℝ] (hk : TightKnobsValid kn) (lo hi N n k : ℕ)
    (hkcap : k ≤ max 1 kn.latGrid) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := senderAt dep la c kn w n
    let t := senderAt dep la c kn w (n+1)
    let win := decisionStats p s t
    let score := evalBayesErmScore cfg p
      (fun r => speakerMissFactor cfg p t.edges t.lastTarget r (win r)) t.lastTarget
    let best := chooseBayesErm cfg p t.edges t.lastTarget win
    let base := chooseLevelsHystBase cfg p t.edges t.lastTarget win s.levels
    let renewal := probeRenewal cfg p t.edges
    let x := refineLevels cfg p renewal s.levels best base score
    let fee := selectedFee x.2 (proposalPrice cfg p renewal s.levels best base score)
      (offerPrice cfg p renewal s.levels best score x.1)
    let alt := cappedLevels p s.levels best k
    let span := commitmentRange dep la c kn w lo hi N n
    let past := deliveredWindow dep la c kn w (feedbackStart dep la c kn w n) s.capCount
    let future := deliveredWindow dep la c kn w span.1 span.2
    let v := storedTerms cfg p s t past future alt
    committed s t = true →
      v.applied - v.alternative ≤ offerPrice cfg p renewal s.levels best score alt - fee +
        (score (storedGrid p t) - score x.1) + v.prior + v.reporting + v.drift := by
  intro cfg p s t win score best base renewal x fee alt span past future v hc
  have hg := sender_grid_eq dep la c kn w hk n hc
  have he : senderOfferExcess cfg p s t = v.hysteresis :=
    senderOfferExcess_eq cfg p s t past future alt hk.maxLat_pos c.sync.coe_nonneg hg
  have hr : v.rejected = score alt - score best := by
    dsimp only [v, storedTerms, compareWindow]
    rw [evalBayesErmScoreList_eq, evalBayesErmScoreList_eq]
    rfl
  have hv : v.applied - v.alternative =
      v.hysteresis + v.prior + v.reporting + v.drift - v.rejected := by
    dsimp only [v, storedTerms, compareWindow]
    have hsub (a b : ℝ) : sSub a b = a - b := rfl
    simp only [hsub]
    ring
  let low := minimumOffer cfg p renewal s.levels best base score
  have hmin : low ≤ score alt + offerPrice cfg p renewal s.levels best score alt :=
    (minimumOffer_isLeast cfg p renewal s.levels best base score).2
      (Set.mem_insert_of_mem _ ⟨k, hkcap, rfl⟩)
  have shift : senderOfferExcess cfg p s t =
      low - fee - score best + (score (storedGrid p t) - score x.1) := by
    rw [show storedGrid p t = _ from hg]
    rfl
  rw [hv, ← he, hr, shift]
  linarith only [hmin]

/-- Use the actual local minimum in the commitment comparison. The
remaining terms are the forecast prior, reporting and future drift,
the hindsight score and the correction for the stored command. -/
def commitmentLateAllowance [WorldPrior ℝ] (lo hi N n : ℕ) (j : Fin R → ℕ) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let p := tightParamsOfDeployment dep la c kn
  let s := senderAt dep la c kn w n
  let t := senderAt dep la c kn w (n+1)
  let d := deliveryComparison dep la c kn w lo hi N n j
  let terms := { d.terms with hysteresis := senderOfferExcess cfg p s t }
  lateBudget { d with terms }.bound (d.weight * d.terms.alternative)
    (d.weight * (onTimeScore cfg p t + d.adjustment))

/-- The priced menu transfers without slack to the physical late count
on each actual tenure. No prediction accuracy or positive price is assumed. -/
theorem commitmentLateCount_eq_allowance [population : WorldPrior ℝ] [TimingSupport population] (hk : TightKnobsValid kn) (lo hi N n : ℕ) (j : Fin R → ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    gridPenalty cfg p / (((hi-lo)*R : ℕ) : ℝ) * (commitmentLateCount dep la c kn w lo hi N n : ℝ)
      = commitmentLateAllowance dep la c kn w lo hi N n j := by
  intro cfg p
  let s := senderAt dep la c kn w n
  let t := senderAt dep la c kn w (n+1)
  let d := deliveryComparison dep la c kn w lo hi N n j
  let terms := { d.terms with hysteresis := senderOfferExcess cfg p s t }
  have h : { d with terms }.bound = d.bound := by
    dsimp only [terms, d, deliveryComparison, DeliveryComparison.bound]
    split
    next hc =>
      rw [senderOfferExcess_eq cfg p s t _ _ _ hk.maxLat_pos c.sync.coe_nonneg
        (sender_grid_eq dep la c kn w hk n hc)]
    · rw [zero_mul, zero_mul]
  rw [commitmentLateCount_eq dep la c kn w hk lo hi N n j]
  let q := onTimeScore cfg p t
  change d.weight * (d.terms.applied - q) =
    { d with terms }.bound + (d.weight * d.terms.alternative - d.weight * (q + d.adjustment))
  rw [h, ← show d.gap = d.bound from deliveryComparison_eq dep la c kn w hk lo hi N n j]
  unfold DeliveryComparison.gap
  ring

/-- The first charge recovers the physical count. The second drops
the ranking margin. The last two replace the forecast ceiling by the
best joint upward gain and its separate upper bound respectively. -/
structure CommitmentCharge where
  actual : ℝ
  beforeMargin : ℝ
  joint : ℝ
  waiting : ℝ

def commitmentMenu [WorldPrior ℝ] (lo hi N n : ℕ) : CommitmentCharge :=
  let cfg := AlgConfig.ofDeployment dep
  let p := tightParamsOfDeployment dep la c kn
  let s := senderAt dep la c kn w n
  let t := senderAt dep la c kn w (n+1)
  if committed s t then
    let span := commitmentRange dep la c kn w lo hi N n
    let future := deliveredWindow dep la c kn w span.1 span.2
    let m := senderReview cfg p s t (fun r => rawTable p.knobs.latGrid (future r))
    let weight := ((span.2 - span.1 : ℕ) : ℝ) / (((hi-lo)*R : ℕ) : ℝ)
    let charge := fun score => weight * (score - onTimeScore cfg p t)
    ⟨charge (m.score m.loss.regret), charge (m.score m.loss.beforeMargin),
      charge (m.ceilingScore m.joint), charge m.waitingScore⟩
  else ⟨0,0,0,0⟩

/-- The margin-aware charge recovers the physical late count in price
units, even on an empty tenure or a skipped event. -/
theorem commitmentMenu_spec [WorldPrior ℝ] (hk : TightKnobsValid kn) (lo hi N n : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let a := commitmentMenu dep la c kn w lo hi N n
    gridPenalty cfg p / (((hi-lo)*R : ℕ) : ℝ) *
      (commitmentLateCount dep la c kn w lo hi N n : ℝ) = a.actual ∧ a.actual ≤ a.beforeMargin := by
  intro cfg p
  dsimp only [commitmentMenu, commitmentLateCount]
  split
  next hc =>
    let t := senderAt dep la c kn w (n+1)
    let span := commitmentRange dep la c kn w lo hi N n
    obtain ⟨he,hl⟩ := senderReview_transfer cfg p (senderAt dep la c kn w n) t
      (deliveredWindow dep la c kn w span.1 span.2) hk.maxLat_pos c.sync.coe_nonneg
      (sender_grid_eq dep la c kn w hk n hc)
    refine ⟨?_, mul_le_mul_of_nonneg_left (sub_le_sub hl le_rfl)
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))⟩
    rw [← he, applied_sub_onTime dep la c kn w hk, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => late_scale dep la c kn w t _ _ r _ _
  · simp only [Nat.cast_zero, mul_zero, le_refl, and_self]

theorem commitmentMenu_joint [WorldPrior ℝ] (hk : TightKnobsValid kn) (lo hi N n : ℕ) :
    let a := commitmentMenu dep la c kn w lo hi N n
    a.actual ≤ a.joint ∧ a.joint ≤ a.waiting := by
  dsimp only [commitmentMenu]
  split
  · obtain ⟨h₁,h₂⟩ := senderReview_score_joint (AlgConfig.ofDeployment dep)
      (tightParamsOfDeployment dep la c kn) (senderAt dep la c kn w n)
      (senderAt dep la c kn w (n+1)) (fun r => rawTable kn.latGrid
        (deliveredWindow dep la c kn w (commitmentRange dep la c kn w lo hi N n).1
          (commitmentRange dep la c kn w lo hi N n).2 r)) hk.maxLat_pos c.sync.coe_nonneg
    exact ⟨mul_le_mul_of_nonneg_left (sub_le_sub h₁ le_rfl)
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
      mul_le_mul_of_nonneg_left (sub_le_sub h₂ le_rfl)
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))⟩
  · exact ⟨le_rfl,le_rfl⟩

theorem commitmentMenu_le_waiting [WorldPrior ℝ] (hk : TightKnobsValid kn) (lo hi N n : ℕ) :
    let a := commitmentMenu dep la c kn w lo hi N n
    a.actual ≤ a.waiting := by
  obtain ⟨h₁,h₂⟩ := commitmentMenu_joint dep la c kn w hk lo hi N n
  exact h₁.trans h₂

theorem commitmentLateCount_le [population : WorldPrior ℝ] [TimingSupport population] (hk : TightKnobsValid kn) (lo hi N n : ℕ) (j : Fin R → ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    gridPenalty cfg p / (((hi-lo)*R : ℕ) : ℝ) * (commitmentLateCount dep la c kn w lo hi N n : ℝ)
      ≤ commitmentLateAllowance dep la c kn w lo hi N n j :=
  (commitmentLateCount_eq_allowance dep la c kn w hk lo hi N n j).le

end CommitmentLoss

/-- Unconditional weighted count of physical late speaker-blocks in
the scored commitment ranges. The comparator can use hindsight.
The price is per source block, before correcting for playback demand. -/
theorem unified_commitmentLateCount_le [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (lo hi N : UnifiedSpace H R → ℕ)
    (j : UnifiedSpace H R → ℕ → Fin R → ℕ) :
    let pen := gridPenalty (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn)
    (∫⁻ ω, ENNReal.ofReal (pen / (((hi ω - lo ω)*R : ℕ) : ℝ) *
      ((∑ n ∈ Finset.range (N ω), commitmentLateCount dep la c kn (unifiedWorld dep ω)
        (lo ω) (hi ω) (N ω) n : ℕ) : ℝ)) ∂unifiedMeasure) ≤
    ∫⁻ ω, ENNReal.ofReal (∑ n ∈ Finset.range (N ω), commitmentLateAllowance dep la c kn
      (unifiedWorld dep ω) (lo ω) (hi ω) (N ω) n (j ω n)) ∂unifiedMeasure := by
  intro pen
  refine MeasureTheory.lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
  rw [Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ =>
    commitmentLateCount_le dep la c kn (unifiedWorld dep ω) hk (lo ω) (hi ω) (N ω) n (j ω n)

/-- Under the full prior the measured late charge is exactly the
margin-aware charge, and is bounded above by ignoring all margins.
The event and source cutoffs can depend on the whole trajectory. -/
theorem unified_commitmentMenu_le [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (lo hi N : UnifiedSpace H R → ℕ) :
    let pen := gridPenalty (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn)
    let budget := fun f : CommitmentCharge → ℝ => ∫⁻ ω, ENNReal.ofReal (∑ n ∈ Finset.range (N ω),
      f (commitmentMenu dep la c kn (unifiedWorld dep ω)
        (lo ω) (hi ω) (N ω) n)) ∂unifiedMeasure
    (∫⁻ ω, ENNReal.ofReal (pen / (((hi ω - lo ω)*R : ℕ) : ℝ) *
      ((∑ n ∈ Finset.range (N ω), commitmentLateCount dep la c kn (unifiedWorld dep ω)
        (lo ω) (hi ω) (N ω) n : ℕ) : ℝ)) ∂unifiedMeasure) = budget CommitmentCharge.actual ∧
        budget CommitmentCharge.actual ≤ budget CommitmentCharge.beforeMargin := by
  intro pen budget
  have h (ω n) := commitmentMenu_spec dep la c kn (unifiedWorld dep ω) hk
    (lo ω) (hi ω) (N ω) n
  constructor
  · refine congrArg (fun f => ∫⁻ ω, f ω ∂unifiedMeasure) (funext fun ω => ?_)
    refine congrArg ENNReal.ofReal ?_
    rw [Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => (h ω n).1
  · exact MeasureTheory.lintegral_mono fun ω => ENNReal.ofReal_le_ofReal
      (Finset.sum_le_sum fun n _ => (h ω n).2)

/-- A single attempted window passes at a given grid price exactly when
the physical histogram used for the sender comparison has zero misses
on that interval. This keeps the number of requests per block explicit. -/
theorem demand_ready_iff_no_bad_blocks [WorldPrior ℝ] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (w : World H R) (r : Fin R)
    (q : BlockDemand ℝ) {j : ℕ} (hj : j ≤ max 1 kn.latGrid)
    (he : q.level = gridPoint (max 1 kn.latGrid) kn.maxLat j) :
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep la c kn
    q.ready (fun b level => (blockReceipt dep la c kn w r b).any fun t =>
      AlgScalar.le (physicalDelay cfg tp r (w.source.capture (b * cfg.capBlock)) t) level) ↔
    windowBadBlocks (deliveredWindow dep la c kn w q.blocks.1 (q.blocks.2+1) r) j = 0 := by
  intro cfg tp
  unfold BlockDemand.ready
  rw [he]
  erw [fold_physical_bad cfg tp r (fun b => w.source.capture (b * cfg.capBlock))
    (blockReceipt dep la c kn w r) _ hk.maxLat_pos hj]
  generalize List.range' _ _ = xs
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, List.map_cons, List.sum_cons,
      Nat.add_eq_zero_iff, ih]
    simp
    exact fun _ => rfl

/-- The regulator can serve a candidate at its grid price exactly when
one of its attempts has zero bad blocks in the physical delay table.
The price can change across the switch, including within a retry. -/
theorem requests_grid_histogram [WorldPrior ℝ] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (w : World H R) (r : Fin R)
    (sw : ℕ) (old new target : ℝ) (last : Option (PlayMemory ℝ)) (k : ℕ) (cutoff : ℝ) :
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep la c kn
    let win := demandAt cfg.capBlock tp.lookahead sw (gridSnap tp old) (gridSnap tp new)
    let atGrid := fun q => (service cfg tp r (fun b => w.source.capture (b * cfg.capBlock))
      (blockReceipt dep la c kn w r) cutoff q).grid
    let g := max 1 kn.latGrid
    let clear := fun x : ℝ =>
      let range := blockRange cfg.capBlock tp.lookahead x
      let cmd := if AlgScalar.lt x (AlgScalar.ofNat sw) then old else new
      let j := gridFloorIdx g kn.maxLat cmd
      let table := deliveredWindow dep la c kn w range.1 (range.2+1) r
      if AlgScalar.lt x s0 then false else decide (windowBadBlocks table j = 0)
    (requests kn.speedBound tp.playout target last k win).any atGrid =
      (availablePosition kn.speedBound tp.playout target last k clear).isSome := by
  intro cfg tp win atGrid g clear
  let ok := fun b level => (blockReceipt dep la c kn w r b).any fun t =>
    AlgScalar.le (physicalDelay cfg tp r (w.source.capture (b * cfg.capBlock)) t) level
  have hidx (cmd : ℝ) : gridFloorIdx g kn.maxLat cmd ≤ g := by
    unfold gridFloorIdx
    rw [show max 1 g = g from max_eq_right (le_max_left _ _)]
    dsimp only
    split <;> omega
  have hw : (fun x => (win x).any (·.ready ok)) = clear := by
    funext x
    dsimp only [win, demandAt, clear]
    split
    · rfl
    · rw [Option.any_some]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_iff]
      split
      · exact demand_ready_iff_no_bad_blocks dep la c hk w r _ (hidx old) rfl
      · exact demand_ready_iff_no_bad_blocks dep la c hk w r _ (hidx new) rfl
  exact (requests_served kn.speedBound tp.playout target last k win ok).trans (by rw [hw])

end Unisono.Solutions.Tight
