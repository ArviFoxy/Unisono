/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedTightBlockLoss
public import Unisono.Solutions.Adaptive.UnifiedTightDemandKernel

/-!
# From source block counts to missed output frames

One charge per late block at the sender's actual grid price. The excess
counts repeated demand beyond the block size. Unrequested blocks cost
nothing, even when a whole receiver has lost synchronization. The terms
are functions of the same run and no independence of requests and
receipts is required.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory Filter Finset
open scoped ENNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel
open Unisono.Solutions.Adaptive.UnifiedTightDemandKernel

variable {H : Type} {R : ℕ}

section Counting
variable {K : Type} (B I : Finset ℕ) (price : ℕ → Option K)
  (ready : ℕ → K → Bool) (q : ℕ → Option (Requests K)) (grid : ℕ → Bool)

/-- All selected endpoints, including those of successful requests. -/
def endpointUses (b : ℕ) : ℕ :=
  ∑ k ∈ I, if endpoint (q k) = some b then 1 else 0

private theorem split_grid (a : Option (Requests K)) (ok : Bool) :
    (!ok).toNat + saved price ready a ok =
      ((endpoint a).any (senderLate price ready)).toNat +
        (correction price ready a ok).isSome.toNat := by
  unfold saved correction endpoint
  cases ok
  · cases h : a.bind focusWindow with
    | none => rfl
    | some w =>
      simp only [Option.map_some, Option.any_some, senderLate, Bool.false_eq_true, ↓reduceIte]
      cases price w.blocks.2 with
      | none => rfl
      | some level =>
        simp only [Option.any_some]
        cases ready w.blocks.2 level <;> cases ready w.blocks.2 w.level <;> rfl
  · simp

/-- Reindex before taking any expectations. This retains the correlation
between repeated requests and late delivery. -/
private theorem sum_endpoint (support : ∀ b, b ∉ B → price b = none) :
    (∑ k ∈ I, ((endpoint (q k)).any (senderLate price ready)).toNat) =
      ∑ b ∈ B, if senderLate price ready b then endpointUses I q b else 0 := by
  simp only [endpointUses, Finset.ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  cases endpoint (q k) with
  | none => simp
  | some j =>
    by_cases hj : j ∈ B
    · rw [sum_eq_single_of_mem j hj]
      · cases h : senderLate price ready j <;> simp [h]
      · intro b _ hb
        simp [Ne.symm hb]
    · simp [senderLate, support j hj]
      exact fun _ hb _ he => hj (he.symm ▸ hb)

/-- Rounding an active block up to capacity costs exactly its unfilled
portion. Zero demand has zero rounding cost. -/
theorem blockCharge_eq (size n : ℕ) :
    blockCharge size n = n + (if n = 0 then 0 else size - n) := by
  unfold blockCharge
  split <;> omega

def lateCapacity (size : ℕ) : ℕ :=
  ∑ b ∈ B, if senderLate price ready b then blockCharge size (endpointUses I q b) else 0

def roundingCost (size : ℕ) : ℕ :=
  ∑ b ∈ B, if senderLate price ready b then
    (let n := endpointUses I q b
     if n = 0 then 0 else size - n) else 0

theorem grid_charge_eq (size : ℕ) (support : ∀ b, b ∉ B → price b = none) :
    lateCapacity B I price ready q size +
      (∑ k ∈ I, (correction price ready (q k) (grid k)).isSome.toNat) =
    (∑ k ∈ I, (!(grid k)).toNat) +
      (∑ k ∈ I, saved price ready (q k) (grid k)) + roundingCost B I price ready q size := by
  have h := sum_congr (s₁ := I) rfl fun k _ => split_grid price ready (q k) (grid k)
  rw [sum_add_distrib, sum_add_distrib, sum_endpoint B I price ready q support] at h
  rw [h, add_right_comm _ _ (roundingCost ..)]
  congr 1
  unfold roundingCost lateCapacity
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  split
  · exact blockCharge_eq _ _
  · rfl

end Counting

/-- The priced endpoint charge includes arbitrary repetitions. Overcount
relative to the schedule occurs only on partially used late blocks. -/
def demandCharge (B I : Finset ℕ) (size : ℕ) (price : ℕ → Option ℝ)
    (ready : ℕ → ℝ → Bool) (q : ℕ → Option (Requests ℝ)) (s : ℕ → Service)
    (other : ℕ → ℕ) : ℕ :=
  lateCapacity B I price ready q size +
    (∑ k ∈ I, (correction price ready (q k) (s k).grid).isSome.toNat) +
    (∑ k ∈ I, (s k).early) + (∑ k ∈ I, other k) -
    ((∑ k ∈ I, saved price ready (q k) (s k).grid) + ∑ k ∈ I, (s k).slack)

private theorem demandCharge_eq (B I : Finset ℕ) (size : ℕ) (price : ℕ → Option ℝ)
    (ready : ℕ → ℝ → Bool) (q : ℕ → Option (Requests ℝ)) (s : ℕ → Service)
    (other : ℕ → ℕ) (support : ∀ b, b ∉ B → price b = none) :
    demandCharge B I size price ready q s other =
      (∑ k ∈ I, ((s k).upper + other k)) + roundingCost B I price ready q size := by
  have balance (a : Service) : a.upper + a.slack = (!a.grid).toNat + a.early := by
    rcases a with ⟨_|_, _|_, _⟩ <;> rfl
  have h := sum_congr (s₁ := I) rfl fun k _ => balance (s k)
  rw [sum_add_distrib, sum_add_distrib] at h
  unfold demandCharge
  rw [grid_charge_eq B I price ready q (fun k => (s k).grid) size support, sum_add_distrib]
  omega

section Playback
variable [DecidableEq H] [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (p : UnifiedSpace H R) (r : Fin R)

/-- Delay on the sender's grid immediately after handing over this block. -/
def handoverPrice (B : Finset ℕ) (b : ℕ) : Option ℝ :=
  if b ∈ B then
    let n := Classical.choose (unifiedTightSolution_exists_handed_step dep la c hk p la b)
    let st := senderAt dep la c kn (unifiedWorld dep p) (n+1)
    some (storedGrid (tightParamsOfDeployment dep la c kn) st r)
  else none

def outputRequests (k : ℕ) : Option (Requests ℝ) :=
  let w := unifiedWorld dep p
  let d := w.speaker r
  let b := d.blockOf k
  let h := dep.host r
  let n := Classical.choose (unifiedTightSolution_exists_asked_step dep la c hk p la r b)
  if d.asked b < d.out k then
    blockRequests (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) h
      (tightHostStateAt dep la c kn w la h n) ((w.clock h).read (d.asked b)) r (d.first b)
      (d.first (b+1) - d.first b) (d.reported b) k
  else none

def receiptReady (kn : TightKnobs ℝ) (p : UnifiedSpace H R) (r : Fin R) :=
  let w := unifiedWorld dep p
  let cfg := AlgConfig.ofDeployment dep
  meetsGrid cfg (tightParamsOfDeployment dep la c kn) r
    (fun b => w.source.capture (b * cfg.capBlock)) (blockReceipt dep la c kn w r)

theorem scheduled_grid_eq (k : ℕ) :
    (scheduledService dep la c hk p r k).grid =
      ((outputRequests dep la c hk p r k).map
        (fun q => served q (receiptReady dep la c kn p r))).getD true := by
  dsimp only [scheduledService, requestedServiceAt, outputRequests, blockService]
  split
  · generalize blockRequests (AlgConfig.ofDeployment dep) _ _ _ _ _ _ _ _ _ = q
    cases q <;> rfl
  · rfl

def nonDeliveryCharge (k : ℕ) : ℕ :=
  let w := unifiedWorld dep p
  let f := (unifiedTightSolution dep la c kn).plays w la r
  let a := outputCheck dep la c hk p r k
  a.maximum - a.delivery + extraCapAt dep w r f k

def demandMaximum (B I : Finset ℕ) : ℕ :=
  demandCharge B I (AlgConfig.ofDeployment dep).capBlock (handoverPrice dep la c hk p r B)
    (receiptReady dep la c kn p r) (outputRequests dep la c hk p r)
    (scheduledService dep la c hk p r) (nonDeliveryCharge dep la c hk p r)

/-- Exact price of replacing the request-by-request grid loss by a block
budget, on arbitrary finite source and output intervals. -/
theorem demandMaximum_eq (B I : Finset ℕ) :
    demandMaximum dep la c hk p r B I =
      (∑ k ∈ I, scheduledMaximum dep la c hk p r k) +
        roundingCost B I (handoverPrice dep la c hk p r B) (receiptReady dep la c kn p r)
          (outputRequests dep la c hk p r) (AlgConfig.ofDeployment dep).capBlock := by
  unfold demandMaximum
  rw [demandCharge_eq _ _ _ _ _ _ _ _ (fun b hb => by simp [handoverPrice, hb])]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  dsimp only [scheduledMaximum, nonDeliveryCharge, Service.upper]
  rw [← add_assoc, add_comm _ (_ - _)]

end Playback

theorem handover_exists (dep : Deployment H R) (p : UnifiedSpace H R) (T : Time) :
    ∃ b, T ≤ (unifiedWorld dep p).source.handed b := by
  obtain ⟨b,hb⟩ := unifiedWorld_capture_unbounded_tight dep p T
  exact ⟨b,hb.le⟩

def handoversBefore (dep : Deployment H R) (p : UnifiedSpace H R) (T : Time) : Finset ℕ :=
  range (Nat.find (handover_exists dep p T))

theorem mem_handoversBefore (dep : Deployment H R) (p : UnifiedSpace H R) (T : Time) (b : ℕ) :
    b ∈ handoversBefore dep p T ↔ (unifiedWorld dep p).source.handed b < T := by
  rw [handoversBefore, mem_range]
  constructor
  · exact fun h => lt_of_not_ge (Nat.find_min (handover_exists dep p T) h)
  · exact fun h => lt_of_not_ge fun hle => h.not_ge ((Nat.find_spec (handover_exists dep p T)).trans
      ((unifiedWorld dep p).source.handed_mono hle))

section Prices

/-- The debit against the sender's tables, the unused-block credit, and
excess demand are distinct even when all requests hit one lost block. -/
theorem lateCapacity_balance {K : Type} (B I : Finset ℕ) (price : ℕ → Option K)
    (ready : ℕ → K → Bool) (q : ℕ → Option (Requests K)) (size : ℕ) :
    let late := senderLate price ready
    let uses := endpointUses I q
    lateCapacity B I price ready q size +
        (∑ b ∈ B, if late b ∧ uses b = 0 then size else 0) =
      size * (∑ b ∈ B, (late b).toNat) +
        ∑ b ∈ B, if late b then uses b - size else 0 := by
  intro late uses
  unfold lateCapacity
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  change (if late b then blockCharge size (uses b) else 0) + _ = _
  cases late b <;> by_cases h : uses b = 0 <;> simp [blockCharge,h]

variable [DecidableEq H] [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (p : UnifiedSpace H R) (r : Fin R)

def handoverBin (b : ℕ) : ℕ :=
  let n := Classical.choose (unifiedTightSolution_exists_handed_step dep la c hk p la b)
  let st := senderAt dep la c kn (unifiedWorld dep p) (n+1)
  gridFloorIdx (max 1 kn.latGrid) kn.maxLat (assocGet st.levels r 0)

/-- Collect blocks with the same sender deadline, whether or not the
receiver ultimately requested them. No receiver decision enters the table. -/
def pricedTable (B : Finset ℕ) (j : ℕ) : AlgSpeakerStats ℝ :=
  let w := unifiedWorld dep p
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c kn
  let blocks := B.filter fun b => handoverBin dep la c hk p r b = j
  blocks.toList.foldl (fun s b => physicalBlock cfg tp r (w.source.capture (b * cfg.capBlock))
    (blockReceipt dep la c kn w r b) s) (AlgSpeakerStats.empty kn.latGrid)

/-- Sum of physical histogram counts at the actual prices, including
all switches, prior to deducting unused capacity. -/
theorem senderLate_eq_badBlocks (B : Finset ℕ) :
    (∑ b ∈ B, (senderLate (handoverPrice dep la c hk p r B)
      (receiptReady dep la c kn p r) b).toNat) =
    ∑ j ∈ range (max 1 kn.latGrid + 1), windowBadBlocks (pricedTable dep la c hk p r B j) j := by
  let index := handoverBin dep la c hk p r
  have hidx : ∀ b ∈ B, index b ∈ range (max 1 kn.latGrid + 1) := by
    intro b _
    rw [mem_range, Nat.lt_succ_iff]
    unfold index handoverBin gridFloorIdx
    rw [show max 1 (max 1 kn.latGrid) = max 1 kn.latGrid from max_eq_right (le_max_left _ _)]
    dsimp only
    split <;> omega
  rw [← sum_fiberwise_of_maps_to hidx]
  refine sum_congr rfl fun j hj => ?_
  let blocks := B.filter fun b => index b = j
  let w := unifiedWorld dep p
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c kn
  have h := fold_physical_bad cfg tp r (fun b => w.source.capture (b * cfg.capBlock))
    (blockReceipt dep la c kn w r) blocks.toList hk.maxLat_pos
    (j := j) (Nat.le_of_lt_succ (mem_range.mp hj))
  refine Eq.trans ?_ h.symm
  rw [← List.sum_toFinset _ (nodup_toList blocks), toList_toFinset]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨hb,hj⟩ := mem_filter.mp hb
  rw [← hj]
  simp only [senderLate, handoverPrice, hb, ↓reduceIte, Option.any_some]
  rfl

/-- Source-side formula for the full finite charge. The leading term is
the sender's physical histogram, with a separate credit for unused blocks.
No division by a possibly empty interval or subtraction of infinite rates. -/
theorem demandMaximum_histogram (B I : Finset ℕ) :
    let size := (AlgConfig.ofDeployment dep).capBlock
    let price := handoverPrice dep la c hk p r B
    let ready := receiptReady dep la c kn p r
    let q := outputRequests dep la c hk p r
    let s := scheduledService dep la c hk p r
    let late := senderLate price ready
    let uses := endpointUses I q
    demandMaximum dep la c hk p r B I =
      size * (∑ j ∈ range (max 1 kn.latGrid + 1),
        windowBadBlocks (pricedTable dep la c hk p r B j) j) +
      (∑ b ∈ B, if late b then uses b - size else 0) +
      (∑ k ∈ I, (correction price ready (q k) (s k).grid).isSome.toNat) +
      (∑ k ∈ I, (s k).early) + (∑ k ∈ I, nonDeliveryCharge dep la c hk p r k) -
      ((∑ b ∈ B, if late b ∧ uses b = 0 then size else 0) +
        (∑ k ∈ I, saved price ready (q k) (s k).grid) + ∑ k ∈ I, (s k).slack) := by
  intro size price ready q s late uses
  have h := lateCapacity_balance B I price ready q size
  rw [← senderLate_eq_badBlocks dep la c hk p r B, ← h]
  unfold demandMaximum demandCharge
  dsimp only [late, uses, price, ready, q, s, size]
  omega

end Prices

section Corrections

/-- A change in price costs a frame only when the endpoint arrived inside
the interval between the two deadlines. Permanent losses cannot contribute. -/
theorem reprice_interval (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ) (r : Fin R)
    (capture : ℕ → ℝ) (first : ℕ → Option ℝ) (price : ℕ → Option ℝ)
    (a : Option (Requests ℝ)) (ok : Bool)
    (hc : correction price (meetsGrid cfg tp r capture first) a ok = some .reprice) :
    ∃ w level t, a.bind focusWindow = some w ∧ price w.blocks.2 = some level ∧
      first w.blocks.2 = some t ∧
      w.level < physicalDelay cfg tp r (capture w.blocks.2) t ∧
      physicalDelay cfg tp r (capture w.blocks.2) t ≤ level := by
  unfold correction at hc
  split at hc
  · contradiction
  cases hw : a.bind focusWindow with
  | none => simp [hw] at hc
  | some w =>
    rw [hw] at hc
    cases hp : price w.blocks.2 with
    | none => simp [hp] at hc
    | some level =>
      cases ht : first w.blocks.2 with
      | none => simp [hp,meetsGrid,ht] at hc
      | some t =>
        simp only [hp, meetsGrid, ht, Option.any_some] at hc
        split at hc
        · contradiction
        next hg =>
          split at hc
          · cases hc
          next hr =>
            simp at hg
            exact ⟨w,level,t,rfl,hp,ht,lt_of_not_ge (fun h => hr (decide_eq_true h)),
              of_decide_eq_true hg⟩

/-- Even with a timely endpoint, the required window can straddle a block
boundary. Charge this case only if a strictly earlier block failed. -/
theorem fringe_requires_earlier_block {K : Type} (price : ℕ → Option K)
    (ready : ℕ → K → Bool) (a : Option (Requests K))
    (hc : correction price ready a ((a.map (fun q => served q ready)).getD true) = some .fringe) :
    ∃ w b, a.bind focusWindow = some w ∧ w.blocks.1 ≤ b ∧ b < w.blocks.2 ∧
      ¬ready b w.level := by
  cases a with
  | none => contradiction
  | some q =>
    simp only [Option.map_some, Option.getD_some, correction, Option.bind_some] at hc
    split at hc
    · contradiction
    next hs =>
      cases hw : focusWindow q with
      | none => simp [hw] at hc
      | some w =>
        rw [hw] at hc
        have he : ready w.blocks.2 w.level := by
          cases hp : price w.blocks.2 with
          | none => simp [hp] at hc
          | some level =>
            simp only [hp] at hc
            split at hc
            · contradiction
            split at hc
            · assumption
            · cases hc
        refine ⟨w,?_⟩
        by_contra hn
        apply hs
        have ha : w.ready ready := by
          simp only [BlockDemand.ready, List.all_eq_true, List.mem_range'_1]
          intro b hb
          by_cases h : b = w.blocks.2
          · exact h.symm ▸ he
          · exact of_not_not fun h' => hn ⟨b,hw,hb.1,by omega,h'⟩
        simp only [served, Bool.or_eq_true, Option.any_eq_true]
        unfold focusWindow at hw
        cases h : q.2 with
        | none =>
          rw [h] at hw
          exact .inl ⟨w,hw,ha⟩
        | some z =>
          rw [h] at hw
          exact .inr ⟨w,hw,ha⟩

end Corrections

section Prior
variable [DecidableEq H] [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

def demandRate : ℝ≥0∞ :=
  longRun fun T => ∫⁻ p : UnifiedSpace H R,
    (R : ℝ≥0∞)⁻¹ * ∑ r, (demandMaximum dep la c hk p r (handoversBefore dep p T)
      (range (Nat.find (unifiedWorld_output_exists dep p T r))) : ℝ≥0∞) ∂unifiedMeasure

/-- Unconditional missed samples per speaker per second. Every term is
evaluated on the same networked trace. In particular, the excess and
the correction terms still depend on the controller's request history. -/
theorem unifiedTightSolution_longRun_missed_demand :
    tightOutputRate dep la c kn (fun _ _ f k => missedAt f k) ≤ demandRate dep la c hk := by
  refine (unifiedTightSolution_longRun_missed_scheduled dep la c hk).trans ?_
  unfold inputRate demandRate longRun
  refine limsup_le_limsup (Eventually.of_forall fun T =>
    ENNReal.div_le_div_right (lintegral_mono fun p => ?_) _)
  rw [World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep p T)]
  refine mul_le_mul_right (sum_le_sum fun r _ => ?_) _
  rw [← Nat.cast_sum, demandMaximum_eq]
  exact Nat.cast_le.mpr (Nat.le_add_right _ _)

end Prior

end Unisono.Solutions.Tight
