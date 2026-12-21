-- SPDX-License-Identifier: AGPL-3.0-only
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

set_option linter.concreteInstances false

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
    · rw [Finset.sum_eq_zero]
      · simp [senderLate, support j hj]
      · intro b hb
        have hne : j ≠ b := fun he => hj (he.symm ▸ hb)
        simp [hne]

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
def handoverPrice [population : WorldPrior ℝ] [TimingSupport population] (B : Finset ℕ) (b : ℕ) : Option ℝ :=
  if b ∈ B then
    let n := Classical.choose (unifiedTightSolution_exists_handed_step dep la c hk p la b)
    let st := senderAt dep la c kn (unifiedWorld dep p) (n+1)
    some (storedGrid (tightParamsOfDeployment dep la c kn) st r)
  else none

def outputRequests [population : WorldPrior ℝ] [TimingSupport population] (k : ℕ) : Option (Requests ℝ) :=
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

def receiptReady [population : WorldPrior ℝ] [TimingSupport population] (kn : TightKnobs ℝ) (p : UnifiedSpace H R) (r : Fin R) :=
  let w := unifiedWorld dep p
  let cfg := AlgConfig.ofDeployment dep
  meetsGrid cfg (tightParamsOfDeployment dep la c kn) r
    (fun b => w.source.capture (b * cfg.capBlock)) (blockReceipt dep la c kn w r)

theorem scheduled_grid_eq [population : WorldPrior ℝ] [TimingSupport population] (k : ℕ) :
    (scheduledService dep la c hk p r k).grid =
      ((outputRequests dep la c hk p r k).map
        (fun q => served q (receiptReady dep la c kn p r))).getD true := by
  dsimp only [scheduledService, requestedServiceAt, outputRequests, blockService]
  split
  · generalize blockRequests (AlgConfig.ofDeployment dep) _ _ _ _ _ _ _ _ _ = q
    cases q <;> rfl
  · rfl

def nonDeliveryCharge [population : WorldPrior ℝ] [TimingSupport population] (k : ℕ) : ℕ :=
  let w := unifiedWorld dep p
  let f := (unifiedTightSolution dep la c kn).plays w la r
  let a := outputCheck dep la c hk p r k
  a.maximum - a.delivery + extraCapAt dep w r f k

def demandMaximum [population : WorldPrior ℝ] [TimingSupport population] (B I : Finset ℕ) : ℕ :=
  demandCharge B I (AlgConfig.ofDeployment dep).capBlock (handoverPrice dep la c hk p r B)
    (receiptReady dep la c kn p r) (outputRequests dep la c hk p r)
    (scheduledService dep la c hk p r) (nonDeliveryCharge dep la c hk p r)

/-- Exact price of replacing the request-by-request grid loss by a block
budget, on arbitrary finite source and output intervals. -/
theorem demandMaximum_eq [population : WorldPrior ℝ] [TimingSupport population] (B I : Finset ℕ) :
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

section PopulationHandovers
variable [population : WorldPrior ℝ] [TimingSupport population]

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

end PopulationHandovers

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

def handoverBin [population : WorldPrior ℝ] [TimingSupport population] (b : ℕ) : ℕ :=
  let n := Classical.choose (unifiedTightSolution_exists_handed_step dep la c hk p la b)
  let st := senderAt dep la c kn (unifiedWorld dep p) (n+1)
  gridFloorIdx (max 1 kn.latGrid) kn.maxLat (assocGet st.levels r 0)

/-- Collect blocks with the same sender deadline, whether or not the
receiver ultimately requested them. No receiver decision enters the table. -/
def pricedTable [population : WorldPrior ℝ] [TimingSupport population] (B : Finset ℕ) (j : ℕ) : AlgSpeakerStats ℝ :=
  let w := unifiedWorld dep p
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c kn
  let blocks := B.filter fun b => handoverBin dep la c hk p r b = j
  blocks.toList.foldl (fun s b => physicalBlock cfg tp r (w.source.capture (b * cfg.capBlock))
    (blockReceipt dep la c kn w r b) s) (AlgSpeakerStats.empty kn.latGrid)

/-- Sum of physical histogram counts at the actual prices, including
all switches, prior to deducting unused capacity. -/
theorem senderLate_eq_badBlocks [population : WorldPrior ℝ] [TimingSupport population] (B : Finset ℕ) :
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
theorem demandMaximum_histogram [population : WorldPrior ℝ] [TimingSupport population] (B I : Finset ℕ) :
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

section CommitmentCoverage
variable [DecidableEq H] [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (p : UnifiedSpace H R)

def assignedBlocks [population : WorldPrior ℝ] [TimingSupport population] (kn : TightKnobs ℝ) (lo hi N n : ℕ) : List ℕ :=
  let w := unifiedWorld dep p
  let s := senderAt dep la c kn w
  let a := commitmentRange dep la c kn w lo hi N n
  if committed (s n) (s (n+1)) then List.range' a.1 (a.2-a.1) else []

def commandGrid [population : WorldPrior ℝ] [TimingSupport population] (kn : TightKnobs ℝ) (n : ℕ) (r : Fin R) : ℝ :=
  storedGrid (tightParamsOfDeployment dep la c kn) (senderAt dep la c kn (unifiedWorld dep p) (n+1)) r

/-- A handover can lie outside a source interval or have a different
price. Pay separately only when the block was late and no commitment covers
that same block at the same price. -/
def outsideCommitments [population : WorldPrior ℝ] [TimingSupport population] (B : Finset ℕ) (lo hi N : ℕ) (r : Fin R) : ℕ :=
  ∑ b ∈ B, if ∃ n ∈ range N, b ∈ assignedBlocks dep la c p kn lo hi N n ∧
    handoverPrice dep la c hk p r B b = some (commandGrid dep la c p kn n r) then 0
    else (senderLate (handoverPrice dep la c hk p r B) (receiptReady dep la c kn p r) b).toNat

private theorem count_assigned (B : Finset ℕ) (l : List ℕ) (h : l.Nodup) (f : ℕ → ℕ) :
    (∑ b ∈ B, if b ∈ l then f b else 0) ≤ (l.map f).sum := by
  rw [← sum_filter, ← List.sum_toFinset _ h]
  exact sum_le_sum_of_subset (fun b hb => List.mem_toFinset.mpr (mem_filter.mp hb).2)

private theorem handoverLate_covered [population : WorldPrior ℝ] [TimingSupport population] (B : Finset ℕ) (lo hi N : ℕ) (r : Fin R) :
    let price := handoverPrice dep la c hk p r B
    let ok := receiptReady dep la c kn p r
    (∑ b ∈ B, (senderLate price ok b).toNat) ≤
      (∑ n ∈ range N, ((assignedBlocks dep la c p kn lo hi N n).map fun b =>
        (!(ok b (commandGrid dep la c p kn n r))).toNat).sum) +
      outsideCommitments dep la c hk p B lo hi N r := by
  intro price ok
  let blocks := assignedBlocks dep la c p kn lo hi N
  let level := fun n => commandGrid dep la c p kn n r
  let term := fun b n => if b ∈ blocks n then (!(ok b (level n))).toNat else 0
  refine le_trans (b := (∑ b ∈ B, ∑ n ∈ range N, term b n) +
    outsideCommitments dep la c hk p B lo hi N r) ?_ ?_
  · unfold outsideCommitments
    rw [← sum_add_distrib]
    refine sum_le_sum fun b _ => ?_
    split
    next h =>
      obtain ⟨n, hn, hb, he⟩ := h
      rw [add_zero]
      refine le_trans ?_ (single_le_sum (f := term b) (fun _ _ => Nat.zero_le _) hn)
      change price b = some (level n) at he
      unfold senderLate term
      rw [he, Option.any_some, ite_eq_left hb]
    · exact Nat.le_add_left _ _
  · rw [sum_comm]
    refine Nat.add_le_add_right (sum_le_sum fun n _ => count_assigned B (blocks n) ?_ _) _
    unfold blocks assignedBlocks
    dsimp only
    split
    · exact List.nodup_range'
    · exact List.nodup_nil

private theorem handoverLate_sum [population : WorldPrior ℝ] [TimingSupport population] (B : Finset ℕ) (lo hi N : ℕ) :
    (∑ r, ∑ b ∈ B, (senderLate (handoverPrice dep la c hk p r B)
      (receiptReady dep la c kn p r) b).toNat) ≤
      (∑ n ∈ range N, commitmentLateCount dep la c kn (unifiedWorld dep p) lo hi N n) +
      ∑ r, outsideCommitments dep la c hk p B lo hi N r := by
  refine (sum_le_sum (s := univ) fun r _ => handoverLate_covered dep la c hk p B lo hi N r).trans_eq ?_
  rw [sum_add_distrib, sum_comm]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  dsimp only [assignedBlocks, commitmentLateCount]
  split
  · rfl
  · simp

end CommitmentCoverage

section RequestAdjustment

/-- The signed change when charging one block of capacity for each late
block. A partially requested block returns every unfilled frame. -/
def requestAdjustment (B I : Finset ℕ) (size : ℕ) (price : ℕ → Option ℝ)
    (ready : ℕ → ℝ → Bool) (q : ℕ → Option (Requests ℝ)) (s : ℕ → Service)
    (other : ℕ → ℕ) : ℝ :=
  (∑ b ∈ B, if senderLate price ready b then (endpointUses I q b : ℝ) - size else 0) +
    (∑ k ∈ I, ((correction price ready (q k) (s k).grid).isSome.toNat : ℝ)) +
    (∑ k ∈ I, ((s k).early : ℝ)) + (∑ k ∈ I, (other k : ℝ)) -
    ((∑ k ∈ I, (saved price ready (q k) (s k).grid : ℝ)) + ∑ k ∈ I, ((s k).slack : ℝ))

private theorem requestAdjustment_eq (B I : Finset ℕ) (size : ℕ) (price : ℕ → Option ℝ)
    (ready : ℕ → ℝ → Bool) (q : ℕ → Option (Requests ℝ)) (s : ℕ → Service)
    (other : ℕ → ℕ) (support : ∀ b, b ∉ B → price b = none) :
    ((∑ k ∈ I, ((s k).upper + other k) : ℕ) : ℝ) =
      (size : ℝ) * ((∑ b ∈ B, (senderLate price ready b).toNat : ℕ) : ℝ) +
      requestAdjustment B I size price ready q s other := by
  have h := sum_congr (s₁ := I) rfl fun k _ => split_grid price ready (q k) (s k).grid
  rw [sum_add_distrib, sum_add_distrib, sum_endpoint B I price ready q support] at h
  have hs (x : Service) : x.upper + x.slack = (!x.grid).toNat + x.early := by
    rcases x with ⟨_|_, _|_, _⟩ <;> rfl
  have ha := sum_congr (s₁ := I) rfl fun k _ => hs (s k)
  rw [sum_add_distrib, sum_add_distrib] at ha
  have hx := congrArg (Nat.cast : ℕ → ℝ) h
  have hy := congrArg (Nat.cast : ℕ → ℝ) ha
  have he : (∑ b ∈ B, if senderLate price ready b then (endpointUses I q b : ℝ) - size else 0) =
      ((∑ b ∈ B, if senderLate price ready b then endpointUses I q b else 0 : ℕ) : ℝ) -
      size * ((∑ b ∈ B, (senderLate price ready b).toNat : ℕ) : ℝ) := by
    rw [Nat.cast_sum, Nat.cast_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    cases senderLate price ready b <;> simp
  unfold requestAdjustment
  rw [he, sum_add_distrib]
  simp only [Nat.cast_add, Nat.cast_sum] at hx hy ⊢
  linarith only [hx, hy]

end RequestAdjustment

section PlaybackAllowance

variable [DecidableEq H] [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (p : UnifiedSpace H R)

/-- Convert the weighted sender bound to speaker-blocks before applying
the block size. The zero-price case retains the physical count. -/
def commitmentBlockLimit [population : WorldPrior ℝ] [TimingSupport population] (kn : TightKnobs ℝ) (lo hi N : ℕ)
    (charge : CommitmentCharge → ℝ := CommitmentCharge.actual) : ℝ :=
  let w := unifiedWorld dep p
  let pen := gridPenalty (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn)
  lateBlockLimit pen ((hi-lo)*R)
    (∑ n ∈ range N, charge (commitmentMenu dep la c kn w lo hi N n))
    (∑ n ∈ range N, commitmentLateCount dep la c kn w lo hi N n)

omit [Fintype H] in
include hk in
/-- The local decision comparison, including its signed corrections,
recovers the physical count before handover and request adjustments.
Empty windows and zero weights do not require dividing by a price. -/
theorem commitmentBlockLimit_eq [population : WorldPrior ℝ] [TimingSupport population] (lo hi N : ℕ) :
    let w := unifiedWorld dep p
    ((∑ n ∈ range N, commitmentLateCount dep la c kn w lo hi N n : ℕ) : ℝ)
      = commitmentBlockLimit dep la c p kn lo hi N := by
  intro w
  dsimp only [commitmentBlockLimit, lateBlockLimit]
  split
  · rfl
  split
  next h =>
    refine (eq_div_iff (ne_of_gt (of_decide_eq_true h))).mpr ?_
    rw [mul_comm, Nat.cast_sum, mul_sum]
    exact sum_congr rfl fun n _ => (commitmentMenu_spec dep la c kn w hk lo hi N n).1
  · rfl

omit [Fintype H] in
include hk in
theorem commitmentBlockLimit_joint [population : WorldPrior ℝ] [TimingSupport population] (lo hi N : ℕ) :
    let limit (f : CommitmentCharge → ℝ) := commitmentBlockLimit dep la c p kn lo hi N f
    limit CommitmentCharge.actual ≤ limit CommitmentCharge.joint ∧
    limit CommitmentCharge.joint ≤ limit CommitmentCharge.waiting := by
  intro limit
  let a := commitmentMenu dep la c kn (unifiedWorld dep p) lo hi N
  have mono (f g : CommitmentCharge → ℝ) (h : ∀ n, f (a n) ≤ g (a n)) :
      limit f ≤ limit g := by
    dsimp only [limit, commitmentBlockLimit, lateBlockLimit]
    split
    · exact le_rfl
    split
    next hp =>
      exact div_le_div_of_nonneg_right (sum_le_sum fun n _ => h n)
        (le_of_lt (of_decide_eq_true hp))
    · exact le_rfl
  have h := commitmentMenu_joint dep la c kn (unifiedWorld dep p) hk lo hi N
  exact ⟨mono _ _ (fun n => (h n).1), mono _ _ (fun n => (h n).2)⟩

omit [Fintype H] in
include hk in
theorem commitmentBlockLimit_le_waiting [population : WorldPrior ℝ] [TimingSupport population] (lo hi N : ℕ) :
    commitmentBlockLimit dep la c p kn lo hi N ≤
      commitmentBlockLimit dep la c p kn lo hi N CommitmentCharge.waiting := by
  obtain ⟨h₁,h₂⟩ := commitmentBlockLimit_joint dep la c hk p lo hi N
  exact h₁.trans h₂

def speakerAdjustment [population : WorldPrior ℝ] [TimingSupport population] (r : Fin R) (B I : Finset ℕ) : ℝ :=
  requestAdjustment B I (AlgConfig.ofDeployment dep).capBlock (handoverPrice dep la c hk p r B)
    (receiptReady dep la c kn p r) (outputRequests dep la c hk p r)
    (scheduledService dep la c hk p r) (nonDeliveryCharge dep la c hk p r)

theorem scheduled_sum [population : WorldPrior ℝ] [TimingSupport population] (r : Fin R) (B I : Finset ℕ) :
    ((∑ k ∈ I, scheduledMaximum dep la c hk p r k : ℕ) : ℝ) =
      ((AlgConfig.ofDeployment dep).capBlock : ℝ) * ((∑ b ∈ B,
        (senderLate (handoverPrice dep la c hk p r B) (receiptReady dep la c kn p r) b).toNat : ℕ) : ℝ) +
      speakerAdjustment dep la c hk p r B I := by
  refine Eq.trans ?_ (requestAdjustment_eq B I _ _ _ _ _ _ (fun b hb => by simp [handoverPrice,hb]))
  refine congrArg Nat.cast (sum_congr rfl fun k _ => ?_)
  dsimp only [scheduledMaximum, nonDeliveryCharge, Service.upper]
  rw [← add_assoc, add_comm _ (_ - _)]

/-- Total frames across speakers. Charge one block per priced late
speaker-block, add uncovered late handovers, and restore the actual
number of requests with the signed adjustment. -/
def commitmentFrameLimit [population : WorldPrior ℝ] [TimingSupport population] (B : Finset ℕ) (I : Fin R → Finset ℕ)
    (lo hi N : ℕ) (charge : CommitmentCharge → ℝ := CommitmentCharge.actual) : ℝ :=
  ((AlgConfig.ofDeployment dep).capBlock : ℝ) *
    (commitmentBlockLimit dep la c p kn lo hi N charge +
      ((∑ r, outsideCommitments dep la c hk p B lo hi N r : ℕ) : ℝ)) +
    ∑ r, speakerAdjustment dep la c hk p r B (I r)

theorem scheduled_le_commitment [population : WorldPrior ℝ] [TimingSupport population] (B : Finset ℕ) (I : Fin R → Finset ℕ)
    (lo hi N : ℕ) :
    ((∑ r, ∑ k ∈ I r, scheduledMaximum dep la c hk p r k : ℕ) : ℝ) ≤
      commitmentFrameLimit dep la c hk p B I lo hi N := by
  rw [Nat.cast_sum]
  simp_rw [fun r => scheduled_sum dep la c hk p r B (I r)]
  rw [sum_add_distrib, ← mul_sum, ← Nat.cast_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) le_rfl
  have h := Nat.cast_le (α := ℝ) |>.mpr (handoverLate_sum dep la c hk p B lo hi N)
  rw [Nat.cast_add, commitmentBlockLimit_eq dep la c hk p lo hi N] at h
  exact h

end PlaybackAllowance

section Prior
variable [DecidableEq H] [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

def demandRate [population : WorldPrior ℝ] [TimingSupport population] : ℝ≥0∞ :=
  longRun fun T => ∫⁻ p : UnifiedSpace H R,
    (R : ℝ≥0∞)⁻¹ * ∑ r, (demandMaximum dep la c hk p r (handoversBefore dep p T)
      (range (Nat.find (unifiedWorld_output_exists dep p T r))) : ℝ≥0∞) ∂unifiedMeasure

/-- Unconditional missed samples per speaker per second. Every term is
evaluated on the same networked trace. In particular, the excess and
the correction terms still depend on the controller's request history. -/
theorem unifiedTightSolution_longRun_missed_demand [population : WorldPrior ℝ] [TimingSupport population] :
    tightOutputRate dep la c kn (fun _ _ f k => missedAt f k) ≤ demandRate dep la c hk := by
  refine (unifiedTightSolution_longRun_missed_scheduled dep la c hk).trans ?_
  unfold inputRate demandRate longRun
  refine limsup_le_limsup (Eventually.of_forall fun T =>
    ENNReal.div_le_div_right (lintegral_mono fun p => ?_) _)
  rw [World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep p T)]
  refine mul_le_mul_right (sum_le_sum fun r _ => ?_) _
  rw [← Nat.cast_sum, demandMaximum_eq]
  exact Nat.cast_le.mpr (Nat.le_add_right _ _)

/-- Keep delivery charges and signed request corrections together on each path. -/
def commitmentOutputs [population : WorldPrior ℝ] [TimingSupport population] (T : Time) (p : UnifiedSpace H R) (lo hi N : ℕ)
    (charge : CommitmentCharge → ℝ := CommitmentCharge.actual) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ENNReal.ofReal (commitmentFrameLimit dep la c hk p (handoversBefore dep p T)
    (fun r => range (Nat.find (unifiedWorld_output_exists dep p T r))) lo hi N charge)

theorem commitmentOutputs_joint [population : WorldPrior ℝ] [TimingSupport population] (T : Time) (p : UnifiedSpace H R) (lo hi N : ℕ) :
    let out (f : CommitmentCharge → ℝ) := commitmentOutputs dep la c hk T p lo hi N f
    out CommitmentCharge.actual ≤ out CommitmentCharge.joint ∧
    out CommitmentCharge.joint ≤ out CommitmentCharge.waiting := by
  intro out
  let limit (f : CommitmentCharge → ℝ) := commitmentBlockLimit dep la c p kn lo hi N f
  have mono (f g : CommitmentCharge → ℝ) (h : limit f ≤ limit g) : out f ≤ out g := by
    unfold out commitmentOutputs commitmentFrameLimit
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add h le_rfl) (Nat.cast_nonneg _)) le_rfl
  obtain ⟨h₁,h₂⟩ := commitmentBlockLimit_joint dep la c hk p lo hi N
  exact ⟨mono _ _ h₁,mono _ _ h₂⟩

theorem commitmentOutputs_le_waiting [population : WorldPrior ℝ] [TimingSupport population] (T : Time) (p : UnifiedSpace H R) (lo hi N : ℕ) :
    commitmentOutputs dep la c hk T p lo hi N ≤
      commitmentOutputs dep la c hk T p lo hi N CommitmentCharge.waiting := by
  obtain ⟨h₁,h₂⟩ := commitmentOutputs_joint dep la c hk T p lo hi N
  exact h₁.trans h₂

theorem scheduled_le_commitmentOutputs [population : WorldPrior ℝ] [TimingSupport population] (T : Time) (p : UnifiedSpace H R) (lo hi N : ℕ) :
    (unifiedWorld dep p).accruedOutputs (fun r k => scheduledMaximum dep la c hk p r k) T ≤
      commitmentOutputs dep la c hk T p lo hi N := by
  unfold commitmentOutputs
  rw [World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep p T)]
  refine mul_le_mul_right ?_ _
  have h := scheduled_le_commitment dep la c hk p (handoversBefore dep p T)
    (fun r => range (Nat.find (unifiedWorld_output_exists dep p T r)))
    lo hi N
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal h)
  rw [ENNReal.ofReal_natCast]
  simp only [Nat.cast_sum, le_refl]

/-- Average the sender's priced delivery terms and the signed request
corrections together, before taking the long-run limit. Source bounds
and the event horizon may depend on the full trajectory. -/
def commitmentPlaybackRate [population : WorldPrior ℝ] [TimingSupport population] (lo hi N : Time → UnifiedSpace H R → ℕ) : ℝ≥0∞ :=
  longRun fun T => ∫⁻ p, commitmentOutputs dep la c hk T p
    (lo T p) (hi T p) (N T p) ∂unifiedMeasure

/-- Full-prior missed playback for the networked controller. No coverage,
delivery or no-eviction hypothesis is required. The right side still
contains trajectory-dependent ranking and restriction losses, actual
request counts and the other causes of missed playback. -/
theorem unifiedTightSolution_longRun_missed_commitments [population : WorldPrior ℝ] [TimingSupport population] (lo hi N : Time → UnifiedSpace H R → ℕ) :
    tightOutputRate dep la c kn (fun _ _ f k => missedAt f k) ≤
      commitmentPlaybackRate dep la c hk lo hi N := by
  refine (unifiedTightSolution_longRun_missed_scheduled dep la c hk).trans ?_
  unfold inputRate commitmentPlaybackRate longRun
  refine limsup_le_limsup (Eventually.of_forall fun T =>
    ENNReal.div_le_div_right (lintegral_mono fun p => ?_) _)
  exact scheduled_le_commitmentOutputs dep la c hk T p (lo T p) (hi T p) (N T p)

end Prior

end Unisono.Solutions.Tight
