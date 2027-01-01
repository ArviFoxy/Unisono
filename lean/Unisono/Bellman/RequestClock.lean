-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Supply
public import Unisono.Bellman.ClockBand
import Unisono.Solutions.Adaptive.CodedRunMessages

/-!
# How long one timely clock update protects playback requests

The receiver can reject an admissible refresh when its current reference
is recent enough in sender seconds. Use the generation and receipt times
of that reference, then follow the receiver's actual local receipt clock.
This covers reordering and epoch changes without assuming a bound on the
delay of intervening packets.
-/
@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.RequestBuffer

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive (sendsAt numberAt message_arrives arrival_step codedSendOf)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Supply Supply.Deadline
open scoped Classical

set_option linter.concreteInstances false
variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ] [TimingSupport pop]
  [DecidableEq H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (p : UnifiedSpace H R)

local notation "W" => unifiedWorld dep p
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "S" => unifiedTightSolution dep la c kn
local notation "clk" h:max => Clock.read (World.clock (W) h)
local notation "rs" => Clock.read (World.clock (W) dep.sender)
local notation "E" => Real.exp maxClockLogRate
local notation "ev" => CodedSolution.eventTime (S) (W) la
local notation "st" => CodedSolution.states (S) (W) la

section Updates

private abbrev Record (R : ℕ) := Option (AlgSyncInfo R ℝ) × ℝ

private def record (s : AlgState H R ℝ) : Record R := (s.sync,s.syncRxTime)

private def moves (old new : Record R) (now upper : ℝ) : Prop :=
  new = old ∨ ∃ i, new = (some i, now) ∧ i.refTime ≤ upper ∧
    (i.ready ∨ ∃ j, old.1 = some j ∧ j.ready = false)

omit pop [DecidableEq H] in
private theorem apply_moves (now upper : ℝ) (s : AlgState H R ℝ)
    (i : AlgSyncInfo R ℝ) (hi : i.refTime ≤ upper) :
    moves (record s) (record (applySync kn now s i)) now upper := by
  unfold record applySync
  dsimp only
  split_ifs with ha
  · refine .inr ⟨i,rfl,hi,?_⟩
    cases he : s.sync with
    | none =>
      rw [he] at ha
      exact .inl ha
    | some j =>
      by_cases hr : j.ready = true
      · rw [he] at ha
        simp only [hr,Bool.not_true,Bool.false_or,Bool.and_eq_true] at ha
        exact .inl ha.1
      exact .inr ⟨j,rfl,Bool.eq_false_iff.mpr hr⟩
  exact .inl rfl

omit pop [DecidableEq H] in
/-- Even when the update is declined the stored sender timestamp
is within one update period, or ahead of the incoming timestamp. -/
private theorem apply_ready (now : ℝ) (s : AlgState H R ℝ)
    (i : AlgSyncInfo R ℝ) (hi : i.ready) :
    let new := record (applySync kn now s i)
    new = (some i,now) ∨
      ∃ j, new = record s ∧ s.sync = some j ∧ j.ready ∧ i.refTime ≤ j.refTime + kn.syncUpdatePeriod := by
  unfold record applySync
  dsimp only
  split_ifs with ha
  · exact .inl rfl
  cases he : s.sync with
  | none => simp only [he,hi,not_true_eq_false] at ha
  | some j =>
    rw [he] at ha
    refine .inr ⟨j,rfl,rfl,?_,?_⟩
    · cases hr : j.ready
      · simp only [hr,Bool.not_false,Bool.true_or,not_true_eq_false] at ha
      · rfl
    · by_contra! hu
      have hle : AlgScalar.le (sAdd j.refTime kn.syncUpdatePeriod) i.refTime = true :=
        decide_eq_true hu.le
      simp only [hi,hle,Bool.or_true,Bool.true_and,not_true_eq_false] at ha

variable (h : H)
local notation "rx" => tightHostStateAt dep la c kn (W) la h
local notation "rh" => Clock.read (World.clock (W) h)
local notation "recAt" n:max => record (rx n)

private theorem received_moves {n : ℕ} {m} (hm : m ∈ (st n).inFlight)
    (hr : m.destination ≠ dep.sender) (s : AlgState H R ℝ) (br : List ℕ) (stamp : ℝ) :
    let now := (clk m.destination) m.arrival
    moves (record s) (record (stepHost cfg tp m.destination s
      ⟨now,.received m.origin m.contents.1 br stamp⟩).1) now (rs m.arrival) := by
  have upper {time : ℝ} (ht : ProbeBand.forwardTime m.contents.1 = some time)
      (ho : (∀ i, m.contents.1 = .sync i → m.origin = dep.sender) → m.origin = dep.sender) :
      time ≤ rs m.arrival := by
    obtain ⟨t,ht,ha,he,hs⟩ := ProbeBand.inFlight_forwardTime dep la c p hm ht
    have hle := (le_add_of_nonneg_right (ProbeBand.oneWay_nonneg p _ _)).trans (ht.trans ha)
    rw [ho hs] at he
    exact he.symm.trans_le (((W).clock dep.sender).strictMono.monotone hle)
  intro now
  have hr' : m.destination ≠ (cfg).sender := hr
  cases he : m.contents.1 with
  | sync i =>
    have hu : i.refTime ≤ rs m.arrival := upper (by rw [he]; rfl) (fun hs => hs i he)
    simp only [stepHost,stepReceived,hr',↓reduceIte]
    exact apply_moves (kn := kn) now _ s i hu
  | audio seq first cap tgt fr i =>
    by_cases ho : m.origin = (cfg).sender
    · have hu : i.refTime ≤ rs m.arrival := upper (by rw [he]; rfl) (fun _ => ho)
      simp only [stepHost,stepReceived,hr',ho,ne_eq,not_true_eq_false,decide_false,
        Bool.or_self,Bool.false_eq_true,↓reduceIte]
      exact apply_moves (kn := kn) now _ s i hu
    · simp only [stepHost,stepReceived,hr',ho,ne_eq,not_false_eq_true,decide_true,
        Bool.or_true,↓reduceIte]
      exact .inl rfl
  | ping | pong =>
    simp only [stepHost,stepReceived,hr',↓reduceIte]
    split <;> exact .inl rfl
  | feedback =>
    simp only [stepHost,stepReceived,hr',↓reduceIte]
    exact .inl rfl

private theorem step_moves (hr : h ≠ dep.sender) (n : ℕ) :
    moves (recAt n) (recAt (n+1)) (rh (ev n)) (rs (ev n)) := by
  let a := st n
  have skip (other : H) (t : Time) (obs) (z : CodedState H R (AlgMsg H R ℝ))
      (hv : z.views = a.views)
      (he : h = other → record (stepHost cfg tp other (rx n)
        ⟨(clk other) t,toAlgObs obs⟩).1 = recAt n) :
      record (runTightHost cfg tp h (((z.handle (S) (W) la other t obs).views h).map toAlgEvent)) =
        recAt n := by
    rw [tightHostStateAt_handle_eq dep la c kn (W) la n other h t obs z hv]
    split
    · next hh => subst other; exact he rfl
    · rfl
  unfold tightHostStateAt
  rw [CodedSolution.states, CodedState.step]
  cases he : earliest (a.toState.key (W)) a.toState.due with
  | none => exact .inl rfl
  | some e =>
    cases e with
    | handed => exact .inl (skip _ _ _ a rfl (fun _ => rfl))
    | asked => exact .inl (skip _ _ _ a rfl (fun _ => rfl))
    | timer i =>
      dsimp only
      split
      · apply Or.inl
        apply skip _ _ _ {a with timers := a.timers.eraseIdx i} rfl
        intro _
        simp only [toAlgObs,stepHost,stepTimer]
        split <;> rfl
      exact .inl rfl
    | arrival i =>
      dsimp only
      cases hm : a.inFlight[i]? with
      | none => exact .inl rfl
      | some m =>
        rw [tightHostStateAt_handle_eq dep la c kn (W) la n _ h _ _
          {a with inFlight := a.inFlight.eraseIdx i} rfl]
        split
        · next hd =>
          subst h
          rw [(arrival_step (S) (W) la he hm).1]
          exact received_moves dep la c p (n := n) (List.mem_of_getElem? hm) hr _ _ _
        · exact .inl rfl

/-- The receipt timestamp belongs to a genuine message from the
sender. The only property needed of its route is nonnegative delay. -/
private theorem record_time (hr : h ≠ dep.sender) (n : ℕ) {i : AlgSyncInfo R ℝ}
    (hi : (recAt n).1 = some i) :
    i.ready ∧ ∃ u ≤ ev n, (recAt n).2 = rh u ∧ i.refTime ≤ rs u := by
  induction n generalizing i with
  | zero => cases hi
  | succ n ih =>
    have ht := (S).eventTime_mono (W) la (Nat.le_succ n)
    rcases step_moves dep la c p h hr n with he | ⟨j,he,hu,ha⟩
    · rw [he] at hi ⊢
      obtain ⟨hr,u,ht',hx,hy⟩ := ih hi
      exact ⟨hr,u,ht'.trans ht,hx,hy⟩
    rw [he] at hi ⊢
    obtain rfl := Option.some.inj (show some j = some i from hi)
    refine ⟨?_,ev n,ht,rfl,hu⟩
    rcases ha with ha | ⟨prev,hp,hf⟩
    · exact ha
    exact (Bool.false_ne_true (hf.symm.trans (ih hp).1)).elim

/-- Any clock reference available to a remote receiver was issued no
later than the event at which the receiver uses it. -/
theorem reference_le (hr : h ≠ dep.sender) (n : ℕ) {i : AlgSyncInfo R ℝ}
    (hi : (tightHostStateAt dep la c kn (W) la h n).sync = some i) :
    i.refTime ≤ rs (ev n) := by
  obtain ⟨_,u,ht,_,hu⟩ := record_time dep la c p h hr n (i := i) hi
  exact hu.trans (((W).clock dep.sender).strictMono.monotone ht)

private theorem persists (hr : h ≠ dep.sender) {n m : ℕ} (hn : n ≤ m)
    {i : AlgSyncInfo R ℝ} (hi : (recAt n).1 = some i) :
    (∃ j, (recAt m).1 = some j) ∧ (recAt n).2 ≤ (recAt m).2 := by
  induction m, hn using Nat.le_induction with
  | base => exact ⟨⟨i,hi⟩,le_rfl⟩
  | succ m _ ih =>
    rcases step_moves dep la c p h hr m with he | ⟨j,he,_,_⟩
    · rw [he]
      exact ih
    obtain ⟨⟨k,hk⟩,hle⟩ := ih
    obtain ⟨_,u,ht,hu,_⟩ := record_time dep la c p h hr m hk
    rw [he]
    exact ⟨⟨j,rfl⟩,hle.trans (hu.trans_le (((W).clock h).strictMono.monotone ht))⟩

include hk in
/-- After a ready arrival at time v sent at time s, the receipt clock
at every subsequent request is at least that at s minus the maximum
true duration of one sender update period. -/
private theorem receipt_lower (hr : h ≠ dep.sender) {n m : ℕ} (hn : n < m)
    {s : Time} (hs : s ≤ ev n) (i : AlgSyncInfo R ℝ) (hi : i.ready) (ht : rs s = i.refTime)
    (he : recAt (n+1) = record (applySync kn (rh (ev n)) (rx n) i)) :
    ∃ j u, (recAt m).1 = some j ∧ s - u ≤ E * kn.syncUpdatePeriod ∧ rh u ≤ (recAt m).2 := by
  rcases apply_ready (kn := kn) (rh (ev n)) (rx n) i hi with ha | ⟨j,hj,hprev,_,hup⟩
  · rw [ha] at he
    obtain ⟨⟨j,hj⟩,hl⟩ := persists dep la c p h hr (Nat.succ_le_of_lt hn)
      (i := i) (by rw [he])
    rw [he] at hl
    exact ⟨j,ev n,hj,(sub_nonpos.mpr hs).trans
      (mul_nonneg (Real.exp_pos _).le hk.syncUpdatePeriod_pos.le),hl⟩
  obtain ⟨_,u,_,hu,hprev'⟩ := record_time dep la c p h hr n (i := j) hprev
  obtain ⟨⟨k,hk'⟩,hl⟩ := persists dep la c p h hr hn.le (i := j) hprev
  exact ⟨k,u,hk',unifiedWorld_clock_sub_le_inv dep p dep.sender hk.syncUpdatePeriod_pos.le
    (by linarith only [ht,hprev',hup]),hu.symm.trans_le hl⟩

include hk in
private theorem fresh_after (hr : h ≠ dep.sender) {n m : ℕ} (hn : n < m)
    {s : Time} (hs : s ≤ ev n) (i : AlgSyncInfo R ℝ) (hi : i.ready) (ht : rs s = i.refTime)
    (he : recAt (n+1) = record (applySync kn (rh (ev n)) (rx n) i))
    (hw : E * (ev m - s + E * kn.syncUpdatePeriod) ≤ kn.syncWin) :
    syncIsFresh cfg kn h (rx m) (rh (ev m)) = true := by
  obtain ⟨j,u,hj,hu,hx⟩ := receipt_lower dep la c hk p h hr hn hs i hi ht he
  obtain ⟨hj',v,hv,hrx,_⟩ := record_time dep la c p h hr m hj
  have hle := ((W).clock h).strictMono.monotone hv
  have hms := hs.trans ((S).eventTime_mono (W) la hn.le)
  have hdt := unifiedWorld_clock_sub_le_of_time_le dep p h
    (add_nonneg (sub_nonneg.mpr hms) (mul_nonneg (Real.exp_pos _).le hk.syncUpdatePeriod_pos.le))
    (show ev m - u ≤ ev m - s + E * kn.syncUpdatePeriod by linarith only [hu])
  change (rx m).sync = some j at hj
  unfold syncIsFresh
  rw [ite_eq_right (show h ≠ (cfg).sender from hr),hj]
  simp only [Bool.and_eq_true]
  exact ⟨⟨hj',decide_eq_true (hrx.trans_le hle)⟩,
    decide_eq_true ((sub_le_sub_left hx _).trans (hdt.trans hw))⟩

end Updates

section Header
variable [Fintype H] (r : Fin R)
local notation "host" => dep.host r
local notation "hand" b:max => CaptureDevice.handed (World.source (W)) b
local notation "sender" b:max => senderAt dep la c kn (W) (handoverStep dep la c hk p b + 1)

/-- Admission at the actual handover, after any commitment made in
that event. These are exactly the fields that the sender puts on the wire. -/
def header (b : ℕ) :=
  syncInfoFor (tp) (sender b) host (rs (hand b))

private theorem batch_header {b : ℕ} {msg : AlgMsg H R ℝ} {sym}
    (hm : (host,msg,sym) ∈ handoverBatch dep la c hk p b) :
    ∃ seq first cap tgt fr, msg = .audio seq first cap tgt fr (header dep la c hk p r b) := by
  let n := handoverStep dep la c hk p b
  let x := senderAt dep la c kn (W) n
  let frames := ((W).source.brings b).map fun m => (m,(W).target m)
  let now := rs (hand b)
  have hnext : sender b = (stepHost cfg tp dep.sender x
      ⟨now,.handed frames ((W).source.reported b)⟩).1 := by
    unfold senderAt tightHostStateAt
    rw [handover_views dep la c hk p b,List.map_append,List.map_singleton]
    exact runTightHost_concat _ _ _ _ _
  unfold handoverBatch at hm
  rcases stepHost_handed_sends cfg tp _ _ _ _ _ hm with ⟨_,_,_,_,ha⟩ | ⟨_,hc⟩
  · simp only [stepHanded,List.mem_flatMap] at ha
    obtain ⟨d,_,hd⟩ := ha
    split at hd
    · cases hd
    obtain ⟨fr,g,i,he⟩ := capturePacket hd
    have hd' : host = d := congrArg Prod.fst he
    subst d
    have hmsg := congrArg (fun z => z.2.1) he
    dsimp only at hmsg
    rw [hmsg]
    unfold header
    rw [hnext]
    exact ⟨_,_,_,_,fr,rfl⟩
  · cases hc

private theorem header_time (b : ℕ) : rs (hand b) = (header dep la c hk p r b).refTime := by
  unfold header syncInfoFor
  dsimp only
  split <;> rfl

private theorem original_send {b q : ℕ} (hq : originalIndex dep la c hk p r b = some q) :
    let n := handoverStep dep la c hk p b
    ∃ l cs seq first cap tgt fr, (sendsAt (S) (W) la n dep.sender)[l]? =
      some (host,.audio seq first cap tgt fr (header dep la c hk p r b),cs) ∧
      numberAt (S) (W) la dep.sender host n l = q := by
  intro n
  let k := DerivedParams.fecKPos (tp)
  let f := codedSendOf k (cfg).capBlock
  unfold originalIndex at hq
  obtain ⟨l,msg,hs,hn⟩ := systematicIndex_spec _ _ _ _ f hq
  obtain ⟨_,_,he⟩ := handover_facts dep la c hk p b
  have hm : ∃ sym, (host,msg,sym) ∈ handoverBatch dep la c hk p b := by
    obtain ⟨⟨d,x,o⟩,hmem,hx⟩ := List.mem_map.mp (List.mem_of_getElem? hs)
    have hdest : d = host := congrArg Prod.fst hx
    have hmsg : x = msg := congrArg (fun z => z.2.1) hx
    subst d x
    exact ⟨o,hmem⟩
  obtain ⟨sym,hm⟩ := hm
  obtain ⟨seq,first,cap,tgt,fr,rfl⟩ := batch_header dep la c hk p r hm
  refine ⟨l,f (some (b / (tp).fecK,b % (tp).fecK)),seq,first,cap,tgt,fr,?_,?_⟩
  · rw [he]
    exact hs
  · rw [numberAt,he]
    exact hn

local notation "rx" => tightHostStateAt dep la c kn (W) la (host)
local notation "rh" => Clock.read (World.clock (W) (host))

omit [Fintype H] in
private theorem received_audio {n q : ℕ} {m} (hr : host ≠ dep.sender)
    (he : earliest ((st n).toState.key (W)) (st n).toState.due = some (.arrival q))
    (hm : (st n).inFlight[q]? = some m) (ho : m.origin = dep.sender) (hd : m.destination = host)
    {seq first cap tgt fr} {i : AlgSyncInfo R ℝ}
    (ha : m.contents.1 = .audio seq first cap tgt fr i) :
    record (rx (n+1)) = record (applySync kn (rh (ev n)) (rx n) i) := by
  obtain ⟨ht,hv,_⟩ := arrival_step (S) (W) la he hm
  unfold tightHostStateAt
  rw [hv,hd,Function.update_self,List.map_append,List.map_singleton,runTightHost_concat,ht]
  have hr' : host ≠ (cfg).sender := hr
  have hh : dep.sender = (cfg).sender := rfl
  simp only [toAlgEvent,toAlgObs,ha,ho,stepHost,stepReceived,hr',hh,ne_eq,
    not_true_eq_false,decide_false,Bool.or_self,Bool.false_eq_true,↓reduceIte]
  rfl

private theorem fresh_of_original (τ : ℝ) {b n : ℕ} (hr : host ≠ dep.sender)
    (ht : originalBy dep la c hk r τ p b)
    (hi : (header dep la c hk p r b).ready)
    (hn : cutoff dep τ p b < ev n)
    (hw : E * (ev n - hand b + E * kn.syncUpdatePeriod) ≤ kn.syncWin) :
    syncIsFresh cfg kn (host) (rx n) (rh (ev n)) = true := by
  obtain ⟨_,_,x,y,hd,hy⟩ := ht
  simp only [originalPath,hr,↓reduceIte] at hd
  cases hq : originalIndex dep la c hk p r b with
  | none => rw [hq] at hd; cases hd
  | some q =>
    rw [hq] at hd
    have hd' := channelPacket_delivered dep p dep.sender (host) (hand b) q hd
    obtain ⟨l,cs,seq,first,cap,tgt,fr,hs,hnum⟩ := original_send dep la c hk p r hq
    have he := (handover_facts dep la c hk p b).1
    rw [← he,← hnum] at hd'
    obtain ⟨a,j,m,hbefore,ha,hm,ht,ho,hdest,hc⟩ := message_arrives (S) (W) la
      (unifiedTightSolution_nonZeno dep la c hk.syncUpdatePeriod_pos p la) hs hd'
    have han : a < n := lt_of_not_ge fun h =>
      (ht.trans_le hy).not_gt (hn.trans_le ((S).eventTime_mono (W) la h))
    have hsa : hand b ≤ ev a := he.symm.trans_le
      ((S).eventTime_mono (W) la ((Nat.le_succ _).trans hbefore))
    refine fresh_after dep la c hk p (host) hr han hsa _ hi (header_time dep la c hk p r b) ?_ hw
    exact received_audio dep la c p r hr ha hm ho hdest (seq := seq) (first := first)
      (cap := cap) (tgt := tgt) (fr := fr) (congrArg Prod.fst hc)

local notation "dev" => World.speaker (W) r
local notation "B" => dep.devBlockSize none
local notation "req" => request dep la c hk p r
local notation "asked" k:max => PlaybackDevice.asked (dev) (PlaybackDevice.blockOf (dev) k)

/-- Freshness as tested at the exact event that issues the command. -/
def fresh (k : ℕ) :=
  syncIsFresh cfg kn (host) (rx (req k)) (rh (asked k))

private theorem request_time (k : ℕ) :
    ev (req k) = asked k := by
  have hq := Classical.choose_spec
    (unifiedTightSolution_exists_asked_step dep la c hk p la r ((dev).blockOf k))
  unfold CodedSolution.eventTime
  rw [show earliest ((st (req k)).toState.key (W)) (st (req k)).toState.due =
    some (.asked r ((dev).blockOf k)) from hq.2]
  rfl

variable (τ : ℝ)
def boundary (b : ℕ) := (W).source.capture ((b+1)*B) + lag cfg r τ
local notation "atB" => boundary dep p r τ

omit pop [DecidableEq H] [Fintype H] in
theorem lag_eq :
    lag cfg r τ = Real.exp (-maxClockLogRate) * ((B : ℝ) / dep.rate) + τ +
      E * (dep.speakerLead r + (cfg).outBlockDur r) := by
  unfold lag supplyDeadline
  rw [capBlock_eq,maxClockLogRateK_eq]
  change (0 : ℝ) + Real.exp (-maxClockLogRate) * ((B : ℝ) / dep.rate) + τ + _ = _
  rw [zero_add]
  rfl

omit [Fintype H] in
theorem cutoff_before {b k : ℕ} (hl : atB b ≤ (dev).out k) :
    cutoff dep τ p b < asked k := by
  have ha := Tight.unifiedWorld_out_sub_asked_le dep p r ((dev).mem_blockOf k)
  have hs : Exposure.Queue.stamp dep p b < (W).source.capture ((b+1)*B) :=
    (W).source.capture_strictMono
      (Nat.sub_lt (Nat.mul_pos (Nat.succ_pos _) (dep.devBlockSize_pos _)) Nat.one_pos)
  rw [boundary,lag_eq] at hl
  rw [cutoff,supplyDeadline,maxClockLogRateK_eq]
  change Exposure.Queue.stamp dep p b + Real.exp (-maxClockLogRate) * ((B : ℝ) / dep.rate) + τ < _
  linarith only [ha,hs,hl]

omit [Fintype H] in
private theorem clock_span {j b k : ℕ} (hj : j ≤ b)
    (hu : (dev).out k < atB (b+1)) (ho : asked k < (dev).out k) :
    E * (asked k - hand j + E * kn.syncUpdatePeriod) ≤ syncAge cfg tp r τ (b-j) := by
  let i := (j+1)*B-1
  let n := (b+1+1)*B
  have hi : 1 ≤ (j+1)*B := Nat.mul_pos (Nat.succ_pos _) (dep.devBlockSize_pos _)
  have he : n = i + ((b-j+1)*B+1) := by
    unfold n
    rw [← Nat.add_assoc i, Nat.add_right_comm i _ 1]
    unfold i
    rw [Nat.sub_add_cancel hi,← Nat.add_mul]
    congr 1
    omega
  have hn : i ≤ n := (Nat.le_add_right _ _).trans_eq he.symm
  have ha := (unifiedWorld_capture_sub_bounds dep p hn).2
  have hd : (n : ℝ) - i = ((b-j+1)*B+1 : ℕ) := by
    rw [he,Nat.cast_add,add_sub_cancel_left]
  rw [hd] at ha
  have ht : (W).source.capture i ≤ hand j := (W).source.handed_after j
  unfold syncAge
  rw [maxClockLogRateK_eq,capBlock_eq]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  change asked k - hand j + E * kn.syncUpdatePeriod ≤
    lag cfg r τ + E * ((((b-j+1)*B+1 : ℕ) : ℝ) / dep.rate + kn.syncUpdatePeriod)
  change (dev).out k < (W).source.capture n + lag cfg r τ at hu
  rw [mul_add]
  linarith only [ho,hu,ha,ht]

/-- A local speaker or a recent admitted original. This predicate uses
only the transmission history and delivery deadlines. It does not
inspect the receiver's estimate, playback or cache. -/
def confirmed (b : ℕ) : Prop := host = dep.sender ∨
  ∃ j ≤ b, originalBy dep la c hk r τ p j ∧ (header dep la c hk p r j).ready ∧
    syncAge cfg tp r τ (b-j) ≤ kn.syncWin

/-- Every open request in the interval passes the actual clock gate
after any of these updates. No assumption on receipts between them. -/
theorem fresh_of_confirmed {b k : ℕ} (hl : atB b ≤ (dev).out k)
    (hu : (dev).out k < atB (b+1)) (ho : asked k < (dev).out k)
    (hc : confirmed dep la c hk p r τ b) : fresh dep la c hk p r k = true := by
  by_cases hr : host = dep.sender
  · unfold fresh syncIsFresh
    rw [ite_eq_left (show host = (cfg).sender from hr)]
  obtain ⟨j,hj,ht,hi,hw⟩ := hc.resolve_left hr
  have hm : atB j ≤ atB b := add_le_add
    ((W).source.capture_strictMono.monotone (Nat.mul_le_mul_right _ (Nat.succ_le_succ hj))) le_rfl
  have h := fresh_of_original dep la c hk p r τ (n := req k) hr ht hi
  rw [request_time dep la c hk p r k] at h
  exact h (cutoff_before dep p r τ (hm.trans hl)) ((clock_span dep la c p r τ hj hu ho).trans hw)

end Header
end Unisono.Solutions.Tight.Bellman.RequestBuffer
