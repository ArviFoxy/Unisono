/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.Algorithm
public import Unisono.Solutions.Adaptive.AlgorithmInvariants
public import Unisono.Solutions.Adaptive.HandoverFrames
public import Unisono.Solutions.Adaptive.AlgorithmPlayoutBridge
public import Unisono.Solutions.Adaptive.DeliveryAgeTail
public import Unisono.Solutions.Adaptive.MomentTailBridgeV3

/-!
# Reference-Age Bridge and Exponential-Tail Moment Bounds for the Adaptive Algorithm

Bridges `HostState.capRef` on `adaptiveCodedSolution` / `adaptiveCodedSolutionOfTold` to the
exponential-tail delivery-age bounds of `DeliveryAgeTail` and `MomentTailBridgeV3`:

* **Section 1:** simultaneous run invariant (`hostStateAt_capRef_invariants`) with exact FEC-group
  coupling `r₀ ≤ M ∧ M / p.fecK = r₀ / p.fecK`, monotonicity (`hostStateAt_capRef_mono`,
  `hostStateAt_rxMax_mono`), delivery-to-`capRef` bounds (`AudioArrivedBefore`,
  `hostStateAt_remote_capRef_ge_of_audioArrivedBefore`,
  `hostStateAt_remote_capRef_ge_of_inOrder_audio`), reference-age bounds
  (`algo_refAge_le_of_delivered*`), and unconditional causality (`algo_sampleLatency_nonneg`,
  `algo_sampleLatency_pos`).
* **Section 2:** closed-form exponential-tail `L¹`/`L²`/`L⁴` bounds, rare-event Cauchy–Schwarz
  (`setIntegral_le_sqrt_mul_prob`, `integral_*_mul_indicator_le_of_expTail`,
  `setLIntegral_ofReal_*_le_of_expTail`), and direct instantiations on `refAgeFrameDomReal` and
  `refAgeDom` (`streaming_refAgeFrameDomReal_moments*`, `streaming_refAgeDom_moments_det`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal NNReal

variable {H : Type} {R : ℕ}

/-! ## Section 1 — Deterministic `capRef` Progress, Reference-Age Bounds, and Causality -/

section CapRefProgress

private theorem capBlock_ofTold_eq (m : Told H R) :
    (ToldConfig.ofTold m).capBlock = m.devBlockSize none := by
  unfold ToldConfig.capBlock ToldConfig.ofTold; exact max_eq_right (m.devBlockSize_pos none)

private theorem foldl_max_ge (l : List ℕ) (init : ℕ) : init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a tl ih => rw [List.foldl_cons]; exact (le_max_left init a).trans (ih (max init a))

private theorem foldl_max_le (l : List ℕ) {init B : ℕ} (hi : init ≤ B) (hl : ∀ x ∈ l, x ≤ B) :
    l.foldl max init ≤ B := by
  induction l generalizing init with
  | nil => exact hi
  | cons a tl ih =>
    rw [List.foldl_cons]
    exact ih (max_le hi (hl a List.mem_cons_self)) fun x hx => hl x (List.mem_cons_of_mem a hx)

private theorem fecGroup_recovered_div_le (k : ℕ+) {bs : ℕ} (hbs : 0 < bs) (g : ℕ)
    (S : Finset ℕ) {j : ℕ} (hj : j ∈ (fecGroup k bs g).recovered S) :
    j / bs ≤ g * (k : ℕ) + ((k : ℕ) - 1) := by
  have hfr : j ∈ (fecGroup k bs g).frames := by
    obtain ⟨i, -, hni⟩ := FecGroup.exists_needs_of_mem_recovered hj
    unfold FecGroup.needs at hni; split_ifs at hni with hlt
    · exact Finset.mem_biUnion.2 ⟨⟨i, hlt⟩, Finset.mem_univ _, hni⟩
    · exact hni
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hfr; simp only [fecGroup, Finset.mem_Ico] at hi
  have hlt := (Nat.div_lt_iff_lt_mul hbs).2 hi.2; have hi_lt := i.isLt; omega

private theorem div_eq_of_le_group_end {k a b : ℕ} (hk : 0 < k) (hle : a ≤ b)
    (hhi : b ≤ (a / k) * k + (k - 1)) : b / k = a / k := by
  have h1 := Nat.div_le_div_right (c := k) hle
  have h2 : b < (a / k + 1) * k := by rw [Nat.add_mul, one_mul]; omega
  have h3 := (Nat.div_lt_iff_lt_mul hk).2 h2; omega

private theorem mem_pushBounded_imp {α : Type} {cap : ℕ} {x y : α} {l : List α}
    (hy : y ∈ pushBounded cap x l) : y = x ∨ y ∈ l := by
  have hm := List.mem_of_mem_drop hy; rw [List.mem_append, List.mem_singleton] at hm; exact hm.symm

private theorem applySync_preserves {K : Type} [LinearOrder K] (st : HostState H R K)
    (info : SyncInfo R K) :
    (applySync st info).capRef = st.capRef ∧ (applySync st info).rxMax = st.rxMax
      ∧ (applySync st info).capCount = st.capCount ∧ (applySync st info).cache = st.cache := by
  unfold applySync; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem toObs_ne_handed {obs : Observation H R (Msg H R ℝ × CodedSend)}
    (hnh : ∀ frames rep, obs ≠ .handed frames rep) :
    ∀ frames rep, toObs obs ≠ .handed frames rep := fun frames rep h => by
  cases obs with | handed f' r' => exact hnh f' r' rfl | _ => cases h

private theorem toObs_ne_audio {obs : Observation H R (Msg H R ℝ × CodedSend)}
    (hna : ∀ origin seq first cr tl fr inf s brought stamp,
      obs ≠ .received origin (.audio seq first cr tl fr inf, s) brought stamp) :
    ∀ origin seq first cr tl fr inf brought stamp,
      toObs obs ≠ .received origin (.audio seq first cr tl fr inf) brought stamp :=
  fun _ _ _ _ _ _ _ _ _ h => by
    cases obs with
    | received o' mc' br' stm' =>
      rcases mc' with ⟨msg', cs'⟩; injection h with h1 h2; subst h1; subst h2
      exact hna o' _ _ _ _ _ _ cs' br' stm' rfl
    | _ => cases h

variable [DecidableEq H]

private theorem receivePong_preserves {K : Type} [Field K] [LinearOrder K]
    (cfg : ToldConfig H R K) (p : ProtocolParams K) (h origin : H) (st : HostState H R K)
    (now : K) (x) :
    let r := receivePong cfg p h origin st now x
    r.1.capRef = st.capRef ∧ r.1.rxMax = st.rxMax ∧ r.1.capCount = st.capCount
      ∧ r.1.cache = st.cache ∧ ∀ c ∈ r.2, ∀ seq first cr tl fr inf,
          c.2 ≠ Msg.audio seq first cr tl fr inf := by
  by_cases hh : h = cfg.sender
  · unfold receivePong; simp only [hh, ↓reduceIte]
    cases peerEdge p now _ with
    | none => exact ⟨rfl, rfl, rfl, rfl, fun _ hc => by simp at hc⟩
    | some e =>
      refine ⟨rfl, rfl, rfl, rfl, fun c hc seq first cr tl fr inf hmsg => ?_⟩
      dsimp only at hc; split_ifs at hc
      · simp only [List.mem_singleton] at hc; subst hc; cases hmsg
      · simp at hc
  · simp [receivePong, hh]

private theorem receiveFeedback_audio_wf {K : Type} [Field K] [LinearOrder K]
    (cfg : ToldConfig H R K) (p : ProtocolParams K) (origin : H) (st : HostState H R K)
    (now : K) (fbEpoch : ℕ) (missing : List ℕ) (stats : List (Fin R × SpeakerStats))
    (hcache : ∀ e ∈ st.cache, e.2.1 = e.1 * cfg.capBlock) :
    ∀ a ∈ (receiveFeedback cfg p origin st now fbEpoch missing stats).2,
      ∀ seq first cr tl fr inf, a.2.1 = Msg.audio seq first cr tl fr inf →
        first = seq * cfg.capBlock ∧ a.2.2.1 = seq / (p.fecK : ℕ) := by
  let A := List (H × Msg H R K × ℕ × ℕ) × List (ℕ × K)
  have hfold : ∀ (info : SyncInfo R K) (l : List ℕ) (acc : A),
      (∀ a ∈ acc.1, ∀ seq first cr tl fr inf, a.2.1 = Msg.audio seq first cr tl fr inf →
        first = seq * cfg.capBlock ∧ a.2.2.1 = seq / (p.fecK : ℕ)) →
      let step := fun (a : A) (s : ℕ) =>
        if a.1.length < p.arqBatchCap ∧ !(onRetxCooldown p.retxCooldown a.2 now s) then
          match st.cache.find? fun e => decide (e.1 = s ∧ now - e.2.2.1 ≤ p.maxLat) with
          | some e => (a.1 ++ [(origin, Msg.audio e.1 e.2.1 e.2.2.1 e.2.2.2 false info,
                e.1 / (p.fecK : ℕ), e.1 % (p.fecK : ℕ))],
              recordRetx p.cacheCap a.2 s now)
          | none => a
        else a
      ∀ a ∈ (l.foldl step acc).1, ∀ seq first cr tl fr inf,
        a.2.1 = Msg.audio seq first cr tl fr inf →
          first = seq * cfg.capBlock ∧ a.2.2.1 = seq / (p.fecK : ℕ) := by
    intro info l; induction l with
    | nil => intro acc hacc; exact hacc
    | cons s tl ih =>
      intro acc hacc step; refine ih (step acc s) fun a ha seq first cr tl' fr inf hmsg => ?_
      dsimp only [step] at ha; split_ifs at ha
      · cases hfind : st.cache.find? fun e => decide (e.1 = s ∧ now - e.2.2.1 ≤ p.maxLat) with
        | none => rw [hfind] at ha; exact hacc a ha seq first cr tl' fr inf hmsg
        | some e =>
          rw [hfind] at ha; rcases List.mem_append.1 ha with ha1 | ha2
          · exact hacc a ha1 seq first cr tl' fr inf hmsg
          · simp only [List.mem_singleton] at ha2; subst ha2
            injection hmsg with h1 h2; subst h1; subst h2
            exact ⟨hcache e (List.mem_of_find?_eq_some hfind), rfl⟩
      · exact hacc a ha seq first cr tl' fr inf hmsg
  unfold receiveFeedback; dsimp only; split_ifs
  all_goals first
    | exact hfold _ _ ([], st.lastRetx origin) fun _ ha => by simp at ha
    | (intro _ ha; simp at ha)

private theorem stepHanded_audio_wf {K : Type} [Field K] [LinearOrder K]
    (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H) (st : HostState H R K)
    (now : K) (frames : List (ℕ × K)) (reported : K)
    (hfirst : (frames.head?.map Prod.fst).getD (st.capCount * cfg.capBlock)
      = st.capCount * cfg.capBlock)
    (hcache : ∀ e ∈ st.cache, e.2.1 = e.1 * cfg.capBlock) :
    let o := stepHanded cfg p h st now frames reported
    o.state.capCount = st.capCount + 1 ∧ o.state.rxMax = st.rxMax
      ∧ (∃ cr tl, o.state.capRef = some (st.capCount * cfg.capBlock, cr, tl))
      ∧ (∀ e ∈ o.state.cache, e.2.1 = e.1 * cfg.capBlock) ∧ o.ctrl = []
      ∧ ∀ a ∈ o.audio, ∀ seq first cr tl fr inf, a.2.1 = Msg.audio seq first cr tl fr inf →
          first = seq * cfg.capBlock ∧ a.2.2.1 = seq / (p.fecK : ℕ) := by
  intro o
  have hcache' : ∀ e ∈ o.state.cache, e.2.1 = e.1 * cfg.capBlock := fun e he => by
    have he' : e ∈ (if frames.isEmpty then st.cache else pushBounded p.cacheCap
        (st.capCount, (frames.head?.map Prod.fst).getD (st.capCount * cfg.capBlock),
          (stepHanded cfg p h st now frames reported).state.capRef.elim 0 (·.2.1),
          (frames.head?.map Prod.snd).getD cfg.targetLatency) st.cache) := he
    split_ifs at he'
    · exact hcache e he'
    · rcases mem_pushBounded_imp he' with rfl | he0
      · exact hfirst
      · exact hcache e he0
  refine ⟨rfl, rfl, ⟨_, _, by unfold o stepHanded; dsimp only; rw [hfirst]⟩, hcache', rfl, ?_⟩
  intro a ha seq first cr tl fr inf hmsg
  simp only [o, stepHanded, List.mem_flatMap] at ha
  obtain ⟨dst, -, ha_fresh⟩ := ha
  split_ifs at ha_fresh
  · simp at ha_fresh
  · rcases List.mem_cons.1 ha_fresh with rfl | ha_par
    · injection hmsg with h1 h2; subst h1; subst h2; exact ⟨hfirst, rfl⟩
    · simp only [List.mem_map] at ha_par; obtain ⟨j, -, rfl⟩ := ha_par
      injection hmsg with h1 h2; subst h1; subst h2; exact ⟨hfirst, rfl⟩
  · simp only [List.mem_singleton] at ha_fresh; subst ha_fresh
    injection hmsg with h1 h2; subst h1; subst h2; exact ⟨hfirst, rfl⟩

private theorem runHostStep_concat {K : Type} [Field K] [LinearOrder K] (toNat : K → ℕ)
    (floorInt : K → ℤ) (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H)
    (l : List (HostEvent H R K)) (e : HostEvent H R K) :
    runHostStep toNat floorInt cfg p h (l ++ [e])
      = stepHost toNat floorInt cfg p h (runHost toNat floorInt cfg p h l) e := by
  unfold runHostStep runHost; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl

private theorem stepTimer_ctrl_ne_audio {K : Type} [Field K] [LinearOrder K]
    (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H) (st : HostState H R K) (now : K)
    {c : H × Msg H R K} (hc : c ∈ (stepTimer cfg p h st now).ctrl)
    (seq first : ℕ) (cr tl : K) (fr : Bool) (inf : SyncInfo R K) :
    c.2 ≠ Msg.audio seq first cr tl fr inf := by
  intro hmsg; unfold stepTimer at hc; dsimp only at hc; by_cases hh : h = cfg.sender
  · simp only [hh, ↓reduceIte, List.mem_append, List.mem_map] at hc
    rcases hc with (⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | h4
    · cases hmsg
    · cases hmsg
    · rw [List.mem_filterMap] at h4; obtain ⟨_, -, hd⟩ := h4
      simp only [Option.map_eq_some_iff] at hd; obtain ⟨_, -, rfl⟩ := hd; cases hmsg
  · simp only [hh, ↓reduceIte, List.mem_append, List.mem_map] at hc
    rcases hc with ((⟨_, -, rfl⟩ | h2) | h3) | h4
    · cases hmsg
    · split_ifs at h2
      · rw [List.mem_filterMap] at h2; obtain ⟨_, -, hd⟩ := h2; split_ifs at hd
        simp only [Option.map_eq_some_iff] at hd; obtain ⟨_, -, rfl⟩ := hd; cases hmsg
      · simp at h2
    · split_ifs at h3
      · simp at h3
      · simp only [List.mem_singleton] at h3; subst h3; cases hmsg
    · rw [List.mem_filterMap] at h4; obtain ⟨_, -, hd⟩ := h4
      simp only [Option.map_eq_some_iff] at hd; obtain ⟨_, -, rfl⟩ := hd; cases hmsg

private theorem stepHost_sends_audio_wf {K : Type} [Field K] [LinearOrder K]
    (toNat : K → ℕ) (floorInt : K → ℤ) (cfg : ToldConfig H R K) (p : ProtocolParams K)
    (h : H) (st : HostState H R K) (now : K) (obs : Obs H R K)
    (hcache : h = cfg.sender → ∀ x ∈ st.cache, x.2.1 = x.1 * cfg.capBlock)
    (hhand : ∀ frames rep, obs = .handed frames rep → h = cfg.sender →
      (frames.head?.map Prod.fst).getD (st.capCount * cfg.capBlock)
        = st.capCount * cfg.capBlock) :
    ∀ s ∈ (stepHost toNat floorInt cfg p h st ⟨now, obs⟩).2.sends,
      ∀ seq first cr tl fr inf, s.2.1 = Msg.audio seq first cr tl fr inf →
        first = seq * cfg.capBlock ∧ ∃ idx, s.2.2 = some (seq / (p.fecK : ℕ), idx) := by
  intro s hs seq first cr tl fr inf hmsg
  set stInit := if st.ticking then st else { st with epochStart := now }
  have hstInit_cache : h = cfg.sender → ∀ x ∈ stInit.cache, x.2.1 = x.1 * cfg.capBlock := fun hh =>
    by dsimp only [stInit]; split_ifs <;> exact hcache hh
  have hstInit_cnt : stInit.capCount = st.capCount := by dsimp only [stInit]; split_ifs <;> rfl
  simp only [stepHost] at hs
  rcases List.mem_append.1 (gateSends_mem hs) with hm_aud | hm_ctrl
  · by_cases hhs : h = cfg.sender
    · simp only [hhs, ↓reduceIte, List.mem_map] at hm_aud; obtain ⟨a, ha, rfl⟩ := hm_aud
      cases obs with
      | handed frames rep =>
        obtain ⟨hf, hg⟩ := (stepHanded_audio_wf cfg p h stInit now frames rep
          (hstInit_cnt.symm ▸ hhand frames rep rfl hhs) (hstInit_cache hhs)).2.2.2.2.2
          a ha seq first cr tl fr inf hmsg
        exact ⟨hf, a.2.2.2, by dsimp only; rw [← hg]⟩
      | asked _ _ _ => simp [stepAsked] at ha
      | timer => simp [stepTimer] at ha
      | received origin contents brought stamp =>
        cases contents with
        | ping _ | pong _ _ _ | sync _ | audio _ _ _ _ _ _ => simp [stepReceived] at ha
        | edgeReport _ _ => simp only [stepReceived] at ha; split_ifs at ha <;> simp at ha
        | feedback fbEpoch missing stats =>
          simp only [stepReceived, ↓reduceIte] at ha
          obtain ⟨hf, hg⟩ := receiveFeedback_audio_wf cfg p origin
            { stInit with held := addHeld p.cacheCap stInit.held brought } now fbEpoch missing stats
            (hstInit_cache hhs) a ha seq first cr tl fr inf hmsg
          exact ⟨hf, a.2.2.2, by dsimp only; rw [← hg]⟩
    · simp [hhs] at hm_aud
  · rw [List.mem_map] at hm_ctrl; obtain ⟨c, hc, rfl⟩ := hm_ctrl; exfalso
    cases obs with
    | handed _ _ => simp [stepHanded] at hc
    | asked _ _ _ => simp [stepAsked] at hc
    | timer => exact stepTimer_ctrl_ne_audio cfg p h stInit now hc _ _ _ _ _ _ hmsg
    | received origin contents brought stamp =>
      cases contents with
      | ping _ => simp [stepReceived] at hc
      | pong _ _ _ =>
        simp only [stepReceived] at hc
        exact (receivePong_preserves cfg p h origin _ now _).2.2.2.2 c hc _ _ _ _ _ _ hmsg
      | edgeReport _ _ | feedback _ _ _ =>
        simp only [stepReceived] at hc; split_ifs at hc <;> simp at hc
      | sync _ => simp [stepReceived] at hc
      | audio _ _ _ _ _ _ =>
        by_cases hh : h = cfg.sender
        · simp [stepReceived, hh] at hc
        · simp only [stepReceived, hh, ↓reduceIte] at hc
          exact (fun stA (hc' : c ∈ (receiveAudio toNat cfg p h stA now _ _ _ _ brought).2) => by
            unfold receiveAudio at hc'; simp at hc') _ hc

private theorem mem_sendAll_inFlight_inv {Msg : Type} (w : World H R) (h : H) (t : Time)
    (held : Finset ℕ) (P : Msg × CodedSend → Prop) :
    ∀ (sends : List (H × Msg × CodedSend)) (st : CodedState H R Msg),
      (∀ m ∈ st.inFlight, P m.contents) → (∀ s ∈ sends, P (s.2.1, s.2.2.authorize held)) →
      ∀ m ∈ (st.sendAll w h t held sends).inFlight, P m.contents
  | [], _, hst, _, m, hm => hst m hm
  | s :: l, st, hst, hs, m, hm => by
    refine mem_sendAll_inFlight_inv w h t held P l _ (fun m' hm' => ?_)
      (fun x hx => hs x (List.mem_cons_of_mem _ hx)) m hm
    dsimp only [CodedState.send] at hm'
    cases hdel : w.network.deliver h s.1 t (st.sentCount h s.1) with
    | none => rw [hdel] at hm'; exact hst m' hm'
    | some a =>
      rw [hdel] at hm'; rcases List.mem_append.1 hm' with h1 | h2
      · exact hst m' h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hs s List.mem_cons_self

private theorem stepHost_fields_preserve (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (h : H) (st : HostState H R ℝ) (now : ℝ) (obs : Obs H R ℝ)
    (hnh : ∀ frames rep, obs ≠ .handed frames rep)
    (hna : h ≠ cfg.sender → ∀ origin seq first cr tl fr inf brought stamp,
      obs ≠ .received origin (.audio seq first cr tl fr inf) brought stamp) :
    let st' := (stepHost Nat.floor Int.floor cfg p h st ⟨now, obs⟩).1
    st'.capCount = st.capCount ∧ st'.cache = st.cache
      ∧ st'.rxMax = st.rxMax ∧ st'.capRef = st.capRef := by
  set stInit := if st.ticking then st else { st with epochStart := now }
  have hs0 : stInit.capCount = st.capCount ∧ stInit.cache = st.cache
      ∧ stInit.rxMax = st.rxMax ∧ stInit.capRef = st.capRef := by
    dsimp only [stInit]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  cases obs with
  | handed f' r' => exact absurd rfl (hnh f' r')
  | asked _ _ _ => simp only [stepHost, stepAsked]; exact hs0
  | timer => unfold stepHost stepTimer; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | received origin contents brought stamp =>
    cases contents with
    | ping _ =>
      unfold stepHost stepReceived; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
    | edgeReport _ _ =>
      unfold stepHost stepReceived; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
    | feedback _ _ _ =>
      unfold stepHost stepReceived receiveFeedback; dsimp only
      split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
    | sync info =>
      by_cases hh : h = cfg.sender
      · simp only [stepHost, stepReceived, hh, ↓reduceIte]; exact hs0
      · simp only [stepHost, stepReceived, hh, ↓reduceIte]
        have ha := applySync_preserves
          { stInit with held := addHeld p.cacheCap stInit.held brought } info
        exact ⟨ha.2.2.1.trans hs0.1, ha.2.2.2.trans hs0.2.1,
          ha.2.1.trans hs0.2.2.1, ha.1.trans hs0.2.2.2⟩
    | pong t1 t2 t3 =>
      simp only [stepHost, stepReceived]
      have hp := receivePong_preserves cfg p h origin
        { stInit with held := addHeld p.cacheCap stInit.held brought } now ⟨t1, t2, t3, stamp⟩
      exact ⟨hp.2.2.1.trans hs0.1, hp.2.2.2.1.trans hs0.2.1,
        hp.2.1.trans hs0.2.2.1, hp.1.trans hs0.2.2.2⟩
    | audio seq first cr tl fr inf =>
      by_cases hh : h = cfg.sender
      · simp only [stepHost, stepReceived, hh, ↓reduceIte]; exact hs0
      · exact absurd rfl (hna hh origin seq first cr tl fr inf brought stamp)

private abbrev RemoteCapRefInv (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (st : HostState H R ℝ) : Prop :=
  (st.rxMax = none → st.capRef = none)
    ∧ ∀ M, st.rxMax = some M →
        ∃ r₀ cr tl, st.capRef = some (r₀ * cfg.capBlock, cr, tl) ∧ r₀ ≤ M
          ∧ M / (p.fecK : ℕ) = r₀ / (p.fecK : ℕ)

private theorem stepHost_remote_audio_fields (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    {h : H} (hne : h ≠ cfg.sender) (st : HostState H R ℝ) (now : ℝ) (origin : H)
    (seq first : ℕ) (cr tl : ℝ) (fr : Bool) (inf : SyncInfo R ℝ) (brought : List ℕ) (stamp : ℝ) :
    ∃ stBase : HostState H R ℝ,
      stBase.rxMax = st.rxMax ∧ stBase.capRef = st.capRef
      ∧ (stepHost Nat.floor Int.floor cfg p h st
          ⟨now, .received origin (.audio seq first cr tl fr inf) brought stamp⟩).1.rxMax
        = (receiveAudio Nat.floor cfg p h stBase now seq first cr tl brought).1.rxMax
      ∧ (stepHost Nat.floor Int.floor cfg p h st
          ⟨now, .received origin (.audio seq first cr tl fr inf) brought stamp⟩).1.capRef
        = (receiveAudio Nat.floor cfg p h stBase now seq first cr tl brought).1.capRef := by
  set stInit := if st.ticking then st else { st with epochStart := now }
  have ha := applySync_preserves
    { stInit with held := addHeld p.cacheCap stInit.held brought } inf
  refine ⟨applySync { stInit with held := addHeld p.cacheCap stInit.held brought } inf,
    ha.2.1.trans (by dsimp only [stInit]; split_ifs <;> rfl),
    ha.1.trans (by dsimp only [stInit]; split_ifs <;> rfl),
    by simp only [stepHost, stepReceived, hne, ↓reduceIte, stInit],
    by simp only [stepHost, stepReceived, hne, ↓reduceIte, stInit]⟩

private theorem stepHost_remote_audio_basic (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    {h : H} (hne : h ≠ cfg.sender) (st : HostState H R ℝ) (now : ℝ) (origin : H)
    (seq first : ℕ) (cr tl : ℝ) (fr : Bool) (inf : SyncInfo R ℝ) (brought : List ℕ) (stamp : ℝ) :
    let st' := (stepHost Nat.floor Int.floor cfg p h st
      ⟨now, .received origin (.audio seq first cr tl fr inf) brought stamp⟩).1
    (∃ top, st'.rxMax = some top ∧ seq ≤ top ∧ ∀ M, st.rxMax = some M → M ≤ top)
      ∧ (st.rxMax.all (· ≤ seq) = true → st'.capRef = some (first, cr, tl)) := by
  intro st'
  obtain ⟨stBase, hrx, -, hst'_rx, hst'_cap⟩ :=
    stepHost_remote_audio_fields cfg p hne st now origin seq first cr tl fr inf brought stamp
  set maxB := (brought.map fun n => n / cfg.capBlock).dedup.foldl max seq
  exact ⟨⟨max maxB (stBase.rxMax.getD maxB), hst'_rx,
      (foldl_max_ge _ seq).trans (le_max_left _ _), fun M hM => by
        rw [hrx, hM, Option.getD_some]; exact le_max_right _ _⟩,
    fun hall => by rw [hst'_cap]; simp only [receiveAudio, hrx, hall, ↓reduceIte]⟩

private theorem stepHost_remote_audio_inv (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    {h : H} (hne : h ≠ cfg.sender) (st : HostState H R ℝ) (now : ℝ) (origin : H) (seq : ℕ)
    (cr tl : ℝ) (fr : Bool) (inf : SyncInfo R ℝ) (brought : List ℕ) (stamp : ℝ)
    (hbrought : ∀ j ∈ brought, j / cfg.capBlock ≤ (seq / (p.fecK : ℕ)) * (p.fecK : ℕ)
      + ((p.fecK : ℕ) - 1)) (hinv : RemoteCapRefInv cfg p st) :
    let st' := (stepHost Nat.floor Int.floor cfg p h st
      ⟨now, .received origin (.audio seq (seq * cfg.capBlock) cr tl fr inf) brought stamp⟩).1
    RemoteCapRefInv cfg p st' ∧ ∀ ref₁ cr₁ tl₁, st.capRef = some (ref₁, cr₁, tl₁) →
      ∃ ref₂ cr₂ tl₂, st'.capRef = some (ref₂, cr₂, tl₂) ∧ ref₁ ≤ ref₂ := by
  intro st'
  obtain ⟨stBase, hrx, hcap, hst'_rx, hst'_cap⟩ := stepHost_remote_audio_fields cfg p hne st now
    origin seq (seq * cfg.capBlock) cr tl fr inf brought stamp
  set k : ℕ := (p.fecK : ℕ); have hk : 0 < k := p.fecK.pos
  set bb := (brought.map fun n => n / cfg.capBlock).dedup
  set maxB := bb.foldl max seq; set top := max maxB (stBase.rxMax.getD maxB)
  have hseq_le : seq ≤ maxB := foldl_max_ge bb seq
  have hmaxB_hi : maxB ≤ (seq / k) * k + (k - 1) := by
    refine foldl_max_le bb (by have := Nat.div_add_mod' seq k; have := Nat.mod_lt seq hk; omega) ?_
    intro s hs; have hm := List.mem_dedup.1 hs
    rw [List.mem_map] at hm; obtain ⟨j, hj, rfl⟩ := hm; exact hbrought j hj
  have hmaxB_div : maxB / k = seq / k := div_eq_of_le_group_end hk hseq_le hmaxB_hi
  have hcap' : st'.capRef = if st.rxMax.all (· ≤ seq) then
      some (seq * cfg.capBlock, cr, tl) else st.capRef := by
    rw [hst'_cap]; simp only [receiveAudio, hrx, hcap]
  have hrx' : st'.rxMax = some top := hst'_rx
  refine ⟨⟨(fun hn => by rw [hrx'] at hn; cases hn), fun M hM => ?_⟩, fun ref₁ cr₁ tl₁ hcr₁ => ?_⟩
  · rw [hrx'] at hM; injection hM with htopM; subst htopM
    cases hrx0 : st.rxMax with
    | none =>
      have htop : top = maxB := by simp [top, hrx, hrx0]
      exact ⟨seq, cr, tl, by rw [hcap', hrx0]; rfl, htop ▸ hseq_le, htop ▸ hmaxB_div⟩
    | some M =>
      by_cases hM : M ≤ seq
      · have hall : st.rxMax.all (· ≤ seq) = true := by simp [hrx0, hM]
        have htop : top = maxB := by
          simp only [top, hrx, hrx0, Option.getD_some]; exact max_eq_left (hM.trans hseq_le)
        exact ⟨seq, cr, tl, by rw [hcap', hall]; rfl, htop ▸ hseq_le, htop ▸ hmaxB_div⟩
      · have hall : st.rxMax.all (· ≤ seq) = false := by simp [hrx0, hM]
        obtain ⟨r₀, c0, t0, hcr, hr₀M, hdiv⟩ := hinv.2 M hrx0
        have htop_ge : M ≤ top := by
          simp only [top, hrx, hrx0, Option.getD_some]; exact le_max_right _ _
        have htop_hi : top ≤ (M / k) * k + (k - 1) := by
          simp only [top, hrx, hrx0, Option.getD_some]; refine max_le (hmaxB_hi.trans ?_) ?_
          · have := Nat.mul_le_mul_right k (Nat.div_le_div_right (c := k) (by omega : seq ≤ M))
            omega
          · have := Nat.div_add_mod' M k; have := Nat.mod_lt M hk; omega
        exact ⟨r₀, c0, t0, by rw [hcap', hall]; exact hcr, hr₀M.trans htop_ge,
          by rw [div_eq_of_le_group_end hk htop_ge htop_hi, hdiv]⟩
  · cases hrx0 : st.rxMax with
    | none => rw [hinv.1 hrx0] at hcr₁; cases hcr₁
    | some M =>
      obtain ⟨r₀, c0, t0, hcr, hr₀M, -⟩ := hinv.2 M hrx0
      rw [hcr] at hcr₁; injection hcr₁ with hp; injection hp with href₁ _
      by_cases hM : M ≤ seq
      · exact ⟨seq * cfg.capBlock, cr, tl, by rw [hcap',
            show st.rxMax.all (· ≤ seq) = true by simp [hrx0, hM]]; rfl,
          href₁ ▸ Nat.mul_le_mul_right _ (hr₀M.trans hM)⟩
      · exact ⟨r₀ * cfg.capBlock, c0, t0, by rw [hcap',
            show st.rxMax.all (· ≤ seq) = false by simp [hrx0, hM], hcr]; rfl, href₁ ▸ le_rfl⟩

omit [DecidableEq H] in
private abbrev AudioMsgWf (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (mc : Msg H R ℝ × CodedSend) : Prop :=
  ∀ seq first cr tl fr inf, mc.1 = Msg.audio seq first cr tl fr inf →
    first = seq * cfg.capBlock
      ∧ (mc.2 = .raw ∅ ∨ ∃ idx, mc.2 = .fec (fecGroup p.fecK cfg.capBlock (seq / (p.fecK : ℕ))) idx)

omit [DecidableEq H] in
private theorem brought_div_le_of_cs (k : ℕ+) {bs : ℕ} (hbs : 0 < bs) {seq : ℕ}
    {st : CodedState H R (Msg H R ℝ)} {msg : InFlight H (Msg H R ℝ × CodedSend)}
    (hcs : msg.contents.2 = .raw ∅
      ∨ ∃ idx, msg.contents.2 = .fec (fecGroup k bs (seq / (k : ℕ))) idx) :
    ∀ j ∈ (st.brought msg).sort (· ≤ ·),
      j / bs ≤ (seq / (k : ℕ)) * (k : ℕ) + ((k : ℕ) - 1) := fun j hj => by
  have hjm := (Finset.mem_sort (· ≤ ·)).1 hj; unfold CodedState.brought at hjm
  rcases hcs with hraw | ⟨idx, hfec⟩
  · rw [hraw] at hjm; simp at hjm
  · rw [hfec] at hjm; exact fecGroup_recovered_div_le k hbs _ _ hjm

/-- Unified single-step classification for `hostStateAt` and `inFlight`. -/
private theorem hostStateAt_step_cases {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R} (hw : Devices m f d w) (p : ProtocolParams ℝ) (la : ℕ+) (n : ℕ) :
    let cfg := ToldConfig.ofTold m
    let σ := adaptiveCodedSolution cfg p
    let st := σ.states w la n; let st' := σ.states w la (n + 1); let hs := hostStateAt cfg p w la
    (st' = st ∧ ∀ h, hs h (n + 1) = hs h n)
    ∨ ∃ (st₀ : CodedState H R (Msg H R ℝ)) (h₀ : H) (t : Time)
        (obs : Observation H R (Msg H R ℝ × CodedSend)),
        st₀.views = st.views ∧ (∀ msg ∈ st₀.inFlight, msg ∈ st.inFlight)
        ∧ st'.views = (st₀.handle σ w la h₀ t obs).views
        ∧ st'.inFlight = (st₀.handle σ w la h₀ t obs).inFlight
        ∧ (∀ h, hs h (n + 1) = if h = h₀ then
            (stepHost Nat.floor Int.floor cfg p h₀ (hs h₀ n)
              (toHostEvent ⟨(w.clock h₀).read t, obs⟩)).1 else hs h n)
        ∧ (  (h₀ = m.sender ∧ st'.handedNext = st.handedNext + 1
                ∧ obs = .handed ((w.source.brings st.handedNext).map fun j => (j, w.target j))
                    (w.source.reported st.handedNext))
           ∨ (st'.handedNext = st.handedNext ∧ (∀ frames rep, obs ≠ .handed frames rep)
                ∧ (  (∀ origin seq first cr tl fr inf s brought stamp,
                        obs ≠ .received origin (.audio seq first cr tl fr inf, s) brought stamp)
                   ∨ (∃ msg ∈ st.inFlight, msg.destination = h₀
                        ∧ obs = .received msg.origin msg.contents (st.brought msg)
                            ((w.clock h₀).read msg.reached)
                        ∧ ∃ seq first cr tl fr inf,
                            msg.contents.1 = .audio seq first cr tl fr inf)))) := by
  intro cfg σ st st' hs; have hstep_eq : st' = st.step σ w la := rfl
  have hno : st' = st → ∀ h, hs h (n + 1) = hs h n := fun heq h => by
    show runHost _ _ _ _ _ ((st'.views h).map _) = runHost _ _ _ _ _ ((st.views h).map _); rw [heq]
  have hupd : ∀ (st₀ : CodedState H R (Msg H R ℝ)) (h₀ : H) (t : Time)
      (obs : Observation H R (Msg H R ℝ × CodedSend)),
      st₀.views = st.views → st'.views = (st₀.handle σ w la h₀ t obs).views →
      ∀ h, hs h (n + 1) = if h = h₀ then (stepHost Nat.floor Int.floor cfg p h₀ (hs h₀ n)
        (toHostEvent ⟨(w.clock h₀).read t, obs⟩)).1 else hs h n := by
    intro st₀ h₀ t obs hv0 hv1 h
    show runHost Nat.floor Int.floor cfg p h ((st'.views h).map toHostEvent) = _
    rw [hv1, handle_views_eq, hv0]; split_ifs with hh
    · subst hh; simp only [Function.update_self, List.map_append, List.map_singleton,
        runHost_concat]; rfl
    · simp only [Function.update_of_ne hh]; rfl
  unfold CodedState.step at hstep_eq
  cases he : earliest (st.toState.key w) st.toState.due with
  | none => rw [he] at hstep_eq; exact Or.inl ⟨hstep_eq, hno hstep_eq⟩
  | some ev =>
    rw [he] at hstep_eq; have hmem_due := st.toState.mem_due (earliest_spec _ _ _ he).1
    cases ev with
    | handed b =>
      have hb : b = st.handedNext := by
        rcases hmem_due with h1 | ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;> cases h1; rfl
      subst hb; dsimp only at hstep_eq; rw [hw.sender_eq] at hstep_eq
      exact Or.inr ⟨st, m.sender, w.source.handed st.handedNext, _, rfl, fun _ h => h,
        by rw [hstep_eq], by rw [hstep_eq], hupd st m.sender _ _ rfl (by rw [hstep_eq]),
        Or.inl ⟨rfl, by rw [hstep_eq], rfl⟩⟩
    | asked r b =>
      dsimp only at hstep_eq
      exact Or.inr ⟨st, w.host r, (w.speaker r).asked b, _, rfl, fun _ h => h,
        by rw [hstep_eq], by rw [hstep_eq], hupd st (w.host r) _ _ rfl (by rw [hstep_eq]),
        Or.inr ⟨by rw [hstep_eq]; exact (handle_counts σ w la st _ _ _).1,
          (fun _ _ h => by cases h), Or.inl (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)⟩⟩
    | timer q =>
      dsimp only at hstep_eq; cases hq : st.timers[q]? with
      | none => rw [hq] at hstep_eq; exact Or.inl ⟨hstep_eq, hno hstep_eq⟩
      | some u =>
        rw [hq] at hstep_eq; set st₀ := { st with timers := st.timers.eraseIdx q }
        exact Or.inr ⟨st₀, u.host, u.time, .timer, rfl, fun _ h => h,
          by rw [hstep_eq], by rw [hstep_eq], hupd st₀ u.host _ _ rfl (by rw [hstep_eq]),
          Or.inr ⟨by rw [hstep_eq]; exact (handle_counts σ w la st₀ _ _ _).1,
            (fun _ _ h => by cases h), Or.inl (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)⟩⟩
    | arrival q =>
      dsimp only at hstep_eq; cases hq : st.inFlight[q]? with
      | none => rw [hq] at hstep_eq; exact Or.inl ⟨hstep_eq, hno hstep_eq⟩
      | some msg =>
        rw [hq] at hstep_eq; set st₀ := { st with inFlight := st.inFlight.eraseIdx q }
        refine Or.inr ⟨st₀, msg.destination, msg.arrival, _, rfl,
          fun m' hm' => List.mem_of_mem_eraseIdx hm', by rw [hstep_eq], by rw [hstep_eq],
          hupd st₀ msg.destination _ _ rfl (by rw [hstep_eq]),
          Or.inr ⟨by rw [hstep_eq]; exact (handle_counts σ w la st₀ _ _ _).1,
            (fun _ _ h => by cases h), ?_⟩⟩
        cases hmc : msg.contents.1 with
        | audio seq first cr tl fr inf =>
          exact Or.inr ⟨msg, List.mem_of_getElem? hq, rfl, rfl, seq, first, cr, tl, fr, inf, hmc⟩
        | ping _ | pong _ _ _ | edgeReport _ _ | sync _ | feedback _ _ _ =>
          exact Or.inl fun _ _ _ _ _ _ _ _ _ _ hobs => by
            injection hobs with _ hp; have := congrArg Prod.fst hp; rw [hmc] at this; cases this

private theorem hostStateAt_inFlight_step {m : Told H R} {w : World H R} (p : ProtocolParams ℝ)
    (la : ℕ+) (n : ℕ) {st₀ : CodedState H R (Msg H R ℝ)} {h₀ : H} {t : Time}
    {obs : Observation H R (Msg H R ℝ × CodedSend)}
    (hv0 : st₀.views = ((adaptiveCodedSolution (ToldConfig.ofTold m) p).states w la n).views)
    (hi0 : ∀ msg ∈ st₀.inFlight,
      msg ∈ ((adaptiveCodedSolution (ToldConfig.ofTold m) p).states w la n).inFlight)
    (hinf_eq : ((adaptiveCodedSolution (ToldConfig.ofTold m) p).states w la (n + 1)).inFlight
      = (st₀.handle (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la h₀ t obs).inFlight)
    (hcache : ∀ e ∈ (hostStateAt (ToldConfig.ofTold m) p w la m.sender n).cache,
      e.2.1 = e.1 * (ToldConfig.ofTold m).capBlock)
    (hinf : ∀ msg ∈ ((adaptiveCodedSolution (ToldConfig.ofTold m) p).states w la n).inFlight,
      AudioMsgWf (ToldConfig.ofTold m) p msg.contents)
    (hhd : ∀ frames rep, obs = .handed frames rep → h₀ = m.sender →
      (frames.head?.map Prod.fst).getD ((hostStateAt (ToldConfig.ofTold m) p w la h₀ n).capCount
          * (ToldConfig.ofTold m).capBlock)
        = (hostStateAt (ToldConfig.ofTold m) p w la h₀ n).capCount
          * (ToldConfig.ofTold m).capBlock) :
    ∀ msg ∈ ((adaptiveCodedSolution (ToldConfig.ofTold m) p).states w la (n + 1)).inFlight,
      AudioMsgWf (ToldConfig.ofTold m) p msg.contents := by
  intro msg hm; set cfg := ToldConfig.ofTold m
  rw [hinf_eq] at hm; unfold CodedState.handle at hm
  refine mem_sendAll_inFlight_inv w h₀ t (st₀.held h₀ ∪ obs.frames) (AudioMsgWf cfg p) _
    (st₀.observe w h₀ t obs) (fun m' hm' => hinf m' (hi0 m' hm')) (fun s hs => ?_) msg hm
  simp only [adaptiveCodedSolution, HostAction.toCodedAction, List.mem_map] at hs
  obtain ⟨x, hx, rfl⟩ := hs
  rw [hv0, List.map_append, List.map_singleton, runHostStep_concat] at hx
  intro seq first cr tl fr inf hmsg
  obtain ⟨hf, idx, hopt⟩ := stepHost_sends_audio_wf Nat.floor Int.floor cfg p h₀
    (hostStateAt cfg p w la h₀ n) _ _ (fun hhs => by rw [hhs]; exact hcache)
    (fun frames rep hobs hhs => by
      cases obs with
      | handed f' r' =>
        simp only [toObs, Obs.handed.injEq] at hobs
        obtain ⟨rfl, rfl⟩ := hobs; exact hhd f' r' rfl hhs
      | _ => cases hobs) x hx seq first cr tl fr inf hmsg
  refine ⟨hf, ?_⟩; rw [hopt]; simp only [codedSendOf, CodedSend.authorize]
  split_ifs <;> [exact Or.inr ⟨idx, rfl⟩; exact Or.inl rfl]

/-- **Simultaneous `capRef`, `rxMax`, and in-flight `.audio` run invariant** on `Devices m f d w`:
1. Sender `m.sender`: `capCount = handedNext`, cache alignment `e.2.1 = e.1 * capBlock`, and
   `capRef = none` at `handedNext = 0` or `some (b * capBlock, _, _)` at `handedNext = b + 1`.
2. In-flight audio: `first = seq * capBlock`, symbol in `fecGroup p.fecK capBlock (seq / k)`.
3. Remote `h ≠ m.sender`: `rxMax = none → capRef = none` and exact FEC-group coupling
   `r₀ ≤ M ∧ M / p.fecK = r₀ / p.fecK` (hence `M ≤ r₀ + (p.fecK - 1)`). -/
theorem hostStateAt_capRef_invariants {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R} (hw : Devices m f d w) (p : ProtocolParams ℝ) (la : ℕ+) (n : ℕ) :
    let cfg := ToldConfig.ofTold m; let σ := adaptiveCodedSolution cfg p
    let st := σ.states w la n; let hs := hostStateAt cfg p w la
    ((hs m.sender n).capCount = st.handedNext
      ∧ (∀ e ∈ (hs m.sender n).cache, e.2.1 = e.1 * cfg.capBlock)
      ∧ (st.handedNext = 0 → (hs m.sender n).capRef = none)
      ∧ (∀ b, st.handedNext = b + 1 →
          ∃ cr tl, (hs m.sender n).capRef = some (b * cfg.capBlock, cr, tl)))
    ∧ (∀ msg ∈ st.inFlight, ∀ seq first cr tl fr inf,
        msg.contents.1 = Msg.audio seq first cr tl fr inf →
          first = seq * cfg.capBlock
            ∧ (msg.contents.2 = .raw ∅ ∨ ∃ idx, msg.contents.2
                = .fec (fecGroup p.fecK cfg.capBlock (seq / (p.fecK : ℕ))) idx))
    ∧ (∀ h, h ≠ m.sender →
        ((hs h n).rxMax = none → (hs h n).capRef = none)
          ∧ ∀ M, (hs h n).rxMax = some M →
              ∃ r₀ cr tl, (hs h n).capRef = some (r₀ * cfg.capBlock, cr, tl)
                ∧ r₀ ≤ M ∧ M / (p.fecK : ℕ) = r₀ / (p.fecK : ℕ)) := by
  intro cfg σ
  have hbs : 0 < cfg.capBlock := by rw [capBlock_ofTold_eq]; exact m.devBlockSize_pos none
  induction n with
  | zero =>
    refine ⟨⟨rfl, fun _ h => by simp [hostStateAt, runHost, runHostStep, HostState.init,
        CodedSolution.states, CodedState.start, State.start] at h, fun _ => rfl, fun _ h => by
        simp [CodedSolution.states, CodedState.start, State.start] at h⟩,
      fun _ hm => by simp [CodedSolution.states, CodedState.start, State.start] at hm,
      fun _ _ => ⟨fun _ => rfl, fun _ h => by simp [hostStateAt, runHost, runHostStep,
        HostState.init, CodedSolution.states, CodedState.start, State.start] at h⟩⟩
  | succ n ih =>
    obtain ⟨⟨hcnt, hcache, hzero, hsucc⟩, hinf, hrem⟩ := ih
    rcases hostStateAt_step_cases hw p la n with ⟨hst_eq, hhs_eq⟩
      | ⟨st₀, h₀, t, obs, hv0, hi0, -, hinf_eq, hupd, hbr⟩
    · have hhs_eq' : ∀ h, hostStateAt cfg p w la h (n + 1) = hostStateAt cfg p w la h n := hhs_eq
      rw [hst_eq]; simp only [hhs_eq']; exact ⟨⟨hcnt, hcache, hzero, hsucc⟩, hinf, hrem⟩
    · rcases hbr with ⟨rfl, hhn, rfl⟩ | ⟨hhn, hnh, hrem_br⟩
      · have hfirst_eq : (((w.source.brings (σ.states w la n).handedNext).map
            fun j => (j, w.target j)).head?.map Prod.fst).getD
              ((hostStateAt cfg p w la m.sender n).capCount * cfg.capBlock)
            = (hostStateAt cfg p w la m.sender n).capCount * cfg.capBlock :=
          hcnt.symm ▸ handed_first_eq hw _
        set stInit := if (hostStateAt cfg p w la m.sender n).ticking
          then hostStateAt cfg p w la m.sender n
          else { hostStateAt cfg p w la m.sender n with epochStart := (w.clock m.sender).read t }
        have hstInit_cnt : stInit.capCount = (hostStateAt cfg p w la m.sender n).capCount := by
          dsimp only [stInit]; split_ifs <;> rfl
        have hhd_wf := stepHanded_audio_wf cfg p m.sender stInit ((w.clock m.sender).read t)
          ((w.source.brings (σ.states w la n).handedNext).map fun j => (j, w.target j))
          (w.source.reported (σ.states w la n).handedNext)
          (hstInit_cnt.symm ▸ hfirst_eq) (by dsimp only [stInit]; split_ifs <;> exact hcache)
        refine ⟨⟨?_, ?_, fun h0 => by rw [hhn] at h0; omega, fun b hb => ?_⟩,
          hostStateAt_inFlight_step p la n hv0 hi0 hinf_eq hcache hinf
            fun _ _ hobs _ => by injection hobs with hf; subst hf; exact hfirst_eq,
          fun h hne => by rw [hupd h]; simp only [hne, ↓reduceIte]; exact hrem h hne⟩
        · rw [hupd m.sender, hhn]; simp only [↓reduceIte, stepHost, toHostEvent, toObs]
          exact hhd_wf.1.trans (by rw [hstInit_cnt, hcnt])
        · rw [hupd m.sender]; simp only [↓reduceIte, stepHost, toHostEvent, toObs]
          exact hhd_wf.2.2.2.1
        · rw [hupd m.sender]; simp only [↓reduceIte, stepHost, toHostEvent, toObs]
          rw [hhn] at hb; obtain ⟨cr, tl, hcr⟩ := hhd_wf.2.2.1
          exact ⟨cr, tl, hcr.trans (by rw [hstInit_cnt, hcnt, Nat.succ.inj hb])⟩
      · have hsend : (hostStateAt cfg p w la m.sender (n + 1)).capCount
              = (hostStateAt cfg p w la m.sender n).capCount
            ∧ (hostStateAt cfg p w la m.sender (n + 1)).cache
                = (hostStateAt cfg p w la m.sender n).cache
            ∧ (hostStateAt cfg p w la m.sender (n + 1)).capRef
                = (hostStateAt cfg p w la m.sender n).capRef := by
          rw [hupd m.sender]; split_ifs with hh
          · subst hh
            have hf := stepHost_fields_preserve cfg p m.sender (hostStateAt cfg p w la m.sender n)
              ((w.clock m.sender).read t) (toObs obs) (toObs_ne_handed hnh)
              (fun hne => absurd rfl hne)
            exact ⟨hf.1, hf.2.1, hf.2.2.2⟩
          · exact ⟨rfl, rfl, rfl⟩
        refine ⟨by rw [hsend.1, hsend.2.1, hsend.2.2, hhn]; exact ⟨hcnt, hcache, hzero, hsucc⟩,
          hostStateAt_inFlight_step p la n hv0 hi0 hinf_eq hcache hinf
            fun f' r' hobs _ => absurd hobs (hnh f' r'), fun h hne => ?_⟩
        rw [hupd h]; split_ifs with hh
        · subst hh
          rcases hrem_br with hna | ⟨msg, hmsg_mem, -, rfl,
              seq, first, cr0, tl0, fr0, inf0, hmsg_eq⟩
          · have hk := stepHost_fields_preserve (ToldConfig.ofTold m) p h
              (hostStateAt (ToldConfig.ofTold m) p w la h n) ((w.clock h).read t) (toObs obs)
              (toObs_ne_handed hnh) (fun _ => toObs_ne_audio hna)
            simpa only [toHostEvent, hk.2.2.1, hk.2.2.2] using hrem h hne
          · obtain ⟨hfirst_eq, hcs⟩ := hinf msg hmsg_mem seq first cr0 tl0 fr0 inf0 hmsg_eq
            simpa only [toHostEvent, toObs, hmsg_eq, hfirst_eq] using
              (stepHost_remote_audio_inv cfg p hne (hostStateAt cfg p w la h n) _ msg.origin
                seq cr0 tl0 fr0 inf0 _ _ (brought_div_le_of_cs p.fecK hbs hcs) (hrem h hne)).1
        · exact hrem h hne

/-- At `m.sender`, whenever `handedNext = b + 1`, `capRef` points to block `b` (`b * capBlock`). -/
theorem hostStateAt_sender_capRef_eq {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R} (hw : Devices m f d w) (p : ProtocolParams ℝ) (la : ℕ+) {n b : ℕ}
    (hb : ((adaptiveCodedSolution (ToldConfig.ofTold m) p).states w la n).handedNext = b + 1) :
    ∃ cr tl, (hostStateAt (ToldConfig.ofTold m) p w la m.sender n).capRef
      = some (b * (ToldConfig.ofTold m).capBlock, cr, tl) :=
  (hostStateAt_capRef_invariants hw p la n).1.2.2.2 b hb

/-- At any remote host `h ≠ m.sender`, `rxMax = some M` gives `capRef = some (r₀ * capBlock, …)`
with `r₀ ≤ M`, `M / p.fecK = r₀ / p.fecK`, and `M ≤ r₀ + (p.fecK - 1)`. -/
theorem hostStateAt_remote_rxMax_capRef {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R} (hw : Devices m f d w) (p : ProtocolParams ℝ) (la : ℕ+) (n : ℕ)
    {h : H} (hne : h ≠ m.sender) {M : ℕ}
    (hM : (hostStateAt (ToldConfig.ofTold m) p w la h n).rxMax = some M) :
    ∃ r₀ cr tl, (hostStateAt (ToldConfig.ofTold m) p w la h n).capRef
        = some (r₀ * (ToldConfig.ofTold m).capBlock, cr, tl)
      ∧ r₀ ≤ M ∧ M / (p.fecK : ℕ) = r₀ / (p.fecK : ℕ) ∧ M ≤ r₀ + ((p.fecK : ℕ) - 1) := by
  obtain ⟨r₀, cr, tl, hcr, hr₀M, hdiv⟩ :=
    (hostStateAt_capRef_invariants hw p la n).2.2 h hne |>.2 M hM
  have h1 := Nat.div_add_mod' M p.fecK; have h2 := Nat.mod_lt M p.fecK.pos
  have h3 := Nat.div_add_mod' r₀ p.fecK
  refine ⟨r₀, cr, tl, hcr, hr₀M, hdiv, ?_⟩; rw [hdiv] at h1; omega

private theorem hostStateAt_remote_succ_mono {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R} (hw : Devices m f d w) (p : ProtocolParams ℝ) (la : ℕ+)
    {h : H} (hne : h ≠ m.sender) (n : ℕ) :
    (∀ M, (hostStateAt (ToldConfig.ofTold m) p w la h n).rxMax = some M →
      ∃ M', (hostStateAt (ToldConfig.ofTold m) p w la h (n + 1)).rxMax = some M' ∧ M ≤ M')
    ∧ (∀ ref cr tl, (hostStateAt (ToldConfig.ofTold m) p w la h n).capRef = some (ref, cr, tl) →
        ∃ ref' cr' tl', (hostStateAt (ToldConfig.ofTold m) p w la h (n + 1)).capRef
          = some (ref', cr', tl') ∧ ref ≤ ref') := by
  set cfg := ToldConfig.ofTold m
  have hbs : 0 < cfg.capBlock := by rw [capBlock_ofTold_eq]; exact m.devBlockSize_pos none
  rcases hostStateAt_step_cases hw p la n with ⟨-, hhs_eq⟩
    | ⟨st₀, h₀, t, obs, -, -, -, -, hupd, hbr⟩
  · exact ⟨fun M hM => ⟨M, (hhs_eq h).symm ▸ hM, le_rfl⟩,
      fun r c l hcr => ⟨r, c, l, (hhs_eq h).symm ▸ hcr, le_rfl⟩⟩
  · by_cases hh : h = h₀
    · subst hh; have hupd' := hupd h; simp only [↓reduceIte] at hupd'; rw [hupd']
      rcases hbr with ⟨heq, -, -⟩ | ⟨-, hnh, hna | ⟨msg, hmsg_mem, -, rfl,
          seq, first, cr0, tl0, fr0, inf0, hmsg_eq⟩⟩
      · exact absurd heq hne
      · have hk := stepHost_fields_preserve cfg p h (hostStateAt cfg p w la h n)
          ((w.clock h).read t) (toObs obs) (toObs_ne_handed hnh) (fun _ => toObs_ne_audio hna)
        exact ⟨fun M hM => ⟨M, hk.2.2.1.trans hM, le_rfl⟩,
          fun r c l hcr => ⟨r, c, l, hk.2.2.2.trans hcr, le_rfl⟩⟩
      · have hinv := hostStateAt_capRef_invariants hw p la n
        obtain ⟨hfirst_eq, hcs⟩ := hinv.2.1 msg hmsg_mem seq first cr0 tl0 fr0 inf0 hmsg_eq
        refine ⟨fun M hM => ?_, fun r c l hcr => ?_⟩
        · obtain ⟨top, htop, -, htop_ge⟩ := (stepHost_remote_audio_basic cfg p hne
            (hostStateAt cfg p w la h n) _ msg.origin seq first cr0 tl0 fr0 inf0 _ _).1
          exact ⟨top, by simpa only [toHostEvent, toObs, hmsg_eq] using htop, htop_ge M hM⟩
        · obtain ⟨r₂, c₂, l₂, hcr₂, hr₂⟩ := (stepHost_remote_audio_inv cfg p hne
            (hostStateAt cfg p w la h n) _ msg.origin seq cr0 tl0 fr0 inf0 _ _
            (brought_div_le_of_cs p.fecK hbs hcs) (hinv.2.2 h hne)).2 r c l hcr
          exact ⟨r₂, c₂, l₂, by simpa only [toHostEvent, toObs, hmsg_eq, hfirst_eq] using hcr₂, hr₂⟩
    · have hupd' := hupd h; simp only [hh, ↓reduceIte] at hupd'; rw [hupd']
      exact ⟨fun M hM => ⟨M, hM, le_rfl⟩, fun r c l hcr => ⟨r, c, l, hcr, le_rfl⟩⟩

/-- **Monotonicity of `capRef.1` across all steps and all hosts** (`hostStateAt_capRef_mono`). -/
theorem hostStateAt_capRef_mono {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R} (hw : Devices m f d w) (p : ProtocolParams ℝ) (la : ℕ+)
    (h : H) {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) {ref₁ : ℕ} {cr₁ tl₁ : ℝ}
    (hcr₁ : (hostStateAt (ToldConfig.ofTold m) p w la h n₁).capRef = some (ref₁, cr₁, tl₁)) :
    ∃ ref₂ cr₂ tl₂, (hostStateAt (ToldConfig.ofTold m) p w la h n₂).capRef = some (ref₂, cr₂, tl₂)
      ∧ ref₁ ≤ ref₂ := by
  set cfg := ToldConfig.ofTold m; set σ := adaptiveCodedSolution cfg p
  induction hle with
  | refl => exact ⟨ref₁, cr₁, tl₁, hcr₁, le_rfl⟩
  | @step n _ ih =>
    obtain ⟨ref, cr, tl, hcr, href_le⟩ := ih
    by_cases hhs : h = m.sender
    · subst hhs
      have hinv := (hostStateAt_capRef_invariants hw p la n).1
      have hinv' := (hostStateAt_capRef_invariants hw p la (n + 1)).1
      cases hhn : (σ.states w la n).handedNext with
      | zero => rw [hinv.2.2.1 hhn] at hcr; cases hcr
      | succ b =>
        obtain ⟨cr', tl', hcr'⟩ := hinv.2.2.2 b hhn
        rw [hcr'] at hcr; injection hcr with hp; injection hp with href_eq _
        have hhn_le : (σ.states w la n).handedNext ≤ (σ.states w la (n + 1)).handedNext := by
          rcases hostStateAt_step_cases hw p la n with ⟨hst, -⟩
            | ⟨-, -, -, -, -, -, -, -, -, ⟨-, h1, -⟩ | ⟨h1, -, -⟩⟩
          · exact le_of_eq (congrArg (fun s => s.handedNext) hst).symm
          · exact h1 ▸ Nat.le_succ _
          · exact le_of_eq h1.symm
        cases hhn' : (σ.states w la (n + 1)).handedNext with
        | zero => rw [hhn, hhn'] at hhn_le; omega
        | succ b' =>
          rw [hhn, hhn'] at hhn_le; obtain ⟨cr₂, tl₂, hcr₂⟩ := hinv'.2.2.2 b' hhn'
          exact ⟨b' * cfg.capBlock, cr₂, tl₂, hcr₂,
            href_le.trans (href_eq ▸ Nat.mul_le_mul_right _ (by omega))⟩
    · obtain ⟨r₂, c₂, l₂, hcr₂, hr₂⟩ := (hostStateAt_remote_succ_mono hw p la hhs n).2 ref cr tl hcr
      exact ⟨r₂, c₂, l₂, hcr₂, href_le.trans hr₂⟩

/-- **Monotonicity of `rxMax` at every remote host `h ≠ m.sender`** (`hostStateAt_rxMax_mono`). -/
theorem hostStateAt_rxMax_mono {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R} (hw : Devices m f d w) (p : ProtocolParams ℝ) (la : ℕ+)
    {h : H} (hne : h ≠ m.sender) {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) {M₁ : ℕ}
    (hM₁ : (hostStateAt (ToldConfig.ofTold m) p w la h n₁).rxMax = some M₁) :
    ∃ M₂, (hostStateAt (ToldConfig.ofTold m) p w la h n₂).rxMax = some M₂ ∧ M₁ ≤ M₂ := by
  induction hle with
  | refl => exact ⟨M₁, hM₁, le_rfl⟩
  | @step n _ ih =>
    obtain ⟨M, hM, hM_le⟩ := ih
    obtain ⟨M', hM', hMM'⟩ := (hostStateAt_remote_succ_mono hw p la hne n).1 M hM
    exact ⟨M', hM', hM_le.trans hMM'⟩

/-- An `.audio` message carrying capture block `b_cap` arrived at host `h` before step `n`. -/
def AudioArrivedBefore (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R)
    (la : ℕ+) (h : H) (n b_cap : ℕ) : Prop :=
  ∃ ev ∈ ((adaptiveCodedSolution cfg p).states w la n).views h,
    ∃ origin first cr tl fr inf s brought stamp,
      ev.observation = .received origin (.audio b_cap first cr tl fr inf, s) brought stamp

private theorem exists_step_of_mem_views {σ : CodedSolution H R (Msg H R ℝ)} {w : World H R}
    {la : ℕ+} {h : H} {n : ℕ} {ev : Event H R (Msg H R ℝ × CodedSend)}
    (hev : ev ∈ (σ.states w la n).views h) :
    ∃ m < n, (σ.states w la (m + 1)).views h = (σ.states w la m).views h ++ [ev] := by
  induction n with
  | zero => simp [CodedSolution.states, CodedState.start, State.start] at hev
  | succ n ih =>
    obtain ⟨h₀, obs, hv, -, -⟩ := states_succ_cases σ w la n; rw [hv] at hev
    by_cases hh : h = h₀
    · subst hh; rw [Function.update_self, List.mem_append, List.mem_singleton] at hev
      rcases hev with h1 | rfl
      · obtain ⟨m, hm, heq⟩ := ih h1; exact ⟨m, Nat.lt_succ_of_lt hm, heq⟩
      · exact ⟨n, Nat.lt_succ_self n, by rw [hv, Function.update_self]⟩
    · rw [Function.update_of_ne hh] at hev
      obtain ⟨m, hm, heq⟩ := ih hev; exact ⟨m, Nat.lt_succ_of_lt hm, heq⟩

/-- **Remote `capRef` lower bound after any `.audio` arrival of block `b_cap`:**
`capRef.1 ≥ (b_cap - (p.fecK - 1)) * capBlock` holds unconditionally at every step `n`. -/
theorem hostStateAt_remote_capRef_ge_of_audioArrivedBefore {m : Told H R} {f : Member m}
    {d : Draw H R} {w : World H R} (hw : Devices m f d w) (p : ProtocolParams ℝ) (la : ℕ+)
    {h : H} (hne : h ≠ m.sender) {n b_cap : ℕ}
    (harr : AudioArrivedBefore (ToldConfig.ofTold m) p w la h n b_cap) :
    ∃ ref cr tl, (hostStateAt (ToldConfig.ofTold m) p w la h n).capRef = some (ref, cr, tl)
      ∧ (b_cap - ((p.fecK : ℕ) - 1)) * (ToldConfig.ofTold m).capBlock ≤ ref := by
  set cfg := ToldConfig.ofTold m
  obtain ⟨ev, hev, origin, first, cr0, tl0, fr0, inf0, s0, brought0, stamp0, hobs⟩ := harr
  obtain ⟨m₀, hm₀, hv_eq⟩ := exists_step_of_mem_views hev
  have hupd : hostStateAt cfg p w la h (m₀ + 1)
      = (stepHost Nat.floor Int.floor cfg p h (hostStateAt cfg p w la h m₀)
          (toHostEvent ev)).1 := by
    unfold hostStateAt; rw [hv_eq, List.map_append, List.map_singleton, runHost_concat]
  obtain ⟨M₁, hM₁, hbM₁, -⟩ := (stepHost_remote_audio_basic cfg p hne (hostStateAt cfg p w la h m₀)
    ev.reading origin b_cap first cr0 tl0 fr0 inf0 (brought0.sort (· ≤ ·)) stamp0).1
  have hM₁' : (hostStateAt cfg p w la h (m₀ + 1)).rxMax = some M₁ := by
    rw [hupd]; simpa only [toHostEvent, hobs, toObs] using hM₁
  obtain ⟨M, hM, hM₁M⟩ := hostStateAt_rxMax_mono hw p la hne (Nat.succ_le_of_lt hm₀) hM₁'
  obtain ⟨r₀, cr, tl, hcr, -, -, hMr₀⟩ := hostStateAt_remote_rxMax_capRef hw p la n hne hM
  exact ⟨r₀ * cfg.capBlock, cr, tl, hcr, Nat.mul_le_mul_right _ (by omega)⟩

/-- **Sharper remote `capRef` lower bound on in-order `.audio` arrival:** zero FEC slack
(`b_cap * capBlock ≤ ref`) when `.audio b_cap` arrives at `m₀ < n` with `rxMax.all (· ≤ b_cap)`. -/
theorem hostStateAt_remote_capRef_ge_of_inOrder_audio {m : Told H R} {f : Member m}
    {d : Draw H R} {w : World H R} (hw : Devices m f d w) (p : ProtocolParams ℝ) (la : ℕ+)
    {h : H} (hne : h ≠ m.sender) {m₀ n b_cap : ℕ} (hm₀ : m₀ < n)
    {q : ℕ} {msg : InFlight H (Msg H R ℝ × CodedSend)}
    (hq : ((adaptiveCodedSolution (ToldConfig.ofTold m) p).states w la m₀).inFlight[q]? = some msg)
    (he : earliest
      (((adaptiveCodedSolution (ToldConfig.ofTold m) p).states w la m₀).toState.key w)
      (((adaptiveCodedSolution (ToldConfig.ofTold m) p).states w la m₀).toState.due)
      = some (.arrival q))
    (hdst : msg.destination = h)
    {first cr0 tl0 fr0 inf0} (hmsg : msg.contents.1 = .audio b_cap first cr0 tl0 fr0 inf0)
    (hinOrder : (hostStateAt (ToldConfig.ofTold m) p w la h m₀).rxMax.all (· ≤ b_cap) = true) :
    ∃ ref cr tl, (hostStateAt (ToldConfig.ofTold m) p w la h n).capRef = some (ref, cr, tl)
      ∧ b_cap * (ToldConfig.ofTold m).capBlock ≤ ref := by
  set cfg := ToldConfig.ofTold m; set σ := adaptiveCodedSolution cfg p
  have hfirst_eq : first = b_cap * cfg.capBlock :=
    ((hostStateAt_capRef_invariants hw p la m₀).2.1 msg (List.mem_of_getElem? hq)
      b_cap first cr0 tl0 fr0 inf0 hmsg).1
  subst hfirst_eq
  have hstep_eq : σ.states w la (m₀ + 1)
      = ({ σ.states w la m₀ with inFlight := (σ.states w la m₀).inFlight.eraseIdx q }).handle σ w
          la h msg.arrival (.received msg.origin msg.contents ((σ.states w la m₀).brought msg)
            ((w.clock h).read msg.reached)) := by
    show (σ.states w la m₀).step σ w la = _
    unfold CodedState.step; rw [he]; dsimp only; rw [hq]; dsimp only; rw [hdst]
  have hupd : hostStateAt cfg p w la h (m₀ + 1)
      = (stepHost Nat.floor Int.floor cfg p h (hostStateAt cfg p w la h m₀)
          (toHostEvent ⟨(w.clock h).read msg.arrival, .received msg.origin msg.contents
            ((σ.states w la m₀).brought msg) ((w.clock h).read msg.reached)⟩)).1 := by
    unfold hostStateAt
    rw [hstep_eq, handle_views_eq, Function.update_self, List.map_append, List.map_singleton,
      runHost_concat]
  have hcr_m1 : (hostStateAt cfg p w la h (m₀ + 1)).capRef
      = some (b_cap * cfg.capBlock, cr0, tl0) := by
    rw [hupd]; simpa only [toHostEvent, toObs, hmsg] using
      (stepHost_remote_audio_basic cfg p hne (hostStateAt cfg p w la h m₀)
        ((w.clock h).read msg.arrival) msg.origin b_cap (b_cap * cfg.capBlock) cr0 tl0 fr0 inf0
        (((σ.states w la m₀).brought msg).sort (· ≤ ·)) ((w.clock h).read msg.reached)).2 hinOrder
  exact hostStateAt_capRef_mono hw p la h (Nat.succ_le_of_lt hm₀) hcr_m1

omit [DecidableEq H] in
private theorem refAge_of_capRef_ge {w : World H R} {r : Fin R} {k ref lo : ℕ}
    {cr : Option (ℕ × ℝ × ℝ)} {refRead tgt : ℝ} (hcap : cr = some (ref, refRead, tgt))
    (hge : ∃ ref' cr' tl', cr = some (ref', cr', tl') ∧ lo ≤ ref') :
    lo ≤ ref ∧ (w.speaker r).out k - w.source.capture ref
      ≤ (w.speaker r).out k - w.source.capture lo := by
  obtain ⟨_, _, _, hcr', hle⟩ := hge; rw [hcr'] at hcap
  injection hcap with hp; injection hp with href_eq _; rw [href_eq] at hle
  exact ⟨hle, sub_le_sub_left (w.source.capture_strictMono.monotone hle) _⟩

/-- **Local reference-age bound (`algo_refAge_le_of_delivered_local`):** when `w.host r = m.sender`
and `b_cap < handedNext`, `b_cap * capBlock ≤ ref` and reference age is bounded accordingly. -/
theorem algo_refAge_le_of_delivered_local [Fintype H] {m : Told H R} {f : Member m}
    {d : Draw H R} {w : World H R} (hw : Devices m f d w) (la : ℕ+) (c : Weights)
    (u adaptTime : ℝ) {r : Fin R} (hloc : w.host r = m.sender) {n b_cap k ref : ℕ}
    {refRead tgt : ℝ}
    (hhand : b_cap < ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n).handedNext)
    (hcap : (hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
      (w.host r) n).capRef = some (ref, refRead, tgt)) :
    b_cap * (ToldConfig.ofTold m).capBlock ≤ ref
      ∧ (w.speaker r).out k - w.source.capture ref
          ≤ (w.speaker r).out k - w.source.capture (b_cap * (ToldConfig.ofTold m).capBlock) := by
  set p := paramsOfTold m la c u adaptTime; unfold adaptiveCodedSolutionOfTold at hhand
  cases hhn : ((adaptiveCodedSolution (ToldConfig.ofTold m) p).states w la n).handedNext with
  | zero => rw [hhn] at hhand; omega
  | succ b' =>
    rw [hhn] at hhand; obtain ⟨cr', tl', hcr'⟩ := hostStateAt_sender_capRef_eq hw p la hhn
    exact refAge_of_capRef_ge (hloc ▸ hcap) ⟨_, cr', tl', hcr', Nat.mul_le_mul_right _ (by omega)⟩

/-- **Remote reference-age bound (`algo_refAge_le_of_delivered_remote`):** when
`w.host r ≠ m.sender` and `.audio b_cap` arrived at `w.host r` before step `n`,
`(b_cap - (p.fecK - 1)) * capBlock ≤ ref` and reference age is bounded accordingly. -/
theorem algo_refAge_le_of_delivered_remote [Fintype H] {m : Told H R} {f : Member m}
    {d : Draw H R} {w : World H R} (hw : Devices m f d w) (la : ℕ+) (c : Weights)
    (u adaptTime : ℝ) {r : Fin R} (hrem : w.host r ≠ m.sender) {n b_cap k ref : ℕ}
    {refRead tgt : ℝ}
    (harr : AudioArrivedBefore (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
      (w.host r) n b_cap)
    (hcap : (hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
      (w.host r) n).capRef = some (ref, refRead, tgt)) :
    let p := paramsOfTold m la c u adaptTime
    (b_cap - ((p.fecK : ℕ) - 1)) * (ToldConfig.ofTold m).capBlock ≤ ref
      ∧ (w.speaker r).out k - w.source.capture ref
          ≤ (w.speaker r).out k
            - w.source.capture ((b_cap - ((p.fecK : ℕ) - 1)) * (ToldConfig.ofTold m).capBlock) :=
  refAge_of_capRef_ge hcap
    (hostStateAt_remote_capRef_ge_of_audioArrivedBefore hw _ la hrem harr)

/-- **In-order remote reference-age bound (`algo_refAge_le_of_delivered_remote_inOrder`):** zero
FEC slack (`b_cap * capBlock ≤ ref`) when `.audio b_cap` arrived in order. -/
theorem algo_refAge_le_of_delivered_remote_inOrder [Fintype H] {m : Told H R} {f : Member m}
    {d : Draw H R} {w : World H R} (hw : Devices m f d w) (la : ℕ+) (c : Weights)
    (u adaptTime : ℝ) {r : Fin R} (hrem : w.host r ≠ m.sender) {m₀ n b_cap k ref : ℕ}
    {refRead tgt : ℝ} (hm₀ : m₀ < n) {q : ℕ} {msg : InFlight H (Msg H R ℝ × CodedSend)}
    (hq : ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la m₀).inFlight[q]?
      = some msg)
    (he : earliest
      (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la m₀).toState.key w)
      (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la m₀).toState.due)
      = some (.arrival q))
    (hdst : msg.destination = w.host r)
    {first cr0 tl0 fr0 inf0} (hmsg : msg.contents.1 = .audio b_cap first cr0 tl0 fr0 inf0)
    (hinOrder : (hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
      (w.host r) m₀).rxMax.all (· ≤ b_cap) = true)
    (hcap : (hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
      (w.host r) n).capRef = some (ref, refRead, tgt)) :
    b_cap * (ToldConfig.ofTold m).capBlock ≤ ref
      ∧ (w.speaker r).out k - w.source.capture ref
          ≤ (w.speaker r).out k - w.source.capture (b_cap * (ToldConfig.ofTold m).capBlock) :=
  refAge_of_capRef_ge hcap
    (hostStateAt_remote_capRef_ge_of_inOrder_audio hw _ la hrem hm₀ hq he hdst hmsg hinOrder)

omit [DecidableEq H] in
private theorem devices_capture_sub_le {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R} (hw : Devices m f d w) (hd : d.Regular f) {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) :
    w.source.capture n₂ - w.source.capture n₁
      ≤ ((n₂ - n₁ : ℕ) : ℝ) * (Real.exp m.clockTolerance / m.rate) := by
  induction hle with
  | refl => simp
  | @step k h1k ih =>
    have hstep := (devices_capture_succ_bounds hw hd k).2
    have hcast : ((k + 1 - n₁ : ℕ) : ℝ) = ((k - n₁ : ℕ) : ℝ) + 1 := by
      rw [Nat.sub_add_comm h1k]; push_cast; ring
    rw [hcast]; linarith

/-- **Unified reference-age bound at `stepAsked` (`algo_refAge_le_of_delivered`):** for any local
or remote speaker `r` on a regular `Devices` world, bounds `(w.speaker r).out k - w.source.capture
ref` by `(w.speaker r).out k - w.source.capture (b_cap * capBlock)` plus at most
`((p.fecK - 1) : ℝ) * capBlockSpanHi m`. -/
theorem algo_refAge_le_of_delivered [Fintype H] {m : Told H R} {f : Member m}
    {d : Draw H R} {w : World H R} (hw : Devices m f d w) (hd : d.Regular f)
    (la : ℕ+) (c : Weights) (u adaptTime : ℝ) {r : Fin R} {n b_cap k ref : ℕ}
    {refRead tgt : ℝ}
    (hdeliv : (w.host r = m.sender
        ∧ b_cap < ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n).handedNext)
      ∨ (w.host r ≠ m.sender
        ∧ AudioArrivedBefore (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
            (w.host r) n b_cap))
    (hcap : (hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
      (w.host r) n).capRef = some (ref, refRead, tgt)) :
    let p := paramsOfTold m la c u adaptTime
    (b_cap - ((p.fecK : ℕ) - 1)) * (ToldConfig.ofTold m).capBlock ≤ ref
      ∧ (w.speaker r).out k - w.source.capture ref
          ≤ ((w.speaker r).out k - w.source.capture (b_cap * (ToldConfig.ofTold m).capBlock))
            + (((p.fecK : ℕ) - 1 : ℕ) : ℝ) * capBlockSpanHi m := by
  intro p
  rcases hdeliv with ⟨hloc, hhand⟩ | ⟨hrem, harr⟩
  · obtain ⟨hle, hage⟩ := algo_refAge_le_of_delivered_local hw la c u adaptTime hloc hhand hcap
    exact ⟨(Nat.mul_le_mul_right _ (Nat.sub_le b_cap _)).trans hle,
      hage.trans (le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg _) (capBlockSpanHi_pos m).le))⟩
  · obtain ⟨hle, hage⟩ := algo_refAge_le_of_delivered_remote hw la c u adaptTime hrem harr hcap
    refine ⟨hle, hage.trans ?_⟩
    have hsub_le : b_cap * (ToldConfig.ofTold m).capBlock
        - (b_cap - ((p.fecK : ℕ) - 1)) * (ToldConfig.ofTold m).capBlock
        ≤ ((p.fecK : ℕ) - 1) * m.devBlockSize none := by
      rw [← Nat.sub_mul, capBlock_ofTold_eq]; exact Nat.mul_le_mul_right _ (by omega)
    have hcast : ((b_cap * (ToldConfig.ofTold m).capBlock
        - (b_cap - ((p.fecK : ℕ) - 1)) * (ToldConfig.ofTold m).capBlock : ℕ) : ℝ)
        ≤ (((p.fecK : ℕ) - 1 : ℕ) : ℝ) * (m.devBlockSize none : ℝ) := by exact_mod_cast hsub_le
    have hgap : w.source.capture (b_cap * (ToldConfig.ofTold m).capBlock)
        - w.source.capture ((b_cap - ((p.fecK : ℕ) - 1)) * (ToldConfig.ofTold m).capBlock)
        ≤ (((p.fecK : ℕ) - 1 : ℕ) : ℝ) * capBlockSpanHi m :=
      (devices_capture_sub_le hw hd (Nat.mul_le_mul_right _ (Nat.sub_le b_cap _))).trans
        ((mul_le_mul_of_nonneg_right hcast
          (div_nonneg (Real.exp_pos _).le m.rate_pos.le)).trans_eq (by unfold capBlockSpanHi; ring))
    linarith

/-- **Unconditional sample-latency nonnegativity (`algo_sampleLatency_nonneg`):** for ANY played
sample `plays w la r k = some x` on ANY world `w`, `0 ≤ (w.speaker r).out k - w.captured x`,
purely from `CodedSolution` causality (zero `RefAge` or `Devices` hypothesis). -/
theorem algo_sampleLatency_nonneg [Fintype H] (m : Told H R) (w : World H R) (la : ℕ+)
    (c : Weights) (u adaptTime : ℝ) {r : Fin R} {k : ℕ} {x : ℝ}
    (hx : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x) :
    0 ≤ (w.speaker r).out k - w.captured x :=
  sub_nonneg.mpr (codedSolution_plays_causal _ w la hx).2.le

/-- **Strict sample-latency positivity and frame-position nonnegativity**
(`algo_sampleLatency_pos`): `0 ≤ x` and `0 < (w.speaker r).out k - w.captured x`. -/
theorem algo_sampleLatency_pos [Fintype H] (m : Told H R) (w : World H R) (la : ℕ+)
    (c : Weights) (u adaptTime : ℝ) {r : Fin R} {k : ℕ} {x : ℝ}
    (hx : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x) :
    0 ≤ x ∧ 0 < (w.speaker r).out k - w.captured x :=
  ⟨(codedSolution_plays_causal _ w la hx).1, sub_pos.mpr (codedSolution_plays_causal _ w la hx).2⟩

end CapRefProgress

/-! ## Section 2 — Exponential-Tail `L¹`/`L²`/`L⁴` Moments, Rare-Event Cauchy–Schwarz,
and `DeliveryAgeTail` Instantiations -/

section ExpTailMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Transparent bundle of `L¹`/`L²`/`L⁴` integrability, moment bounds, and rare-event
Cauchy–Schwarz bounds for a nonnegative random variable with zero-threshold exponential tail
`(C, α)`. Because this is a reducible `abbrev`, callers may destructure all 7 conjuncts directly. -/
abbrev ExpTailMomentBounds (P : Measure Ω) (X : Ω → ℝ) (C α : ℝ) : Prop :=
  Integrable X P ∧ Integrable (fun ω => X ω ^ 2) P ∧ Integrable (fun ω => X ω ^ 4) P
    ∧ ∫ ω, X ω ∂P ≤ C / α ∧ ∫ ω, X ω ^ 2 ∂P ≤ 2 * C / α ^ 2 ∧ ∫ ω, X ω ^ 4 ∂P ≤ 192 * C / α ^ 4
    ∧ ∀ {E : Set Ω}, MeasurableSet E →
        ∫ ω in E, X ω ∂P ≤ Real.sqrt ((2 * C / α ^ 2) * (P E).toReal)
          ∧ ∫ ω in E, X ω ^ 2 ∂P ≤ Real.sqrt ((192 * C / α ^ 4) * (P E).toReal)

private theorem integrable_and_integral_of_lintegral {f : Ω → ℝ} (hf : AEMeasurable f P)
    (hf0 : ∀ᵐ ω ∂P, 0 ≤ f ω) {B : ℝ} (hB : 0 ≤ B)
    (hle : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≤ ENNReal.ofReal B) :
    Integrable f P ∧ ∫ ω, f ω ∂P ≤ B := by
  have hint : Integrable f P := ⟨hf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hf0).2 (lt_of_le_of_lt hle ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint hf0] at hle
  exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff hB).1 hle⟩

/-- **`L¹` `lintegral` bound from an exponential tail beyond `s₀ ≥ 0`.** -/
theorem lintegral_ofReal_le_of_expTail [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) {s₀ C θ : ℝ} (hs₀ : 0 ≤ s₀) (hC : 0 ≤ C) (hθ : 0 < θ)
    (htail : ∀ s ≥ s₀, P {ω | s < X ω} ≤ ENNReal.ofReal (C * Real.exp (-θ * s))) :
    ∫⁻ ω, ENNReal.ofReal (X ω) ∂P ≤ ENNReal.ofReal (s₀ + C / θ * Real.exp (-θ * s₀)) :=
  calc ∫⁻ ω, ENNReal.ofReal (X ω) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal s₀ + ENNReal.ofReal (max 0 (X ω - s₀))) ∂P :=
        lintegral_mono fun ω => by
          rw [← ENNReal.ofReal_add hs₀ (le_max_left _ _)]
          exact ENNReal.ofReal_le_ofReal (by linarith [le_max_right 0 (X ω - s₀)])
    _ = ENNReal.ofReal s₀ + ∫⁻ ω, ENNReal.ofReal (max 0 (X ω - s₀)) ∂P := by
        rw [lintegral_add_left' aemeasurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal s₀ + ENNReal.ofReal (C / θ * Real.exp (-θ * s₀)) :=
        add_le_add le_rfl (lintegral_posSub_le_of_expTail hX hC hθ htail)
    _ = ENNReal.ofReal (s₀ + C / θ * Real.exp (-θ * s₀)) :=
        (ENNReal.ofReal_add hs₀ (by positivity)).symm

/-- **Integrability (`L¹`) from an exponential tail beyond `s₀ ≥ 0`.** -/
theorem integrable_of_expTail [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω) {s₀ C θ : ℝ} (hs₀ : 0 ≤ s₀) (hC : 0 ≤ C) (hθ : 0 < θ)
    (htail : ∀ s ≥ s₀, P {ω | s < X ω} ≤ ENNReal.ofReal (C * Real.exp (-θ * s))) :
    Integrable X P :=
  (integrable_and_integral_of_lintegral hX hX0 (by positivity)
    (lintegral_ofReal_le_of_expTail hX hs₀ hC hθ htail)).1

/-- **Explicit `L¹` Bochner bound:** `∫ ω, X ω ∂P ≤ s₀ + C / θ * exp (-θ * s₀)`. -/
theorem integral_le_of_expTail [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω) {s₀ C θ : ℝ} (hs₀ : 0 ≤ s₀) (hC : 0 ≤ C) (hθ : 0 < θ)
    (htail : ∀ s ≥ s₀, P {ω | s < X ω} ≤ ENNReal.ofReal (C * Real.exp (-θ * s))) :
    ∫ ω, X ω ∂P ≤ s₀ + C / θ * Real.exp (-θ * s₀) :=
  (integrable_and_integral_of_lintegral hX hX0 (by positivity)
    (lintegral_ofReal_le_of_expTail hX hs₀ hC hθ htail)).2

/-- Simplified `L¹` bound `∫ ω, X ω ∂P ≤ s₀ + C / θ`. -/
theorem integral_le_of_expTail_simple [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω) {s₀ C θ : ℝ} (hs₀ : 0 ≤ s₀) (hC : 0 ≤ C) (hθ : 0 < θ)
    (htail : ∀ s ≥ s₀, P {ω | s < X ω} ≤ ENNReal.ofReal (C * Real.exp (-θ * s))) :
    ∫ ω, X ω ∂P ≤ s₀ + C / θ := by
  have hexp : Real.exp (-θ * s₀) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 := integral_le_of_expTail hX hX0 hs₀ hC hθ htail
  have h2 := mul_le_of_le_one_right (div_nonneg hC hθ.le) hexp; linarith

/-- **`L²` `lintegral` bound from an exponential tail beyond `s₀ ≥ 0`.** -/
theorem lintegral_ofReal_sq_le_of_expTail [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω) {s₀ C θ : ℝ} (hs₀ : 0 ≤ s₀) (hC : 0 ≤ C)
    (hθ : 0 < θ) (htail : ∀ s ≥ s₀, P {ω | s < X ω} ≤ ENNReal.ofReal (C * Real.exp (-θ * s))) :
    ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P
      ≤ ENNReal.ofReal (s₀ ^ 2 + 2 * C * (s₀ / θ + 1 / θ ^ 2) * Real.exp (-θ * s₀)) := by
  have hm1 : AEMeasurable (fun ω => ENNReal.ofReal (max 0 (X ω - s₀))) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (aemeasurable_const.max (hX.sub_const s₀))
  have hpt : (fun ω => ENNReal.ofReal (X ω ^ 2))
      ≤ᵐ[P] fun ω => ENNReal.ofReal (s₀ ^ 2)
        + (ENNReal.ofReal (2 * s₀) * ENNReal.ofReal (max 0 (X ω - s₀))
          + ENNReal.ofReal ((max 0 (X ω - s₀)) ^ 2)) := by
    filter_upwards [hX0] with ω hω0
    have hy0 : 0 ≤ max 0 (X ω - s₀) := le_max_left _ _
    rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ 2 * s₀),
      ← ENNReal.ofReal_add (by positivity) (sq_nonneg _),
      ← ENNReal.ofReal_add (sq_nonneg s₀) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [le_max_right 0 (X ω - s₀)])
  calc ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (s₀ ^ 2)
          + (ENNReal.ofReal (2 * s₀) * ENNReal.ofReal (max 0 (X ω - s₀))
            + ENNReal.ofReal ((max 0 (X ω - s₀)) ^ 2))) ∂P := lintegral_mono_ae hpt
    _ = ENNReal.ofReal (s₀ ^ 2)
          + (ENNReal.ofReal (2 * s₀) * (∫⁻ ω, ENNReal.ofReal (max 0 (X ω - s₀)) ∂P)
            + ∫⁻ ω, ENNReal.ofReal ((max 0 (X ω - s₀)) ^ 2) ∂P) := by
        rw [lintegral_add_left' aemeasurable_const, lintegral_add_left' (hm1.const_mul _),
          lintegral_const, measure_univ, mul_one, lintegral_const_mul'' _ hm1]
    _ ≤ ENNReal.ofReal (s₀ ^ 2)
          + (ENNReal.ofReal (2 * s₀) * ENNReal.ofReal (C / θ * Real.exp (-θ * s₀))
            + ENNReal.ofReal (2 * C / θ ^ 2 * Real.exp (-θ * s₀))) :=
        add_le_add le_rfl (add_le_add
          (mul_le_mul_right (lintegral_posSub_le_of_expTail hX hC hθ htail) _)
          (lintegral_posSub_sq_le_of_expTail hX hC hθ htail))
    _ = ENNReal.ofReal (s₀ ^ 2 + 2 * C * (s₀ / θ + 1 / θ ^ 2) * Real.exp (-θ * s₀)) := by
        rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ 2 * s₀),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (sq_nonneg s₀) (by positivity)]; congr 1; ring

/-- **Square integrability (`L²`) from an exponential tail beyond `s₀ ≥ 0`.** -/
theorem integrable_sq_of_expTail [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω) {s₀ C θ : ℝ} (hs₀ : 0 ≤ s₀) (hC : 0 ≤ C) (hθ : 0 < θ)
    (htail : ∀ s ≥ s₀, P {ω | s < X ω} ≤ ENNReal.ofReal (C * Real.exp (-θ * s))) :
    Integrable (fun ω => X ω ^ 2) P :=
  (integrable_and_integral_of_lintegral (hX.pow_const 2) (Eventually.of_forall fun _ => sq_nonneg _)
    (by positivity) (lintegral_ofReal_sq_le_of_expTail hX hX0 hs₀ hC hθ htail)).1

/-- **Explicit `L²` Bochner bound:**
`∫ ω, X ω ^ 2 ∂P ≤ s₀ ^ 2 + 2 * C * (s₀ / θ + 1 / θ ^ 2) * exp (-θ * s₀)`. -/
theorem integral_sq_le_of_expTail [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω) {s₀ C θ : ℝ} (hs₀ : 0 ≤ s₀) (hC : 0 ≤ C) (hθ : 0 < θ)
    (htail : ∀ s ≥ s₀, P {ω | s < X ω} ≤ ENNReal.ofReal (C * Real.exp (-θ * s))) :
    ∫ ω, X ω ^ 2 ∂P ≤ s₀ ^ 2 + 2 * C * (s₀ / θ + 1 / θ ^ 2) * Real.exp (-θ * s₀) :=
  (integrable_and_integral_of_lintegral (hX.pow_const 2) (Eventually.of_forall fun _ => sq_nonneg _)
    (by positivity) (lintegral_ofReal_sq_le_of_expTail hX hX0 hs₀ hC hθ htail)).2

private theorem integral_pow_three_mul_exp_neg_Ioi {θ : ℝ} (hθ : 0 < θ) :
    ∫ s in Set.Ioi (0 : ℝ), s ^ 3 * Real.exp (-θ * s) = 6 / θ ^ 4 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 4) (by norm_num) hθ
  have hgam : Real.Gamma (4 : ℝ) = 6 := by
    have h1 := Real.Gamma_nat_eq_factorial 3
    rw [show ((3 : ℕ) : ℝ) + 1 = 4 by norm_num] at h1; rw [h1]; norm_num [Nat.factorial]
  have hpow : ∀ s : ℝ, s ^ (3 : ℝ) = s ^ (3 : ℕ) := fun s => Real.rpow_natCast s 3
  have h4pow : (1 / θ) ^ (4 : ℝ) = (1 / θ) ^ (4 : ℕ) := Real.rpow_natCast (1 / θ) 4
  simp only [show (4 : ℝ) - 1 = 3 by norm_num, hgam, hpow, h4pow] at h
  calc ∫ s in Set.Ioi (0 : ℝ), s ^ 3 * Real.exp (-θ * s)
      = ∫ s in Set.Ioi (0 : ℝ), s ^ 3 * Real.exp (-(θ * s)) := by simp only [neg_mul]
    _ = (1 / θ) ^ 4 * 6 := h
    _ = 6 / θ ^ 4 := by ring

/-- **Fourth moment of an exponential tail excess** (layer-cake with weight `4 s³`):
`E [max 0 (X - s₀) ^ 4] ≤ (24 C / θ⁴) exp (-θ s₀)`. -/
theorem lintegral_posSub_pow_four_le_of_expTail {X : Ω → ℝ} (hX : AEMeasurable X P) {s₀ C θ : ℝ}
    (hC : 0 ≤ C) (hθ : 0 < θ)
    (htail : ∀ s ≥ s₀, P {ω | s < X ω} ≤ ENNReal.ofReal (C * Real.exp (-θ * s))) :
    ∫⁻ ω, ENNReal.ofReal ((max 0 (X ω - s₀)) ^ 4) ∂P
      ≤ ENNReal.ofReal (24 * C / θ ^ 4 * Real.exp (-θ * s₀)) := by
  have hnn : 0 ≤ᵐ[P] fun ω => max 0 (X ω - s₀) := Eventually.of_forall fun _ => le_max_left _ _
  have hm : AEMeasurable (fun ω => max 0 (X ω - s₀)) P := aemeasurable_const.max (hX.sub_const s₀)
  rw [show (fun ω => ENNReal.ofReal ((max 0 (X ω - s₀)) ^ 4))
      = fun ω => ENNReal.ofReal (∫ s in (0 : ℝ)..max 0 (X ω - s₀), 4 * s ^ 3) from
      funext fun ω => by rw [intervalIntegral.integral_const_mul, integral_pow]; congr 1; ring,
    lintegral_comp_eq_lintegral_meas_lt_mul (g := fun s => 4 * s ^ 3) P hnn hm
      (fun t _ => (continuous_const.mul (continuous_pow 3)).intervalIntegrable 0 t)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s (hs : (0 : ℝ) < s) => by
        positivity))]
  have hint0 : IntegrableOn (fun s : ℝ => s ^ 3 * Real.exp (-θ * s)) (Set.Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 3) (p := 1) (b := θ) (by norm_num)
      one_pos hθ
    have hpow : ∀ s : ℝ, s ^ (3 : ℝ) = s ^ (3 : ℕ) := fun s => Real.rpow_natCast s 3
    simpa only [hpow, Real.rpow_one] using h
  have hnn' : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun s => 4 * C * Real.exp (-θ * s₀) * (s ^ 3 * Real.exp (-θ * s)) :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s (hs : (0 : ℝ) < s) => by
      positivity)
  calc ∫⁻ s in Set.Ioi 0, P {ω | s < max 0 (X ω - s₀)} * ENNReal.ofReal (4 * s ^ 3)
      ≤ ∫⁻ s in Set.Ioi 0,
          ENNReal.ofReal (4 * C * Real.exp (-θ * s₀) * (s ^ 3 * Real.exp (-θ * s))) :=
        setLIntegral_mono' measurableSet_Ioi fun s (hs : (0 : ℝ) < s) =>
          (mul_le_mul_left (measure_lt_posSub_le_of_expTail htail hs) _).trans_eq
            (by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring)
    _ = ENNReal.ofReal (∫ s in Set.Ioi 0,
          4 * C * Real.exp (-θ * s₀) * (s ^ 3 * Real.exp (-θ * s))) :=
        (ofReal_integral_eq_lintegral_ofReal (hint0.const_mul _) hnn').symm
    _ = ENNReal.ofReal (24 * C / θ ^ 4 * Real.exp (-θ * s₀)) := by
        rw [integral_const_mul, integral_pow_three_mul_exp_neg_Ioi hθ]; congr 1; ring

/-- **`L⁴` `lintegral` bound from an exponential tail beyond `s₀ ≥ 0`.** -/
theorem lintegral_ofReal_pow_four_le_of_expTail [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω) {s₀ C θ : ℝ}
    (_hs₀ : 0 ≤ s₀) (hC : 0 ≤ C) (hθ : 0 < θ)
    (htail : ∀ s ≥ s₀, P {ω | s < X ω} ≤ ENNReal.ofReal (C * Real.exp (-θ * s))) :
    ∫⁻ ω, ENNReal.ofReal (X ω ^ 4) ∂P
      ≤ ENNReal.ofReal (8 * s₀ ^ 4 + 192 * C / θ ^ 4 * Real.exp (-θ * s₀)) := by
  have hm4 : AEMeasurable (fun ω => ENNReal.ofReal ((max 0 (X ω - s₀)) ^ 4)) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((aemeasurable_const.max (hX.sub_const s₀)).pow_const 4)
  have hpt : (fun ω => ENNReal.ofReal (X ω ^ 4))
      ≤ᵐ[P] fun ω => ENNReal.ofReal (8 * s₀ ^ 4)
        + ENNReal.ofReal 8 * ENNReal.ofReal ((max 0 (X ω - s₀)) ^ 4) := by
    filter_upwards [hX0] with ω hω0
    set y := max 0 (X ω - s₀); have hy0 : 0 ≤ y := le_max_left _ _
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (s₀ + y) ^ 2 ≤ 2 * (s₀ ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (s₀ - y)]
    have h2 : (s₀ ^ 2 + y ^ 2) ^ 2 ≤ 2 * (s₀ ^ 4 + y ^ 4) := by
      nlinarith [sq_nonneg (s₀ ^ 2 - y ^ 2)]
    have h3 := pow_le_pow_left₀ hω0 (by linarith [le_max_right 0 (X ω - s₀)] : X ω ≤ s₀ + y) 4
    have h4 := pow_le_pow_left₀ (sq_nonneg (s₀ + y)) h1 2
    nlinarith [show (s₀ + y) ^ 4 = ((s₀ + y) ^ 2) ^ 2 by ring]
  calc ∫⁻ ω, ENNReal.ofReal (X ω ^ 4) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (8 * s₀ ^ 4)
          + ENNReal.ofReal 8 * ENNReal.ofReal ((max 0 (X ω - s₀)) ^ 4)) ∂P := lintegral_mono_ae hpt
    _ = ENNReal.ofReal (8 * s₀ ^ 4)
          + ENNReal.ofReal 8 * ∫⁻ ω, ENNReal.ofReal ((max 0 (X ω - s₀)) ^ 4) ∂P := by
        rw [lintegral_add_left' aemeasurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul'' _ hm4]
    _ ≤ ENNReal.ofReal (8 * s₀ ^ 4)
          + ENNReal.ofReal 8 * ENNReal.ofReal (24 * C / θ ^ 4 * Real.exp (-θ * s₀)) :=
        add_le_add le_rfl
          (mul_le_mul_right (lintegral_posSub_pow_four_le_of_expTail hX hC hθ htail) _)
    _ = ENNReal.ofReal (8 * s₀ ^ 4 + 192 * C / θ ^ 4 * Real.exp (-θ * s₀)) := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- **`L⁴` integrability from an exponential tail beyond `s₀ ≥ 0`.** -/
theorem integrable_pow_four_of_expTail [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω) {s₀ C θ : ℝ} (hs₀ : 0 ≤ s₀) (hC : 0 ≤ C) (hθ : 0 < θ)
    (htail : ∀ s ≥ s₀, P {ω | s < X ω} ≤ ENNReal.ofReal (C * Real.exp (-θ * s))) :
    Integrable (fun ω => X ω ^ 4) P :=
  (integrable_and_integral_of_lintegral (hX.pow_const 4)
    (Eventually.of_forall fun _ => by positivity) (by positivity)
    (lintegral_ofReal_pow_four_le_of_expTail hX hX0 hs₀ hC hθ htail)).1

/-- **Explicit `L⁴` Bochner bound:**
`∫ ω, X ω ^ 4 ∂P ≤ 8 * s₀ ^ 4 + 192 * C / θ ^ 4 * exp (-θ * s₀)`. -/
theorem integral_pow_four_le_of_expTail [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω) {s₀ C θ : ℝ} (hs₀ : 0 ≤ s₀) (hC : 0 ≤ C) (hθ : 0 < θ)
    (htail : ∀ s ≥ s₀, P {ω | s < X ω} ≤ ENNReal.ofReal (C * Real.exp (-θ * s))) :
    ∫ ω, X ω ^ 4 ∂P ≤ 8 * s₀ ^ 4 + 192 * C / θ ^ 4 * Real.exp (-θ * s₀) :=
  (integrable_and_integral_of_lintegral (hX.pow_const 4)
    (Eventually.of_forall fun _ => by positivity) (by positivity)
    (lintegral_ofReal_pow_four_le_of_expTail hX hX0 hs₀ hC hθ htail)).2

/-- **Rare-event Cauchy–Schwarz (`setIntegral_le_sqrt_mul_prob`):**
`∫ ω in E, X ω ∂P ≤ Real.sqrt ((∫ ω, X ω ^ 2 ∂P) * (P E).toReal)`. -/
theorem setIntegral_le_sqrt_mul_prob [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX_int : Integrable X P) (hX2_int : Integrable (fun ω => X ω ^ 2) P)
    {E : Set Ω} (hE : MeasurableSet E) :
    ∫ ω in E, X ω ∂P ≤ Real.sqrt ((∫ ω, X ω ^ 2 ∂P) * (P E).toReal) := by
  set M₂ := ∫ ω, X ω ^ 2 ∂P; set pE := (P E).toReal
  have hM₂ : 0 ≤ M₂ := integral_nonneg fun _ => sq_nonneg _
  have hpE : 0 ≤ pE := ENNReal.toReal_nonneg
  have hstep : ∀ t > 0, ∫ ω in E, X ω ∂P ≤ (1 / (2 * t)) * M₂ + (t / 2) * pE := fun t ht => by
    have hpt : ∀ ω, X ω ≤ (1 / (2 * t)) * X ω ^ 2 + t / 2 := fun ω => by
      have h2t : 0 < 2 * t := by linarith
      have : 2 * t * X ω ≤ X ω ^ 2 + t ^ 2 := by nlinarith [sq_nonneg (X ω - t)]
      calc X ω = (2 * t * X ω) / (2 * t) := by field_simp [h2t.ne']
        _ ≤ (X ω ^ 2 + t ^ 2) / (2 * t) := div_le_div_of_nonneg_right this h2t.le
        _ = (1 / (2 * t)) * X ω ^ 2 + t / 2 := by field_simp [h2t.ne']
    have hint_c : IntegrableOn (fun _ : Ω => t / 2) E P :=
      integrableOn_const (hs := measure_ne_top P E)
    have hmono := setIntegral_mono_on hX_int.integrableOn
      ((hX2_int.integrableOn.const_mul _).add hint_c) hE fun ω _ => hpt ω
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add (hX2_int.integrableOn.const_mul _) hint_c, integral_const_mul,
      setIntegral_const, smul_eq_mul, Measure.real_def] at hmono
    have hmul := mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hX2_int (s := E) (Eventually.of_forall fun _ => sq_nonneg _))
      (by positivity : (0 : ℝ) ≤ 1 / (2 * t))
    linarith
  by_cases hp0 : pE = 0
  · rw [Measure.restrict_eq_zero.2
      ((ENNReal.toReal_eq_zero_iff _).1 hp0 |>.resolve_right (measure_ne_top P E)),
      integral_zero_measure]; exact Real.sqrt_nonneg _
  · have hp_pos : 0 < pE := lt_of_le_of_ne hpE (Ne.symm hp0)
    by_cases hM0 : M₂ = 0
    · rw [hM0, zero_mul, Real.sqrt_zero]; by_contra hlt; push Not at hlt
      have hbd := hstep _ (div_pos hlt hp_pos); rw [hM0, mul_zero, zero_add] at hbd
      have : (∫ ω in E, X ω ∂P) / pE / 2 * pE = (∫ ω in E, X ω ∂P) / 2 := by
        field_simp [hp_pos.ne']
      linarith
    · set t := Real.sqrt (M₂ / pE)
      have ht : 0 < t := Real.sqrt_pos.2 (div_pos (lt_of_le_of_ne hM₂ (Ne.symm hM0)) hp_pos)
      refine (hstep t ht).trans_eq ?_
      have hprod : t * pE = Real.sqrt (M₂ * pE) :=
        calc Real.sqrt (M₂ / pE) * pE
            = Real.sqrt (M₂ / pE) * Real.sqrt (pE ^ 2) := by rw [Real.sqrt_sq hpE]
          _ = Real.sqrt (M₂ / pE * pE ^ 2) := (Real.sqrt_mul (div_nonneg hM₂ hpE) _).symm
          _ = Real.sqrt (M₂ * pE) := by congr 1; field_simp [hp_pos.ne']
      have hdiv : M₂ / t = Real.sqrt (M₂ * pE) := by
        rw [show M₂ / t = t * pE by
          rw [div_eq_iff ht.ne', mul_comm, ← mul_assoc, ← sq, Real.sq_sqrt (div_nonneg hM₂ hpE),
            div_mul_cancel₀ _ hp_pos.ne'], hprod]
      calc (1 / (2 * t)) * M₂ + t / 2 * pE = (M₂ / t) / 2 + (t * pE) / 2 := by ring
        _ = Real.sqrt (M₂ * pE) := by rw [hdiv, hprod]; ring

/-- **Rare-event `L¹` Cauchy–Schwarz from an exponential tail.** -/
theorem integral_mul_indicator_le_of_expTail [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω) {s₀ C θ : ℝ} (hs₀ : 0 ≤ s₀) (hC : 0 ≤ C)
    (hθ : 0 < θ) (htail : ∀ s ≥ s₀, P {ω | s < X ω} ≤ ENNReal.ofReal (C * Real.exp (-θ * s)))
    {E : Set Ω} (hE : MeasurableSet E) :
    ∫ ω in E, X ω ∂P ≤ Real.sqrt ((∫ ω, X ω ^ 2 ∂P) * (P E).toReal)
      ∧ ∫ ω in E, X ω ∂P ≤ Real.sqrt
          ((s₀ ^ 2 + 2 * C * (s₀ / θ + 1 / θ ^ 2) * Real.exp (-θ * s₀)) * (P E).toReal) := by
  have hcs := setIntegral_le_sqrt_mul_prob (integrable_of_expTail hX hX0 hs₀ hC hθ htail)
    (integrable_sq_of_expTail hX hX0 hs₀ hC hθ htail) hE
  exact ⟨hcs, hcs.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
    (integral_sq_le_of_expTail hX hX0 hs₀ hC hθ htail) ENNReal.toReal_nonneg))⟩

/-- **Rare-event `L²` Cauchy–Schwarz from an exponential tail** (via the `L⁴` moment). -/
theorem integral_sq_mul_indicator_le_of_expTail [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω) {s₀ C θ : ℝ} (hs₀ : 0 ≤ s₀) (hC : 0 ≤ C)
    (hθ : 0 < θ) (htail : ∀ s ≥ s₀, P {ω | s < X ω} ≤ ENNReal.ofReal (C * Real.exp (-θ * s)))
    {E : Set Ω} (hE : MeasurableSet E) :
    ∫ ω in E, X ω ^ 2 ∂P ≤ Real.sqrt ((∫ ω, X ω ^ 4 ∂P) * (P E).toReal)
      ∧ ∫ ω in E, X ω ^ 2 ∂P
          ≤ Real.sqrt ((8 * s₀ ^ 4 + 192 * C / θ ^ 4 * Real.exp (-θ * s₀)) * (P E).toReal) := by
  have hsq_sq : (fun ω => (X ω ^ 2) ^ 2) = fun ω => X ω ^ 4 := funext fun ω => by ring
  have hcs := setIntegral_le_sqrt_mul_prob (integrable_sq_of_expTail hX hX0 hs₀ hC hθ htail)
    (hsq_sq.symm ▸ integrable_pow_four_of_expTail hX hX0 hs₀ hC hθ htail) hE
  rw [hsq_sq] at hcs
  exact ⟨hcs, hcs.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
    (integral_pow_four_le_of_expTail hX hX0 hs₀ hC hθ htail) ENNReal.toReal_nonneg))⟩

/-- `ℝ≥0∞` `setLIntegral` form of `integral_mul_indicator_le_of_expTail`. -/
theorem setLIntegral_ofReal_le_of_expTail [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω) {s₀ C θ : ℝ} (hs₀ : 0 ≤ s₀) (hC : 0 ≤ C)
    (hθ : 0 < θ) (htail : ∀ s ≥ s₀, P {ω | s < X ω} ≤ ENNReal.ofReal (C * Real.exp (-θ * s)))
    {E : Set Ω} (hE : MeasurableSet E) :
    ∫⁻ ω in E, ENNReal.ofReal (X ω) ∂P ≤ ENNReal.ofReal (Real.sqrt
      ((s₀ ^ 2 + 2 * C * (s₀ / θ + 1 / θ ^ 2) * Real.exp (-θ * s₀)) * (P E).toReal)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_of_expTail hX hX0 hs₀ hC hθ htail).integrableOn (s := E)) (ae_restrict_of_ae hX0)]
  exact ENNReal.ofReal_le_ofReal (integral_mul_indicator_le_of_expTail hX hX0 hs₀ hC hθ htail hE).2

/-- `ℝ≥0∞` `setLIntegral` form of `integral_sq_mul_indicator_le_of_expTail`. -/
theorem setLIntegral_ofReal_sq_le_of_expTail [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω) {s₀ C θ : ℝ} (hs₀ : 0 ≤ s₀) (hC : 0 ≤ C)
    (hθ : 0 < θ) (htail : ∀ s ≥ s₀, P {ω | s < X ω} ≤ ENNReal.ofReal (C * Real.exp (-θ * s)))
    {E : Set Ω} (hE : MeasurableSet E) :
    ∫⁻ ω in E, ENNReal.ofReal (X ω ^ 2) ∂P ≤ ENNReal.ofReal (Real.sqrt
      ((8 * s₀ ^ 4 + 192 * C / θ ^ 4 * Real.exp (-θ * s₀)) * (P E).toReal)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_sq_of_expTail hX hX0 hs₀ hC hθ htail).integrableOn (s := E))
    (ae_restrict_of_ae (Eventually.of_forall fun _ => sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal
    (integral_sq_mul_indicator_le_of_expTail hX hX0 hs₀ hC hθ htail hE).2

end ExpTailMoments

/-! ### Direct Instantiations on `DeliveryAgeTail.refAgeFrameDomReal` and `refAgeDom` -/

section StreamingInstantiations

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

private theorem moments_package_of_expTail_zero [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω) {C α : ℝ} (hC : 0 < C) (hα : 0 < α)
    (htail : ∀ s : ℝ, P {ω | s < X ω} ≤ ENNReal.ofReal (C * Real.exp (-α * s))) :
    ExpTailMomentBounds P X C α := by
  have ht0 : ∀ s ≥ (0 : ℝ), P {ω | s < X ω} ≤ ENNReal.ofReal (C * Real.exp (-α * s)) :=
    fun s _ => htail s
  have h1 : (0 : ℝ) + C / α * Real.exp (-α * 0) = C / α := by simp
  have h2 : (0 : ℝ) ^ 2 + 2 * C * (0 / α + 1 / α ^ 2) * Real.exp (-α * 0) = 2 * C / α ^ 2 := by
    simp; ring
  have h4 : 8 * (0 : ℝ) ^ 4 + 192 * C / α ^ 4 * Real.exp (-α * 0) = 192 * C / α ^ 4 := by simp
  exact ⟨integrable_of_expTail hX hX0 le_rfl hC.le hα ht0,
    integrable_sq_of_expTail hX hX0 le_rfl hC.le hα ht0,
    integrable_pow_four_of_expTail hX hX0 le_rfl hC.le hα ht0,
    h1 ▸ integral_le_of_expTail hX hX0 le_rfl hC.le hα ht0,
    h2 ▸ integral_sq_le_of_expTail hX hX0 le_rfl hC.le hα ht0,
    h4 ▸ integral_pow_four_le_of_expTail hX hX0 le_rfl hC.le hα ht0, fun {E} hE =>
    ⟨h2 ▸ (integral_mul_indicator_le_of_expTail hX hX0 le_rfl hC.le hα ht0 hE).2,
     h4 ▸ (integral_sq_mul_indicator_le_of_expTail hX hX0 le_rfl hC.le hα ht0 hE).2⟩⟩

/-- **Uniform `L¹`/`L²`/`L⁴` and rare-event Cauchy–Schwarz bounds on `refAgeFrameDomReal`**
(message numbers `Q` of the blocks that are sent, `KeptNumbers`), uniform in `n : ℕ` and `E`. -/
theorem streaming_refAgeFrameDomReal_moments [DecidableEq H] [Countable H]
    {m : Told H R} {f : Member m} {D : Ω → Draw H R} (hD : Prior m f P D) {θ M θj Mj θd Md : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : SubExpLaw (f.stormLaw m.sender) θ M) (hstS : f.stormRate m.sender * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (hjit : JitterSubExp f θj Mj) (hdev : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (maxGridLat : ℝ) (lookahead : ℕ+) (r : Fin R) {Q : ℕ → Ω → ℕ}
    (hQ : m.host r ≠ m.sender → KeptNumbers m f r P D Q)
    (hbuf : capBlockSpanHi m + quietJitterBound m θd Md
      ≤ ((m.captureBuffer - 1 : ℕ) : ℝ) * capBlockSpanLo m)
    (hQ_meas : ∀ n, AEMeasurable
      (fun ω => refAgeFrameDomReal m f maxGridLat lookahead r (fun b => Q b ω) n (D ω)) P) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ n : ℕ,
      ExpTailMomentBounds P
        (fun ω => refAgeFrameDomReal m f maxGridLat lookahead r (fun b => Q b ω) n (D ω)) C α := by
  have _ := hD.prob
  obtain ⟨C, α, hC, hα, htail⟩ := streaming_refAgeFrameDom_expTail_real hD hsub hst hsubS hstS
    hsubC hstC hjit hdev maxGridLat lookahead r hQ hbuf
  exact ⟨C, α, hC, hα, fun n => moments_package_of_expTail_zero (hQ_meas n)
    (Eventually.of_forall fun ω => refAgeFrameDomReal_nonneg m f maxGridLat lookahead r _ n (D ω))
    hC hα (htail n)⟩

/-- **Deterministic-index uniform `L¹`/`L²`/`L⁴` and rare-event Cauchy–Schwarz bounds on
`refAgeFrameDomReal`** (automatic measurability via `measurable_refAgeFrameDomReal`). -/
theorem streaming_refAgeFrameDomReal_moments_det [DecidableEq H] [Countable H]
    {m : Told H R} {f : Member m} {D : Ω → Draw H R} (hD : Prior m f P D) {θ M θj Mj θd Md : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : SubExpLaw (f.stormLaw m.sender) θ M) (hstS : f.stormRate m.sender * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (hjit : JitterSubExp f θj Mj) (hdev : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (maxGridLat : ℝ) (lookahead : ℕ+) (r : Fin R) {Q : ℕ → ℕ} (hQ_mono : ∀ b, Q b < Q (b + 1))
    (hbuf : capBlockSpanHi m + quietJitterBound m θd Md
      ≤ ((m.captureBuffer - 1 : ℕ) : ℝ) * capBlockSpanLo m) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ n : ℕ,
      ExpTailMomentBounds P (fun ω => refAgeFrameDomReal m f maxGridLat lookahead r Q n (D ω))
        C α :=
  streaming_refAgeFrameDomReal_moments hD hsub hst hsubS hstS hsubC hstC hjit hdev
    maxGridLat lookahead r (Q := fun b _ => Q b) (fun _ => KeptNumbers.of_predictable
      hD.split_swap (fun b => isPredictable_const _ _ (Q b)) (fun b _ => hQ_mono b)) hbuf fun n =>
      (measurable_refAgeFrameDomReal m f maxGridLat lookahead r Q n).comp_aemeasurable
        hD.aemeasurable

/-- **`ClusteredBurstLaw` specialization of `streaming_refAgeFrameDomReal_moments_det`.** -/
theorem streaming_refAgeFrameDomReal_moments_clusteredLinkPause_det [DecidableEq H] [Countable H]
    {m : Told H R} {f : Member m} (rate : H → H → ℝ) (hrate : ∀ i j, 0 ≤ rate i j)
    (b : H → H → ClusteredBurstLaw)
    (hload : ∀ i j, rate i j * ((∫ x, x ∂(b i j).subLaw) / (b i j).stopProb) < 1)
    {D : Ω → Draw H R} (hD : Prior m (f.withClusteredLinkPause rate hrate b hload) P D)
    {θ M θj Mj θd Md : ℝ} (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : SubExpLaw (f.stormLaw m.sender) θ M) (hstS : f.stormRate m.sender * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (hb_sub : ∀ i j, SubExpLaw (b i j).measure θ M) (hb_stab : ∀ i j, rate i j * (M - 1) ≤ θ)
    (hjit : JitterSubExp f θj Mj) (hdev : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (maxGridLat : ℝ) (lookahead : ℕ+) (r : Fin R) {Q : ℕ → ℕ}
    (hQ_mono : ∀ blk, Q blk < Q (blk + 1))
    (hbuf : capBlockSpanHi m + quietJitterBound m θd Md
      ≤ ((m.captureBuffer - 1 : ℕ) : ℝ) * capBlockSpanLo m) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ n : ℕ,
      ExpTailMomentBounds P
        (fun ω => refAgeFrameDomReal m (f.withClusteredLinkPause rate hrate b hload)
          maxGridLat lookahead r Q n (D ω)) C α :=
  streaming_refAgeFrameDomReal_moments_det hD
    (memberSubExp_withClusteredLinkPause hsub rate hrate b hload hb_sub)
    ⟨hst.host, hb_stab, hst.outage⟩ hsubS hstS hsubC hstC
    ⟨hjit.tx, hjit.rx, hjit.link, hjit.pkt⟩ hdev maxGridLat lookahead r hQ_mono hbuf

/-- **Sample-level deterministic-index uniform `L¹`/`L²`/`L⁴` and rare-event Cauchy–Schwarz bounds
on `DeliveryAgeTail.refAgeDom`** (uniform in output sample `k : ℕ`). -/
theorem streaming_refAgeDom_moments_det [DecidableEq H] [Countable H]
    {m : Told H R} {f : Member m} {D : Ω → Draw H R} (hD : Prior m f P D) {θ M θj Mj θd Md : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : SubExpLaw (f.stormLaw m.sender) θ M) (hstS : f.stormRate m.sender * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (hjit : JitterSubExp f θj Mj) (hdev : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (r : Fin R) {Q : ℕ → ℕ} (hQ_mono : ∀ b, Q b < Q (b + 1))
    (hbuf : capBlockSpanHi m + quietJitterBound m θd Md
      ≤ ((m.captureBuffer - 1 : ℕ) : ℝ) * capBlockSpanLo m) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ k : ℕ,
      ExpTailMomentBounds P (fun ω => refAgeDom m f r Q k (D ω)) C α := by
  have _ := hD.prob
  obtain ⟨C, α, hC, hα, htail⟩ := streaming_refAgeDom_expTail_det hD hsub hst hsubS hstS
    hsubC hstC hjit hdev r hQ_mono hbuf
  exact ⟨C, α, hC, hα, fun k => moments_package_of_expTail_zero
    ((measurable_refAgeDom m f r Q k).comp_aemeasurable hD.aemeasurable)
    (Eventually.of_forall fun ω => refAgeDom_nonneg m f r Q k (D ω)) hC hα (htail k)⟩

end StreamingInstantiations

end Unisono.Solutions.Adaptive
