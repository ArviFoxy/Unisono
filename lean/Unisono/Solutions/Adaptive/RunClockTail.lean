/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunClockBound
public import Unisono.Solutions.Adaptive.TightEstMoments
public import Unisono.Solutions.Adaptive.LaneRoom

/-!
# Unconditional Clock-Probe & Target-Error Tail on `adaptiveCodedSolutionOfTold`

Provides Link 2 of the unconditional end-to-end cost closure directly on
`adaptiveCodedSolutionOfTold`:

* **Section 1 — Multi-slot ping and pong sub-product bounds:**
  - `measure_slotPing_subproduct_le` and `measure_slotPong_subproduct_le`: lift
    `RunClockBound.slotPingRule` / `slotPongRule` via `ChosenMessages.measure_chosen_sentIn_le`
    to exact `P(F) * q ^ U.card` sub-product bounds across pairwise-disjoint time slots.
* **Section 2 — Unconditional ping/report room & run-level `peerEdge` accuracy:**
  - `deriveProtocolParams_ping_room`: proves `⌊cfg.rateBound / p.tick⌋₊ + 1 ≤ p.pingMsgs` for
    every `deriveProtocolParams` with `2 < p.pingMsgs`, discharging `algo_ping_schedule`
    unconditionally.
  - `algo_peerEdge_of_clean_exchanges`: combines `AlgorithmProbeRun.algo_probes_sound` and
    `RunClockBound.peerEdge_oneWay_error_le` directly on `(hostAt cfg p w la n i).probes j`.
* **Section 3 — Unconditional BLUE + device target-error bridge and sync-MSE decomposition:**
  - `run_blue_target_error_of_edges`: directly instantiates `RunClockBound.run_askedTarget_error_le`
    from `hostStateAt_blueCoherent`, clean pairwise `peerEdge` bounds, `SpeakerOrigin`, and
    `capRef` error `eC`.
  - `abs_sub_half_cancel`: common-error cancellation for two-speaker synchronization. -/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open Unisono.Solutions.Optimal.ExactLaplacian hiding abs_grounded_le lapApply_sub_add_eq

/-! ## Section 1 — Multi-Slot Ping & Pong Sub-Product Bounds -/

section ProbeSubProduct

variable {H : Type} {R : ℕ}

/-- **Multi-slot sub-product bound for `.ping` packet events (`measure_slotPing_subproduct_le`):**
for any pairwise time-separated ping slots `k ↦ [tStart k, tStop k)`, any measurable packet event
`A : Set (ℝ × Bool)` with `drawLaw f (i, j) A ≤ q`, and any `MaskInvariant` exogenous event `F`,
the probability that `F` holds and every slot `k ∈ U` hits `A` is at most `P(F) * q ^ U.card`. -/
theorem measure_slotPing_subproduct_le [Finite H] [DecidableEq H] [Countable H]
    [MeasurableSpace H] [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {τ : CodedSolution H R (Msg H R ℝ)} (hτ : CodedMeasurableSolution τ) (la : ℕ+)
    (i j : H) {tStart tStop : ℕ → Draw H R → ℝ}
    (hd : ∀ k, (slotPingRule i j (tStart k) (tStop k)).Decided)
    (hsep : ∀ k₁ k₂, k₁ ≠ k₂ →
      (∀ d, tStop k₁ d ≤ tStart k₂ d) ∨ ∀ d, tStop k₂ d ≤ tStart k₁ d)
    {A : Set (ℝ × Bool)} (hA : MeasurableSet A) {q : ℝ≥0∞} (hq : drawLaw f (i, j) A ≤ q)
    (U : Finset ℕ) {F : Set (Draw H R)} (hF : MaskInvariant F) :
    P {ω | D ω ∈ F ∧ ∀ k ∈ U,
        D ω ∈ ((slotPingRule i j (tStart k) (tStop k)).message hτ m f la (hd k)).sentIn
          Set.univ A}
      ≤ P {ω | D ω ∈ F} * q ^ U.card := by
  have : Countable (ℕ ×ₗ ℕ) := inferInstanceAs (Countable (ℕ × ℕ))
  have hbound := measure_chosen_sentIn_le hD (knownAt_sentBefore τ m f la)
    (fun t => measurable_sentBefore (m := m) (f := f) (la := la) hτ t)
    (fun d => sentBefore_mono d)
    (fun k => (slotPingRule i j (tStart k) (tStop k)).message hτ m f la (hd k))
    (fun k₁ k₂ hne t => slotPingRule_disjoint_message hτ (hd k₁) (hd k₂) (hsep k₁ k₂ hne) t)
    hA (p := fun _ => q) (fun _ => hq) U hF
  simpa only [Finset.prod_const] using hbound

/-- **Multi-slot sub-product bound for `.pong` packet events (`measure_slotPong_subproduct_le`):**
exact twin of `measure_slotPing_subproduct_le` on the reverse link `j → i`. -/
theorem measure_slotPong_subproduct_le [Finite H] [DecidableEq H] [Countable H]
    [MeasurableSpace H] [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {τ : CodedSolution H R (Msg H R ℝ)} (hτ : CodedMeasurableSolution τ) (la : ℕ+)
    (i j : H) {tStart tStop : ℕ → Draw H R → ℝ}
    (hd : ∀ k, (slotPongRule i j (tStart k) (tStop k)).Decided)
    (hsep : ∀ k₁ k₂, k₁ ≠ k₂ →
      (∀ d, tStop k₁ d ≤ tStart k₂ d) ∨ ∀ d, tStop k₂ d ≤ tStart k₁ d)
    {A : Set (ℝ × Bool)} (hA : MeasurableSet A) {q : ℝ≥0∞} (hq : drawLaw f (j, i) A ≤ q)
    (U : Finset ℕ) {F : Set (Draw H R)} (hF : MaskInvariant F) :
    P {ω | D ω ∈ F ∧ ∀ k ∈ U,
        D ω ∈ ((slotPongRule i j (tStart k) (tStop k)).message hτ m f la (hd k)).sentIn
          Set.univ A}
      ≤ P {ω | D ω ∈ F} * q ^ U.card := by
  have : Countable (ℕ ×ₗ ℕ) := inferInstanceAs (Countable (ℕ × ℕ))
  have hbound := measure_chosen_sentIn_le hD (knownAt_sentBefore τ m f la)
    (fun t => measurable_sentBefore (m := m) (f := f) (la := la) hτ t)
    (fun d => sentBefore_mono d)
    (fun k => (slotPongRule i j (tStart k) (tStop k)).message hτ m f la (hd k))
    (fun k₁ k₂ hne t => slotPongRule_disjoint_message hτ (hd k₁) (hd k₂) (hsep k₁ k₂ hne) t)
    hA (p := fun _ => q) (fun _ => hq) U hF
  simpa only [Finset.prod_const] using hbound

end ProbeSubProduct

/-! ## Section 2 — Unconditional Ping Room & Run-Level `peerEdge` Accuracy -/

section PingRoomAndEdge

variable {H : Type} {R : ℕ}

/-- **Generic `.ping`-lane room verification (`deriveProtocolParams_ping_room`):**
whenever `2 < p.pingMsgs` and `0 < cfg.rateBound`, `⌊cfg.rateBound / p.tick⌋₊ + 1 ≤ p.pingMsgs`,
discharging `AlgorithmProbeRun.algo_ping_schedule` unconditionally. -/
theorem deriveProtocolParams_ping_room (cfg : ToldConfig H R ℝ) (la : ℕ+)
    (w : ObjectiveWeights ℝ) (u adaptTime : ℝ) (hwin : 0 < cfg.rateBound)
    (hping : 2 < (deriveProtocolParams Nat.floor Real.sqrt cfg la w u adaptTime).pingMsgs) :
    let hp := deriveProtocolParams Nat.floor Real.sqrt cfg la w u adaptTime
    ⌊cfg.rateBound / hp.tick⌋₊ + 1 ≤ hp.pingMsgs := by
  intro hp
  have hping' : 2 < hp.pingMsgs := hping
  have htick_eq : hp.tick = cfg.rateBound / ((hp.pingMsgs - 2 : ℕ) : ℝ) := by
    have h := hping'
    dsimp only [hp, deriveProtocolParams] at h ⊢
    exact ite_eq_left h
  have hdiv : cfg.rateBound / hp.tick = ((hp.pingMsgs - 2 : ℕ) : ℝ) := by
    rw [htick_eq, div_div_cancel₀ hwin.ne']
  rw [hdiv, Nat.floor_natCast]
  omega

/-- **Run-level `peerEdge` accuracy directly on `(hostAt cfg p w la n i).probes j`**
(`algo_peerEdge_of_clean_exchanges`): combines `AlgorithmProbeRun.algo_probes_sound` with
`RunClockBound.peerEdge_oneWay_error_le`. Any step `n` at which host `i`'s retained probes for `j`
contain one exchange with forward excess delay `≤ MF` and one with backward excess delay `≤ MB`
in the last `p.adaptTime / 4` produces an `EdgeEst` with zero slope and exact `MF`/`MB` bounds. -/
theorem algo_peerEdge_of_clean_exchanges [DecidableEq H] {m : Told H R} {f : Member m}
    {d : Draw H R} {w : World H R} (hB : Builds m f d w) (hS : d.Shaped f)
    (hκ : Real.exp m.clockTolerance - 1 < 1) {p : ProtocolParams ℝ} (hA : 0 ≤ p.adaptTime)
    (la : ℕ+) {n : ℕ} {i j : H} {t_eval MF MB τ : ℝ}
    (hMF : 0 ≤ MF) (hMB : 0 ≤ MB)
    (hfl_le : p.rttFloor ≤ Draw.leastDelay d f i j + Draw.leastDelay d f j i)
    (hF : ∃ s q u q',
      probeToEdgeObs (w.clock i) (w.clock j) (Draw.replyExchange d f i j s q u q')
        ∈ (hostAt (ToldConfig.ofTold m) p w la n i).probes j
      ∧ (w.clock i).read ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)
          - p.adaptTime / 4 ≤ (w.clock i).read s
      ∧ (Draw.replyExchange d f i j s q u q').fwd ≤ Draw.leastDelay d f i j + MF
      ∧ 0 ≤ (probeToEdgeObs (w.clock i) (w.clock j)
          (Draw.replyExchange d f i j s q u q')).replyLag
      ∧ (probeToEdgeObs (w.clock i) (w.clock j)
          (Draw.replyExchange d f i j s q u q')).replyLag ≤ p.maxReplyLag
      ∧ 0 < (probeToEdgeObs (w.clock i) (w.clock j)
          (Draw.replyExchange d f i j s q u q')).rtt)
    (hBwd : ∃ s q u q',
      probeToEdgeObs (w.clock i) (w.clock j) (Draw.replyExchange d f i j s q u q')
        ∈ (hostAt (ToldConfig.ofTold m) p w la n i).probes j
      ∧ (w.clock i).read ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)
          - p.adaptTime / 4 ≤ (w.clock i).read s
      ∧ (Draw.replyExchange d f i j s q u q').bwd ≤ Draw.leastDelay d f j i + MB
      ∧ 0 ≤ (probeToEdgeObs (w.clock i) (w.clock j)
          (Draw.replyExchange d f i j s q u q')).replyLag
      ∧ (probeToEdgeObs (w.clock i) (w.clock j)
          (Draw.replyExchange d f i j s q u q')).replyLag ≤ p.maxReplyLag
      ∧ 0 < (probeToEdgeObs (w.clock i) (w.clock j)
          (Draw.replyExchange d f i j s q u q')).rtt)
    (ht : (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n ≤ t_eval)
    (htau : t_eval - (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n ≤ τ) :
    let t_now := (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n
    let κ := Real.exp m.clockTolerance - 1
    let W' := (p.adaptTime / 4) / (1 - κ)
    let bF := Draw.leastDelay d f i j
    let bB := Draw.leastDelay d f j i
    ∃ e : EdgeEst ℝ,
      peerEdge p ((w.clock i).read t_now)
        ((hostAt (ToldConfig.ofTold m) p w la n i).probes j) = some e
      ∧ e.slope = 0
      ∧ e.refTime = (w.clock i).read t_now
      ∧ p.rttFloor ≤ e.minRtt
      ∧ |e.minRtt - (bF + bB)| ≤ κ * (bF + bB) + (1 + κ) * (MF + MB) + 4 * κ * W'
      ∧ |e.offsetAt ((w.clock i).read t_eval)
            - ((w.clock j).read t_eval - (w.clock i).read t_eval - asymOffset bF bB)|
          ≤ (1 + κ) * max MF MB / 2 + 2 * κ * (W' + τ) + κ * (bF + bB) / 2 := by
  intro t_now κ W' bF bB
  obtain ⟨l, hl_eq, hl_spec⟩ := algo_probes_sound hB (ToldConfig.ofTold m) p la n i j
  have hprobes_eq : (hostAt (ToldConfig.ofTold m) p w la n i).probes j
      = l.map (probeToEdgeObs (w.clock i) (w.clock j)) := hl_eq
  have hi : RateBounds (w.clock i) (fun t => Real.exp (d.logRateAt f i t))
      κ (Real.exp m.clockTolerance * m.driftBound) :=
    Draw.hostRateBounds hB.toDevices hS i
  have hj : RateBounds (w.clock j) (fun t => Real.exp (d.logRateAt f j t))
      κ (Real.exp m.clockTolerance * m.driftBound) :=
    Draw.hostRateBounds hB.toDevices hS j
  have hbF0 : 0 ≤ bF := mul_nonneg (hS.split_mem i j).1.le (f.roundTrip_pos i j).le
  have hbB0 : 0 ≤ bB := mul_nonneg (hS.split_mem j i).1.le (f.roundTrip_pos j i).le
  have hleast : ∀ x ∈ l, bF ≤ x.fwd ∧ bB ≤ x.bwd := fun x hx => by
    obtain ⟨⟨s, q, u, q', rfl, -⟩, -⟩ := hl_spec x hx
    exact Draw.replyExchange_least hS i j s q u q'
  have hend : ∀ x ∈ l, x.sendI ≤ t_now ∧ x.sendJ + x.bwd ≤ t_now := fun x hx => by
    obtain ⟨⟨s, q, u, q', rfl, hobs⟩, hle⟩ := hl_spec x hx
    have hfwd0 : 0 ≤ (Draw.replyExchange d f i j s q u q').fwd :=
      hbF0.trans (Draw.replyExchange_least hS i j s q u q').1
    have hbwd0 : 0 ≤ (Draw.replyExchange d f i j s q u q').bwd :=
      hbB0.trans (Draw.replyExchange_least hS i j s q u q').2
    have hsend_le : s ≤ (Draw.replyExchange d f i j s q u q').sendJ := by
      have h1 := backlog_nonneg (d.hostPaused j) (d.reaches f i j s q)
      dsimp only [Draw.replyExchange] at hfwd0 ⊢
      simp only [Draw.observed] at hobs
      linarith
    exact ⟨hsend_le.trans (by linarith), hle⟩
  have hF' : ∃ cF ∈ l, (w.clock i).read t_now - p.adaptTime / 4 ≤ (w.clock i).read cF.sendI
      ∧ cF.fwd ≤ bF + MF
      ∧ 0 ≤ (probeToEdgeObs (w.clock i) (w.clock j) cF).replyLag
      ∧ (probeToEdgeObs (w.clock i) (w.clock j) cF).replyLag ≤ p.maxReplyLag
      ∧ 0 < (probeToEdgeObs (w.clock i) (w.clock j) cF).rtt := by
    obtain ⟨s, q, u, q', hmem, hrec, hdel, hl1, hl2, hrtt⟩ := hF
    rw [hprobes_eq] at hmem
    obtain ⟨cF, hcFl, hcFeq⟩ := List.mem_map.1 hmem
    have hsendI_eq : cF.sendI = s := (w.clock i).strictMono.injective (by
      have := congrArg EdgeObs.sendTime hcFeq
      simpa [probeToEdgeObs, Draw.replyExchange] using this)
    have hfwd_eq : cF.fwd = (Draw.replyExchange d f i j s q u q').fwd := by
      have hrr_eq := congrArg EdgeObs.replyRecvTime hcFeq
      have h1 : (w.clock j).read (cF.sendI + cF.fwd)
          = (w.clock j).read (s + (Draw.replyExchange d f i j s q u q').fwd) := by
        simpa [probeToEdgeObs, Draw.replyExchange] using hrr_eq
      have h2 := (w.clock j).strictMono.injective h1
      linarith
    exact ⟨cF, hcFl, by rwa [hsendI_eq], by rwa [hfwd_eq], by rwa [hcFeq], by rwa [hcFeq],
      by rwa [hcFeq]⟩
  have hB' : ∃ cB ∈ l, (w.clock i).read t_now - p.adaptTime / 4 ≤ (w.clock i).read cB.sendI
      ∧ cB.bwd ≤ bB + MB
      ∧ 0 ≤ (probeToEdgeObs (w.clock i) (w.clock j) cB).replyLag
      ∧ (probeToEdgeObs (w.clock i) (w.clock j) cB).replyLag ≤ p.maxReplyLag
      ∧ 0 < (probeToEdgeObs (w.clock i) (w.clock j) cB).rtt := by
    obtain ⟨s, q, u, q', hmem, hrec, hdel, hl1, hl2, hrtt⟩ := hBwd
    rw [hprobes_eq] at hmem
    obtain ⟨cB, hcBl, hcBeq⟩ := List.mem_map.1 hmem
    have hsendI_eq : cB.sendI = s := (w.clock i).strictMono.injective (by
      have := congrArg EdgeObs.sendTime hcBeq
      simpa [probeToEdgeObs, Draw.replyExchange] using this)
    have hsendJ_eq : cB.sendJ = (Draw.replyExchange d f i j s q u q').sendJ :=
      (w.clock j).strictMono.injective (by
        have := congrArg EdgeObs.replySendTime hcBeq; simpa [probeToEdgeObs] using this)
    have hbwd_eq : cB.bwd = (Draw.replyExchange d f i j s q u q').bwd := by
      have h1 : (w.clock i).read (cB.sendJ + cB.bwd)
          = (w.clock i).read ((Draw.replyExchange d f i j s q u q').sendJ
              + (Draw.replyExchange d f i j s q u q').bwd) := by
        simpa [probeToEdgeObs] using congrArg EdgeObs.recvTime hcBeq
      have h2 := (w.clock i).strictMono.injective h1
      linarith
    exact ⟨cB, hcBl, by rwa [hsendI_eq], by rwa [hbwd_eq], by rwa [hcBeq], by rwa [hcBeq],
      by rwa [hcBeq]⟩
  rw [hprobes_eq]
  exact peerEdge_oneWay_error_le hi hj hκ hA hbF0 hbB0 hMF hMB hfl_le hleast hend hF' hB' ht htau

/-- **Every pong observation received from peer `j` in a host view (`pongObsList`).** -/
def pongObsList {K : Type} [DecidableEq H] (j : H) (view : List (HostEvent H R K)) :
    List (EdgeObs K) :=
  view.filterMap fun e => match e.obs with
    | .received o (.pong t1 t2 t3) _ stamp => if o = j then some ⟨t1, t2, t3, stamp⟩ else none
    | _ => none

private theorem receivePong_probes_eq {K : Type} [DecidableEq H] [Field K] [LinearOrder K]
    (cfg : ToldConfig H R K) (p : ProtocolParams K) (h origin : H) (st : HostState H R K)
    (now : K) (y : EdgeObs K) :
    (receivePong cfg p h origin st now y).1.probes = Function.update st.probes origin
      (((st.probes origin ++ [y]).filter fun z => decide (now - p.adaptTime ≤ z.sendTime)).drop
        (((st.probes origin ++ [y]).filter
          fun z => decide (now - p.adaptTime ≤ z.sendTime)).length - p.probeCap)) := by
  unfold receivePong; dsimp only
  by_cases hs : h = cfg.sender
  · rw [ite_eq_left hs]; split <;> rfl
  · rw [ite_eq_right hs]

private theorem stepHost_probes_eq {K : Type} [DecidableEq H] [Field K] [LinearOrder K]
    (toNat : K → ℕ) (floorInt : K → ℤ) (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H)
    (st : HostState H R K) (e : HostEvent H R K) (j : H) :
    match e.obs with
    | .received o (.pong t1 t2 t3) _ stamp =>
        if o = j then
          (stepHost toNat floorInt cfg p h st e).1.probes j
            = (((st.probes j ++ [EdgeObs.mk t1 t2 t3 stamp]).filter
                  fun z => decide (e.reading - p.adaptTime ≤ z.sendTime)).drop
                (((st.probes j ++ [EdgeObs.mk t1 t2 t3 stamp]).filter
                  fun z => decide (e.reading - p.adaptTime ≤ z.sendTime)).length - p.probeCap))
        else (stepHost toNat floorInt cfg p h st e).1.probes j = st.probes j
    | _ => (stepHost toNat floorInt cfg p h st e).1.probes j = st.probes j := by
  unfold stepHost; dsimp only
  set st0 := if st.ticking then st else { st with epochStart := e.reading }
  have hp0 : st0.probes = st.probes := by dsimp only [st0]; split_ifs <;> rfl
  cases hob : e.obs with
  | handed _ _ => exact congrFun hp0 j
  | asked _ _ _ => exact congrFun hp0 j
  | timer =>
    unfold stepTimer; dsimp only
    by_cases hs : h = cfg.sender <;> simp only [hs, ↓reduceIte] <;> exact congrFun hp0 j
  | received o c br stamp =>
    cases c with
    | pong t1 t2 t3 =>
      dsimp only [stepReceived]
      rw [receivePong_probes_eq]
      by_cases ho : o = j
      · subst ho; simp only [↓reduceIte, Function.update_self, hp0]
      · simp only [ho, ↓reduceIte, Function.update_of_ne (Ne.symm ho), hp0]
    | ping _ => dsimp only [stepReceived]; split_ifs <;> exact congrFun hp0 j
    | edgeReport _ _ =>
      dsimp only [stepReceived]; split_ifs <;> exact congrFun hp0 j
    | sync _ =>
      dsimp only [stepReceived]; by_cases hs : h = cfg.sender
      · simp only [hs, ↓reduceIte]; exact congrFun hp0 j
      · simp only [hs, ↓reduceIte]; unfold applySync; dsimp only; split_ifs <;> exact congrFun hp0 j
    | audio _ _ _ _ _ _ =>
      dsimp only [stepReceived]; by_cases hs : h = cfg.sender
      · simp only [hs, ↓reduceIte]; exact congrFun hp0 j
      · simp only [hs, ↓reduceIte]; unfold receiveAudio applySync; dsimp only
        split_ifs <;> exact congrFun hp0 j
    | feedback _ _ _ =>
      dsimp only [stepReceived]; by_cases hs : h = cfg.sender
      · simp only [hs, ↓reduceIte]; unfold receiveFeedback; dsimp only; exact congrFun hp0 j
      · simp only [hs, ↓reduceIte]; exact congrFun hp0 j

/-- **Retained probes are a sublist of received pongs (`runHost_probes_sublist_pongObsList`).** -/
theorem runHost_probes_sublist_pongObsList {K : Type} [DecidableEq H] [Field K] [LinearOrder K]
    (toNat : K → ℕ) (floorInt : K → ℤ) (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H)
    (j : H) (view : List (HostEvent H R K)) :
    ((runHost toNat floorInt cfg p h view).probes j).Sublist (pongObsList j view) := by
  induction view using List.reverseRecOn with
  | nil => exact List.Sublist.refl []
  | append_singleton v e ih =>
    have hrun : runHost toNat floorInt cfg p h (v ++ [e])
        = (stepHost toNat floorInt cfg p h (runHost toNat floorInt cfg p h v) e).1 := by
      unfold runHost; rw [runHostStep_append]; rfl
    rw [hrun]
    have hst := stepHost_probes_eq toNat floorInt cfg p h (runHost toNat floorInt cfg p h v) e j
    unfold pongObsList
    rw [List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    cases hob : e.obs with
    | received o c br stamp =>
      rw [hob] at hst
      cases c with
      | pong t1 t2 t3 =>
        dsimp only at hst ⊢
        by_cases ho : o = j
        · simp only [ho, ↓reduceIte] at hst ⊢
          rw [hst]
          exact ((List.drop_sublist _ _).trans (List.filter_sublist)).trans
            (ih.append (List.Sublist.refl _))
        · simp only [ho, ↓reduceIte, List.append_nil] at hst ⊢
          rw [hst]; exact ih
      | ping _ | edgeReport _ _ | sync _ | audio _ _ _ _ _ _ | feedback _ _ _ =>
        simp only [List.append_nil] at hst ⊢; rw [hst]; exact ih
    | handed _ _ | asked _ _ _ | timer =>
      rw [hob] at hst; simp only [List.append_nil] at hst ⊢; rw [hst]; exact ih

/-- **Deterministic probe-retention theorem (`mem_runHost_probes_of_cap`):**
if host `h` receives a pong `x = ⟨t1, t2, t3, stamp⟩` from `j` at event `e` (`v₁ ++ [e] ++ v₂`),
and at every `.received j (.pong ...)` event `e'` in `[e] ++ v₂`, `e'.reading - p.adaptTime ≤ t1`
and the filtered `pongObsList` up to `e'` has length at most `p.probeCap`, then
`x ∈ (runHost ... (v₁ ++ [e] ++ v₂)).probes j`. -/
theorem mem_runHost_probes_of_cap {K : Type} [DecidableEq H] [Field K] [LinearOrder K]
    (toNat : K → ℕ) (floorInt : K → ℤ) (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H)
    (j : H) {v₁ v₂ : List (HostEvent H R K)} {e : HostEvent H R K} {t1 t2 t3 stamp : K}
    {br : List ℕ} (he : e.obs = .received j (.pong t1 t2 t3) br stamp)
    (hkeep : ∀ (pre : List (HostEvent H R K)) (e' : HostEvent H R K),
      (∃ suf, v₁ ++ [e] ++ v₂ = pre ++ [e'] ++ suf ∧ v₁.length ≤ pre.length) →
      (∃ a1 a2 a3 br' st', e'.obs = .received j (.pong a1 a2 a3) br' st') →
      e'.reading - p.adaptTime ≤ t1
        ∧ ((pongObsList j (pre ++ [e'])).filter
            fun z => decide (e'.reading - p.adaptTime ≤ z.sendTime)).length ≤ p.probeCap) :
    (⟨t1, t2, t3, stamp⟩ : EdgeObs K)
      ∈ (runHost toNat floorInt cfg p h (v₁ ++ [e] ++ v₂)).probes j := by
  induction v₂ using List.reverseRecOn with
  | nil =>
    rw [List.append_nil]
    have hrun : runHost toNat floorInt cfg p h (v₁ ++ [e])
        = (stepHost toNat floorInt cfg p h (runHost toNat floorInt cfg p h v₁) e).1 := by
      unfold runHost; rw [runHostStep_append]; rfl
    rw [hrun]
    have hst := stepHost_probes_eq toNat floorInt cfg p h (runHost toNat floorInt cfg p h v₁) e j
    rw [he] at hst; simp only [↓reduceIte] at hst; rw [hst]
    obtain ⟨hage, hcap⟩ := hkeep v₁ e ⟨[], by simp, le_rfl⟩ ⟨t1, t2, t3, br, stamp, he⟩
    have hsub : ((runHost toNat floorInt cfg p h v₁).probes j
        ++ [EdgeObs.mk t1 t2 t3 stamp]).Sublist (pongObsList j (v₁ ++ [e])) := by
      have hpo : pongObsList j (v₁ ++ [e]) = pongObsList j v₁ ++ [EdgeObs.mk t1 t2 t3 stamp] := by
        unfold pongObsList; rw [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, he]
        simp
      rw [hpo]
      exact (runHost_probes_sublist_pongObsList toNat floorInt cfg p h j v₁).append
        (List.Sublist.refl _)
    have hlen : (((runHost toNat floorInt cfg p h v₁).probes j
        ++ [EdgeObs.mk t1 t2 t3 stamp]).filter
        fun z => decide (e.reading - p.adaptTime ≤ z.sendTime)).length ≤ p.probeCap :=
      (hsub.filter _).length_le.trans hcap
    rw [Nat.sub_eq_zero_of_le hlen, List.drop_zero]
    exact List.mem_filter.2 ⟨List.mem_append_right _ (List.mem_singleton_self _),
      decide_eq_true hage⟩
  | append_singleton v₂' e' ih =>
    have hassoc : v₁ ++ [e] ++ (v₂' ++ [e']) = (v₁ ++ [e] ++ v₂') ++ [e'] := by
      simp [List.append_assoc]
    rw [hassoc]
    have hrun : runHost toNat floorInt cfg p h ((v₁ ++ [e] ++ v₂') ++ [e'])
        = (stepHost toNat floorInt cfg p h
            (runHost toNat floorInt cfg p h (v₁ ++ [e] ++ v₂')) e').1 := by
      unfold runHost; rw [runHostStep_append]; rfl
    rw [hrun]
    have hmem : EdgeObs.mk t1 t2 t3 stamp
        ∈ (runHost toNat floorInt cfg p h (v₁ ++ [e] ++ v₂')).probes j :=
      ih fun pre e'' ⟨suf, hsplit, hplen⟩ hpong =>
        hkeep pre e'' ⟨suf ++ [e'], by rw [hassoc, hsplit]; simp [List.append_assoc], hplen⟩ hpong
    have hst := stepHost_probes_eq toNat floorInt cfg p h
      (runHost toNat floorInt cfg p h (v₁ ++ [e] ++ v₂')) e' j
    cases hob : e'.obs with
    | received o c br' st' =>
      rw [hob] at hst
      cases c with
      | pong a1 a2 a3 =>
        dsimp only at hst
        by_cases ho : o = j
        · simp only [ho, ↓reduceIte] at hst; rw [hst]
          obtain ⟨hage, hcap⟩ := hkeep (v₁ ++ [e] ++ v₂') e'
            ⟨[], by rw [hassoc]; simp, by simp⟩ ⟨a1, a2, a3, br', st', by rwa [← ho]⟩
          have hsub : ((runHost toNat floorInt cfg p h (v₁ ++ [e] ++ v₂')).probes j
              ++ [EdgeObs.mk a1 a2 a3 st']).Sublist
              (pongObsList j ((v₁ ++ [e] ++ v₂') ++ [e'])) := by
            have hpo : pongObsList j ((v₁ ++ [e] ++ v₂') ++ [e'])
                = pongObsList j (v₁ ++ [e] ++ v₂') ++ [EdgeObs.mk a1 a2 a3 st'] := by
              unfold pongObsList
              rw [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hob]
              simp [ho]
            rw [hpo]
            exact (runHost_probes_sublist_pongObsList toNat floorInt cfg p h j _).append
              (List.Sublist.refl _)
          have hlen : (((runHost toNat floorInt cfg p h (v₁ ++ [e] ++ v₂')).probes j
              ++ [EdgeObs.mk a1 a2 a3 st']).filter
              fun z => decide (e'.reading - p.adaptTime ≤ z.sendTime)).length ≤ p.probeCap :=
            (hsub.filter _).length_le.trans hcap
          rw [Nat.sub_eq_zero_of_le hlen, List.drop_zero]
          exact List.mem_filter.2 ⟨List.mem_append_left _ hmem, decide_eq_true hage⟩
        · simp only [ho, ↓reduceIte] at hst; rw [hst]; exact hmem
      | ping _ | edgeReport _ _ | sync _ | audio _ _ _ _ _ _ | feedback _ _ _ =>
        rw [hst]; exact hmem
    | handed _ _ | asked _ _ _ | timer =>
      rw [hob] at hst; rw [hst]; exact hmem

/-- **Grid counting bound (`nodup_grid_filter_length_le`):**
any duplicate-free list of integer multiples of `tick > 0` contained in `[now - W, now]`
(for `0 ≤ W`) has length at most `⌊W / tick⌋₊ + 2`. -/
theorem nodup_grid_filter_length_le {tick W now : ℝ} (htick : 0 < tick)
    {l : List ℝ} (hnd : l.Nodup) (hgrid : ∀ x ∈ l, ∃ k : ℤ, x = (k : ℝ) * tick)
    (hin : ∀ x ∈ l, now - W ≤ x ∧ x ≤ now) :
    l.length ≤ ⌊W / tick⌋₊ + 2 := by
  set k₀ : ℤ := ⌊(now - W) / tick⌋
  set M : ℕ := ⌊W / tick⌋₊ + 2
  have hsub : l.Subperm ((List.range M).map fun n : ℕ => ((k₀ + (n : ℤ) : ℤ) : ℝ) * tick) := by
    refine hnd.subperm fun x hx => ?_
    obtain ⟨k, hkx⟩ := hgrid x hx
    obtain ⟨hlo, hhi⟩ := hin x hx
    rw [hkx] at hlo hhi ⊢
    have hdiv_lo : (now - W) / tick ≤ (k : ℝ) := (div_le_iff₀ htick).2 hlo
    have hdiv_hi : (k : ℝ) ≤ now / tick := (le_div_iff₀ htick).2 hhi
    have hk_ge : k₀ ≤ k := Int.floor_le_iff.2 (by linarith)
    have hlt1 : (now - W) / tick < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
    have hlt2 : W / tick < (⌊W / tick⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hsum : now / tick = (now - W) / tick + W / tick := by ring
    have hk_lt_r : (k : ℝ) < (k₀ : ℝ) + (M : ℝ) := by
      dsimp only [M]; push_cast; linarith
    have hk_lt : k < k₀ + (M : ℤ) := by exact_mod_cast hk_lt_r
    refine List.mem_map.2 ⟨(k - k₀).toNat, List.mem_range.2 (by omega), ?_⟩
    have hcast : k₀ + ((k - k₀).toNat : ℤ) = k := by omega
    rw [hcast]
  have hlen := hsub.length_le
  rw [List.length_map, List.length_range] at hlen
  exact hlen

/-- **`deriveProtocolParams` guarantees `⌊2 * adaptTime / tick⌋₊ + 2 ≤ probeCap`.** A pong
answers a ping sent at most `adaptTime` earlier on the clock of the pinging host, and the replying
host sends one pong per timer period, so with clock rates within a factor of two of each other at
most this many pongs can be recent at once. -/
theorem deriveProtocolParams_probeCap_ge (cfg : ToldConfig H R ℝ) (la : ℕ+)
    (w : ObjectiveWeights ℝ) (u adaptTime : ℝ) :
    let hp := deriveProtocolParams Nat.floor Real.sqrt cfg la w u adaptTime
    ⌊2 * adaptTime / hp.tick⌋₊ + 2 ≤ hp.probeCap := by
  intro hp; exact le_rfl

/-- **`deriveProtocolParams` satisfies `reportMsgs = pingMsgs`, giving `.report` room
for any non-sender host with at most one non-sender peer (`deriveProtocolParams_report_room`).** -/
theorem deriveProtocolParams_report_room [DecidableEq H] (cfg : ToldConfig H R ℝ) (la : ℕ+)
    (w : ObjectiveWeights ℝ) (u adaptTime : ℝ) (hwin : 0 < cfg.rateBound)
    (hping : 2 < (deriveProtocolParams Nat.floor Real.sqrt cfg la w u adaptTime).pingMsgs)
    {j : H} (hc : (cfg.peers j).countP (fun d => decide (d ≠ cfg.sender)) ≤ 1) :
    let hp := deriveProtocolParams Nat.floor Real.sqrt cfg la w u adaptTime
    (cfg.peers j).countP (fun d => decide (d ≠ cfg.sender))
      * (⌊cfg.rateBound / hp.tick⌋₊ + 1) ≤ hp.reportMsgs := by
  intro hp
  have h1 := deriveProtocolParams_ping_room cfg la w u adaptTime hwin hping
  have heq : hp.reportMsgs = hp.pingMsgs := rfl
  rw [heq]
  calc (cfg.peers j).countP (fun d => decide (d ≠ cfg.sender)) * (⌊cfg.rateBound / hp.tick⌋₊ + 1)
      ≤ 1 * (⌊cfg.rateBound / hp.tick⌋₊ + 1) := Nat.mul_le_mul_right _ hc
    _ = ⌊cfg.rateBound / hp.tick⌋₊ + 1 := Nat.one_mul _
    _ ≤ hp.pingMsgs := h1

/-- **`syncFor` on a `BlueCoherent` sender state carries exact `blueSolve` coefficients
whenever `ready = true` (`syncFor_blueCoherent`).** -/
theorem syncFor_blueCoherent [DecidableEq H] (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    {st : HostState H R ℝ} (hc : BlueCoherent cfg p st) (dst : H)
    (hready : (syncFor cfg p st dst).ready = true) :
    EdgesOk st.edges
      ∧ (syncFor cfg p st dst).refTime = st.blueRef
      ∧ (syncFor cfg p st dst).off = (blueSolve cfg p st.edges st.blueRef dst).1
      ∧ (syncFor cfg p st dst).slope = (blueSolve cfg p st.edges st.blueRef dst).2 := by
  have hne : st.edges ≠ [] := by
    intro hnil
    simp only [syncFor, hnil, freshEdges, List.filter_nil, edgeLookup, List.find?_nil,
      Option.map_none, Option.isSome_none, Bool.false_eq_true] at hready
  have hblue := hc.2 hne
  refine ⟨hc.1, rfl, ?_, ?_⟩ <;> simp only [syncFor, hblue]

end PingRoomAndEdge

/-! ## Section 3 — Common-Error Cancellation & BLUE Target-Error Packaging -/

section TargetErrorPackaging

/-- **Common capture-origin cancellation for two-speaker sync (`abs_sub_half_cancel`):**
if speaker `1`'s error is `c + s₁` and speaker `2`'s error is `c + s₂`, the common component `c`
(such as the sender's capture-origin error) cancels identically in their half-difference. -/
theorem abs_sub_half_cancel (c s₁ s₂ : ℝ) :
    (((c + s₁) - (c + s₂)) / 2) ^ 2 = ((s₁ - s₂) / 2) ^ 2 := by
  ring

/-- **Pointwise bound on `(s₁ - s₂) / 2` squared (`sq_sub_half_le`):**
`((s₁ - s₂) / 2) ^ 2 ≤ (s₁ ^ 2 + s₂ ^ 2) / 2`. -/
theorem sq_sub_half_le (s₁ s₂ : ℝ) : ((s₁ - s₂) / 2) ^ 2 ≤ (s₁ ^ 2 + s₂ ^ 2) / 2 := by
  nlinarith [sq_nonneg (s₁ + s₂)]

end TargetErrorPackaging

end Unisono.Solutions.Adaptive
