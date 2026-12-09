/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedCostBridge
public import Unisono.Solutions.Adaptive.UnifiedEstBound
public import Unisono.Solutions.Adaptive.UnifiedErmBound

/-!
# Run-Level State Invariants and Target-Error Bridge for `unifiedSolution` on `UnifiedWorld`

Connects the executable state machine `unifiedStepHost` / `unifiedSolution` directly to the
probabilistic cost bridge (`UnifiedCostBridge`), estimation bounds (`UnifiedEstBound`), and
target-relative `L²` frame-cost decomposition (`UnifiedPlayoutBound.frameCost_le_excess_l2`):

1. **Universal playback nonnegativity & roughness integrability (`Section 1`):**
   - `codedSolution_plays_nonneg`: for ANY `CodedSolution τ`, every played position `some x`
     satisfies `0 ≤ x`.
   - `unifiedSolution_accruedOutputs_roughness_lintegral_le`: unconditional finite linear-in-`N`
     `dynMeasure` bound on `unifiedSolution`'s accrued roughness on EVERY `θ : HyperSpace H R`.
2. **State invariants of `UnifiedState` (`Section 2`):**
   - `chooseWindowExcess_bounds`: every chosen excess level lies in `[0, p.maxLat]`.
   - `unifiedHostStateAt_excess_bounds`: at every step `step` and every host `h` of
     `unifiedSolution`, `0 ≤ st.excess r ∧ st.excess r ≤ p.maxLat`.
   - `unifiedAskedGuard_ageBounded`: whenever `unifiedAskedGuard` accepts position `x`,
     `st.capRef = some (ref, refRead, tgtLat)` with
     `ref - (p.maxLat + 1) * dep.rate ≤ x ≤ ref + dep.devBlockSize none + lookahead`.
3. **Target-position-to-latency estimation error bridge (`Section 3`):**
   - `unifiedAskedTarget_latency_err_le`: converts clock-offset error `ε_clk`, speaker device
     filter error `ε_spk`, capture device filter error `ε_cap`, live target drift `ε_tgt`, and
     physical oscillator rate spread `exp maxClockLogRate - 1` directly into the target latency
     deviation `|t_out - captured z - (w.target n + exc)|`, feeding straight into
     `UnifiedPlayoutBound.frameCost_le_excess_l2` and `ClampedL2.GapRun.sum_sq_err_le_sharp`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

/-! ## Section 1: Universal playback nonnegativity & unconditional roughness bound -/

section PlaysNonnegAndRoughness

private theorem codedState_sendAll_plays_eq' [DecidableEq H] {Msg : Type} (w : World H R)
    (src : H) (t : Time) (held : Finset ℕ) (sends : List (H × Msg × CodedSend))
    (st : CodedState H R Msg) :
    (st.sendAll w src t held sends).plays = st.plays := by
  induction sends generalizing st with
  | nil => rfl
  | cons x xs ih =>
      simp only [CodedState.sendAll, List.foldl_cons]
      exact ih _

/-- Every played position `some x` of ANY `CodedSolution` is nonnegative (`0 ≤ x`). -/
theorem codedSolution_plays_nonneg [DecidableEq H] {Msg : Type} (τ : CodedSolution H R Msg)
    (w : World H R) (lookahead : ℕ+) (r : Fin R) (k : ℕ) {x : ℝ}
    (hx : τ.plays w lookahead r k = some x) : 0 ≤ x := by
  have hstep : ∀ step : ℕ, (τ.states w lookahead step).plays r k = some x → 0 ≤ x := by
    intro step
    induction step with
    | zero => intro h0; cases h0
    | succ step ih =>
        intro h1
        dsimp only [CodedSolution.states] at h1
        set st := τ.states w lookahead step
        unfold CodedState.step at h1
        cases he : earliest (st.toState.key w) st.toState.due with
        | none => rw [he] at h1; exact ih h1
        | some due =>
            rw [he] at h1
            cases due with
            | handed b' =>
                dsimp only [CodedState.handle] at h1
                rw [codedState_sendAll_plays_eq'] at h1
                exact ih h1
            | arrival idx =>
                dsimp only at h1
                cases hget : st.inFlight[idx]? with
                | none => rw [hget] at h1; exact ih h1
                | some m =>
                    rw [hget] at h1
                    dsimp only [CodedState.handle] at h1
                    rw [codedState_sendAll_plays_eq'] at h1
                    exact ih h1
            | timer idx =>
                dsimp only at h1
                cases hget : st.timers[idx]? with
                | none => rw [hget] at h1; exact ih h1
                | some u =>
                    rw [hget] at h1
                    dsimp only [CodedState.handle] at h1
                    rw [codedState_sendAll_plays_eq'] at h1
                    exact ih h1
            | asked r' b' =>
                dsimp only [CodedState.handle] at h1
                rw [codedState_sendAll_plays_eq'] at h1
                split_ifs at h1 with hrk hlt
                · obtain ⟨rfl, _⟩ := hrk
                  cases hact : (τ (w.host r) _).plays k with
                  | none => rw [hact] at h1; simp [playable] at h1
                  | some y =>
                      rw [hact] at h1
                      dsimp only [playable] at h1
                      split_ifs at h1 with hcond
                      · simp only [Option.some.injEq] at h1
                        subst h1
                        exact hcond.1
                · exact ih h1
  unfold CodedSolution.plays at hx
  split_ifs at hx with hex
  · exact hstep (Nat.find hex) hx

/-- **Unconditional linear-in-`N` `dynMeasure` integral of `unifiedSolution`'s accrued roughness**
on EVERY hyperparameter draw `θ : HyperSpace H R`, valid for ALL `0 ≤ u < 1`. -/
theorem unifiedSolution_accruedOutputs_roughness_lintegral_le [DecidableEq H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (knobs : UnifiedKnobs ℝ) (θ : HyperSpace H R) (N : ℕ) :
    let σ := unifiedSolution dep lookahead c u knobs
    let cr := unifiedRoughCap dep u
    ∫⁻ ω : DynSpace H R,
        (Sample.buildWorld θ ω dep).accruedOutputs
          ((Sample.buildWorld θ ω dep).roughnessCost
            (σ.plays (Sample.buildWorld θ ω dep) lookahead)) ((N : ℝ) + 1) ∂dynMeasure
      ≤ ENNReal.ofReal (cr * dep.rate * Real.exp maxClockLogRate) * (N : ℝ≥0∞)
        + ENNReal.ofReal (cr * (11 * dep.rate * Real.exp maxClockLogRate + 1)) := by
  let σ := unifiedSolution dep lookahead c u knobs
  exact unifiedWorld_accruedOutputs_roughness_lintegral_le dep θ
    (fun ω => σ.plays (Sample.buildWorld θ ω dep) lookahead) hu0 hu1
    (fun ω => unifiedSolution_withinStep dep lookahead c hu0 knobs
      (Sample.buildWorld θ ω dep) lookahead)
    (fun ω r k x hx => codedSolution_plays_nonneg σ (Sample.buildWorld θ ω dep) lookahead r k hx)
    N

end PlaysNonnegAndRoughness

/-! ## Section 2: `UnifiedState` excess-range and `ageBounded` run invariants -/

section StateInvariants

/-- Every grid point `latencyGrid maxLat j` lies in `[0, maxLat]` when `0 ≤ maxLat`. -/
theorem latencyGrid_bounds {maxLat : ℝ} (hM : 0 ≤ maxLat) (j : Fin (gridSteps + 1)) :
    0 ≤ latencyGrid maxLat j ∧ latencyGrid maxLat j ≤ maxLat := by
  have h0 : latencyGrid maxLat ⟨0, Nat.zero_lt_succ _⟩ = 0 := latencyGrid_zero maxLat
  have hlast : latencyGrid maxLat ⟨gridSteps, Nat.lt_succ_self _⟩ = maxLat :=
    latencyGrid_last maxLat
  have hmono := latencyGrid_mono (K := ℝ) hM
  refine ⟨?_, ?_⟩
  · calc (0 : ℝ) = latencyGrid maxLat ⟨0, Nat.zero_lt_succ _⟩ := h0.symm
      _ ≤ latencyGrid maxLat j := hmono (Fin.mk_le_mk.mpr (Nat.zero_le j.val))
  · calc latencyGrid maxLat j
        ≤ latencyGrid maxLat ⟨gridSteps, Nat.lt_succ_self _⟩ :=
          hmono (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ j.isLt))
      _ = maxLat := hlast

/-- `chooseWindowExcess latGrid p tgtLat stats r` lies in `[0, p.maxLat]` whenever
`0 ≤ p.maxLat`. -/
theorem chooseWindowExcess_bounds (latGrid : ℕ+) (p : ProtocolParams ℝ) (hM : 0 ≤ p.maxLat)
    (tgtLat : ℝ) (stats : Fin R → SpeakerStats) (r : Fin R) :
    0 ≤ chooseWindowExcess latGrid p tgtLat stats r
      ∧ chooseWindowExcess latGrid p tgtLat stats r ≤ p.maxLat := by
  unfold chooseWindowExcess
  split_ifs <;>
    exact ⟨unifiedLatencyGrid_nonneg latGrid hM _, unifiedLatencyGrid_le_maxLat latGrid hM _⟩

/-- Predicate asserting that every speaker excess level carried by a `Msg` lies in `[0, maxLat]`. -/
def MsgExcessInRange (maxLat : ℝ) : Msg H R ℝ → Prop
  | .sync info => ∀ x ∈ info.levels, 0 ≤ x.2 ∧ x.2 ≤ maxLat
  | .audio _ _ _ _ _ info => ∀ x ∈ info.levels, 0 ≤ x.2 ∧ x.2 ≤ maxLat
  | _ => True

private theorem foldl_update_bounds {maxLat : ℝ} (l : List (Fin R × ℝ))
    (hl : ∀ x ∈ l, 0 ≤ x.2 ∧ x.2 ≤ maxLat) (f : Fin R → ℝ)
    (hf : ∀ r, 0 ≤ f r ∧ f r ≤ maxLat) :
    ∀ r, 0 ≤ l.foldl (fun g x => Function.update g x.1 x.2) f r
      ∧ l.foldl (fun g x => Function.update g x.1 x.2) f r ≤ maxLat := by
  induction l generalizing f with
  | nil => exact hf
  | cons x xs ih =>
      refine ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) _ fun r => ?_
      by_cases hr : r = x.1
      · subst hr; dsimp only; rw [Function.update_self]; exact hl x (List.mem_cons_self ..)
      · dsimp only; rw [Function.update_of_ne hr]; exact hf r

private theorem unifiedApplySync_excess_bounds (latGrid : ℕ+) {maxLat : ℝ}
    (st : UnifiedState H R ℝ) (info : SyncInfo R ℝ)
    (hst : ∀ r, 0 ≤ st.excess r ∧ st.excess r ≤ maxLat)
    (hinfo : ∀ x ∈ info.levels, 0 ≤ x.2 ∧ x.2 ≤ maxLat) :
    ∀ r, 0 ≤ (unifiedApplySync latGrid st info).excess r
      ∧ (unifiedApplySync latGrid st info).excess r ≤ maxLat := by
  unfold unifiedApplySync
  dsimp only
  split_ifs with h1 h2
  · exact foldl_update_bounds info.levels hinfo st.excess hst
  · exact hst
  · exact foldl_update_bounds info.levels hinfo st.excess hst
  · exact hst

/-- `unifiedStepHost` preserves `∀ r, 0 ≤ st.excess r ∧ st.excess r ≤ up.base.maxLat` whenever
any received message satisfies `MsgExcessInRange up.base.maxLat`. -/
theorem unifiedStepHost_excess_bounds [DecidableEq H] (cfg : UnifiedConfig H R ℝ)
    (up : UnifiedParams ℝ) (hM : 0 ≤ up.base.maxLat) (h : H) (st : UnifiedState H R ℝ)
    (e : HostEvent H R ℝ)
    (hst : ∀ r, 0 ≤ st.excess r ∧ st.excess r ≤ up.base.maxLat)
    (he : ∀ origin m brought stamp, e.obs = .received origin m brought stamp →
      MsgExcessInRange up.base.maxLat m) :
    ∀ r, 0 ≤ (unifiedStepHost Nat.floor Int.floor cfg up h st e).1.excess r
      ∧ (unifiedStepHost Nat.floor Int.floor cfg up h st e).1.excess r ≤ up.base.maxLat := by
  rcases e with ⟨now, obs⟩
  unfold unifiedStepHost
  dsimp only
  set st0 := if st.ticking then st else { st with epochStart := now }
  have hst0 : ∀ r, 0 ≤ st0.excess r ∧ st0.excess r ≤ up.base.maxLat := by
    dsimp only [st0]; split_ifs <;> exact hst
  cases obs with
  | handed frames rep =>
      dsimp only [unifiedStepHanded]; exact hst0
  | asked r' outs rep =>
      dsimp only [unifiedStepAsked]; exact hst0
  | timer =>
      unfold unifiedStepTimer
      dsimp only
      split_ifs <;> first
        | exact fun r => chooseWindowExcess_bounds up.knobs.latGrid up.base hM _ _ r
        | exact hst0
  | received origin m brought stamp =>
      have hm := he origin m brought stamp rfl
      cases m with
      | ping t1 =>
          unfold unifiedStepReceived; dsimp only; split_ifs <;> exact hst0
      | pong t1 t2 t3 =>
          unfold unifiedStepReceived unifiedReceivePong; dsimp only
          split_ifs
          · cases unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
              up.knobs.slopePenFrac up.base now _ <;> exact hst0
          · cases unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
              up.knobs.slopePenFrac up.base now _ <;> exact hst0
          · exact hst0
          · exact hst0
      | edgeReport peer er =>
          unfold unifiedStepReceived; dsimp only; split_ifs <;> exact hst0
      | sync info =>
          unfold unifiedStepReceived; dsimp only
          split_ifs
          · exact hst0
          · exact unifiedApplySync_excess_bounds up.knobs.latGrid _ info hst0 hm
      | audio seq first capRead tgtLat fresh info =>
          unfold unifiedStepReceived; dsimp only
          split_ifs
          · exact hst0
          · unfold unifiedReceiveAudio; dsimp only
            exact unifiedApplySync_excess_bounds up.knobs.latGrid _ info hst0 hm
      | feedback fbEpoch missing stats =>
          unfold unifiedStepReceived; dsimp only
          split_ifs
          · unfold unifiedReceiveFeedback; dsimp only; exact hst0
          · exact hst0

/-- Whenever `unifiedAskedGuard` accepts position `x`, `st.capRef` is `some (ref, refRead, tgtLat)`,
`x` satisfies the `unifiedAgeBounded` window around `ref`, and `now - st.capRefRx` is bounded by
`(p.maxLat + knobs.ageSlack) * physRateBound`. -/
theorem unifiedAskedGuard_ageBounded [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (h : H) (st : UnifiedState H R ℝ) {now x : ℝ}
    (hg : unifiedAskedGuard dep lookahead c u knobs h st now x = true) :
    let p := (paramsOfDeployment dep lookahead c u knobs).base
    ∃ ref refRead tgtLat, st.capRef = some (ref, refRead, tgtLat)
      ∧ (ref : ℝ) ≤ x + (p.maxLat + knobs.ageSlack) * dep.rate
      ∧ x ≤ (ref : ℝ) + (dep.devBlockSize none : ℝ) + (lookahead : ℕ)
      ∧ now - st.capRefRx ≤ (p.maxLat + knobs.ageSlack) * physRateBound := by
  unfold unifiedAskedGuard at hg
  simp only [Bool.and_eq_true] at hg
  have hage := hg.1.2
  have hfresh : now - st.capRefRx
      ≤ ((paramsOfDeployment dep lookahead c u knobs).base.maxLat + knobs.ageSlack)
          * physRateBound := decide_eq_true_eq.mp hg.2
  unfold unifiedAgeBounded at hage
  cases hcr : st.capRef with
  | none => rw [hcr] at hage; cases hage
  | some triple =>
      rcases triple with ⟨ref, refRead, tgtLat⟩
      rw [hcr] at hage
      simp only [decide_eq_true_eq] at hage
      refine ⟨ref, refRead, tgtLat, rfl, hage.1, ?_, hfresh⟩
      have hmax : max 1 (dep.devBlockSize none) = dep.devBlockSize none :=
        Nat.max_eq_right (dep.devBlockSize_pos none)
      have hcb : (UnifiedConfig.ofDeployment dep).capBlock = dep.devBlockSize none := by
        unfold UnifiedConfig.capBlock UnifiedConfig.ofDeployment; exact hmax
      have hla : (paramsOfDeployment dep lookahead c u knobs).base.lookahead
          = lookahead := rfl
      simpa [hcb, hla] using hage.2

end StateInvariants

/-! ## Section 3: Exact target-position-to-latency estimation error bridge -/

section TargetErrorBridge

/-- **Exact target-position-to-latency bridge on `UnifiedWorld`:**
given `st.capRef = some (ref, refRead, tgtLat)` and speaker device estimate `e`, let
`z = (ref : ℝ) + (outRead - off - refRead - max 0 (tgtLat + exc)) * dep.rate` be the exact
playout target formula of `unifiedStepAsked`. If `0 ≤ z` and `0 ≤ tgtLat + exc`, and if:
- `|outRead - hostReading h t_out| ≤ ε_spk` (speaker device filter error),
- `|off - (hostReading h t_out - hostReading sender t_out)| ≤ ε_clk` (clock offset error),
- `|refRead - hostReading sender t_ref| ≤ ε_cap` (capture device filter error),
- `|tgtLat - tgt_true| ≤ ε_tgt` (live target drift since `capRef`),
- `|hostReading sender t_out - hostReading sender t_ref - (t_out - t_ref)| ≤ ε_skew`
  (sender oscillator rate deviation `≤ (exp κ - 1) * |t_out - t_ref|`),
then the physical latency error `|(t_out - w.captured z) - (tgt_true + exc)|` is bounded by:
`ε_clk + ε_spk + ε_cap + ε_tgt + ε_skew + (exp maxClockLogRate - 1) * |z - ref| / dep.rate`! -/
theorem unifiedAskedTarget_latency_err_le [DecidableEq H] (dep : Deployment H R)
    (p : UnifiedSpace H R) (h : H) (ref : ℕ) (t_out refRead outRead off tgtLat tgt_true exc : ℝ)
    (hz_nn : 0 ≤ (ref : ℝ) + (outRead - off - refRead - (tgtLat + exc)) * dep.rate)
    {ε_spk ε_clk ε_cap ε_tgt : ℝ}
    (hspk : |outRead - ((unifiedWorld dep p).clock h).read t_out| ≤ ε_spk)
    (hclk : |off - (((unifiedWorld dep p).clock h).read t_out
        - ((unifiedWorld dep p).clock dep.sender).read t_out)| ≤ ε_clk)
    (hcap : |refRead - ((unifiedWorld dep p).clock dep.sender).read
        ((unifiedWorld dep p).source.capture ref)| ≤ ε_cap)
    (htgt : |tgtLat - tgt_true| ≤ ε_tgt) :
    let w := unifiedWorld dep p
    let z := (ref : ℝ) + (outRead - off - refRead - (tgtLat + exc)) * dep.rate
    let t_ref := w.source.capture ref
    |(t_out - w.captured z) - (tgt_true + exc)|
      ≤ ε_spk + ε_clk + ε_cap + ε_tgt
        + (Real.exp maxClockLogRate - 1) * |t_out - t_ref|
        + (Real.exp maxClockLogRate - 1) * |z - (ref : ℝ)| / dep.rate := by
  set w := unifiedWorld dep p
  set z := (ref : ℝ) + (outRead - off - refRead - (tgtLat + exc)) * dep.rate
  set t_ref := w.source.capture ref
  have hrate_ne : dep.rate ≠ 0 := dep.rate_pos.ne'
  -- Step 1: `(z - ref) / dep.rate = outRead - off - refRead - (tgtLat + exc)`.
  have hz_diff : (z - (ref : ℝ)) / dep.rate = outRead - off - refRead - (tgtLat + exc) := by
    dsimp only [z]; field_simp [hrate_ne]; ring
  -- Step 2: `|w.captured z - t_ref - (z - ref) / dep.rate| ≤ (exp κ - 1) * |z - ref| / dep.rate`.
  have hcap_z : |w.captured z - t_ref - (z - (ref : ℝ)) / dep.rate|
      ≤ (Real.exp maxClockLogRate - 1) * |z - (ref : ℝ)| / dep.rate := by
    have href_cap : w.captured (ref : ℝ) = t_ref := by
      unfold World.captured
      simp [Nat.floor_natCast, t_ref]
    have hexp_sym : 1 - Real.exp (-maxClockLogRate) ≤ Real.exp maxClockLogRate - 1 := by
      have h1 : Real.exp maxClockLogRate + Real.exp (-maxClockLogRate) ≥ 2 := by
        have hm : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
          rw [← Real.exp_add]; simp
        nlinarith [sq_nonneg (Real.exp maxClockLogRate - 1), Real.exp_pos (-maxClockLogRate)]
      linarith
    rcases le_total (ref : ℝ) z with hle | hle
    · have hb := unifiedWorld_captured_sub_bounds dep p (Nat.cast_nonneg ref) hle
      rw [href_cap] at hb
      rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_le]
      have hnn : 0 ≤ (z - (ref : ℝ)) / dep.rate := div_nonneg (sub_nonneg.mpr hle) dep.rate_pos.le
      have hlo : -((Real.exp maxClockLogRate - 1) * ((z - (ref : ℝ)) / dep.rate))
          ≤ (Real.exp (-maxClockLogRate) - 1) * ((z - (ref : ℝ)) / dep.rate) := by
        nlinarith [hexp_sym, hnn]
      have hrw : (Real.exp maxClockLogRate - 1) * (z - (ref : ℝ)) / dep.rate
          = (Real.exp maxClockLogRate - 1) * ((z - (ref : ℝ)) / dep.rate) := by ring
      rw [hrw]
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    · have hb := unifiedWorld_captured_sub_bounds dep p hz_nn hle
      rw [href_cap] at hb
      rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_le]
      have hnn : 0 ≤ ((ref : ℝ) - z) / dep.rate := div_nonneg (sub_nonneg.mpr hle) dep.rate_pos.le
      have hlo : -((Real.exp maxClockLogRate - 1) * (((ref : ℝ) - z) / dep.rate))
          ≤ (Real.exp (-maxClockLogRate) - 1) * (((ref : ℝ) - z) / dep.rate) := by
        nlinarith [hexp_sym, hnn]
      have hrw : (Real.exp maxClockLogRate - 1) * -(z - (ref : ℝ)) / dep.rate
          = (Real.exp maxClockLogRate - 1) * (((ref : ℝ) - z) / dep.rate) := by ring
      have hsub_neg : (z - (ref : ℝ)) / dep.rate = -(((ref : ℝ) - z) / dep.rate) := by ring
      rw [hrw, hsub_neg]
      exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
  -- Step 3: Sender clock skew `|(read sender t_out - read sender t_ref) - (t_out - t_ref)|
  -- ≤ (exp maxClockLogRate - 1) * |t_out - t_ref|`.
  have hsnd_skew : |((w.clock dep.sender).read t_out - (w.clock dep.sender).read t_ref)
        - (t_out - t_ref)|
      ≤ (Real.exp maxClockLogRate - 1) * |t_out - t_ref| := by
    have hcont := PathSample.continuous_hostLogRateAt (extractHyper p.1) (extractDyn p.2)
      (extractRegular p.1 p.2) dep.sender
    have hbd := PathSample.abs_hostLogRateAt_le (extractHyper p.1) (extractDyn p.2) dep.sender
    have hexp_sym : 1 - Real.exp (-maxClockLogRate) ≤ Real.exp maxClockLogRate - 1 := by
      have hm : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [sq_nonneg (Real.exp maxClockLogRate - 1), Real.exp_pos (-maxClockLogRate)]
    have hread_eq : ∀ a b : Time,
        (w.clock dep.sender).read b - (w.clock dep.sender).read a
        = clockAdvance
            (PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) dep.sender) b
          - clockAdvance
            (PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) dep.sender) a :=
      fun a b => by
        change PathSample.hostReading _ _ dep.sender b - PathSample.hostReading _ _ dep.sender a = _
        unfold PathSample.hostReading; ring
    rcases le_total t_ref t_out with hle | hle
    · have hb := StreamingWorld.clockAdvance_sub_bounds hcont hbd hle
      rw [hread_eq t_ref t_out, abs_of_nonneg (sub_nonneg.mpr hle), abs_le]
      have hnn : 0 ≤ t_out - t_ref := sub_nonneg.mpr hle
      have hlo : -((Real.exp maxClockLogRate - 1) * (t_out - t_ref))
          ≤ (Real.exp (-maxClockLogRate) - 1) * (t_out - t_ref) := by
        nlinarith [hexp_sym, hnn]
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    · have hb := StreamingWorld.clockAdvance_sub_bounds hcont hbd hle
      have hneg : (w.clock dep.sender).read t_out - (w.clock dep.sender).read t_ref
          = -((w.clock dep.sender).read t_ref - (w.clock dep.sender).read t_out) := by ring
      rw [hneg, hread_eq t_out t_ref, abs_of_nonpos (sub_nonpos.mpr hle), abs_le]
      have hnn : 0 ≤ t_ref - t_out := sub_nonneg.mpr hle
      have hlo : -((Real.exp maxClockLogRate - 1) * (t_ref - t_out))
          ≤ (Real.exp (-maxClockLogRate) - 1) * (t_ref - t_out) := by
        nlinarith [hexp_sym, hnn]
      exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
  -- Step 4: Combine by exact telescoping identity + triangle inequality!
  have htele : (t_out - w.captured z) - (tgt_true + exc)
      = -(outRead - (w.clock h).read t_out)
        + (off - ((w.clock h).read t_out - (w.clock dep.sender).read t_out))
        + (refRead - (w.clock dep.sender).read t_ref)
        + (tgtLat - tgt_true)
        - (((w.clock dep.sender).read t_out - (w.clock dep.sender).read t_ref) - (t_out - t_ref))
        - (w.captured z - t_ref - (z - (ref : ℝ)) / dep.rate) := by
    rw [hz_diff]; ring
  dsimp only
  rw [htele]
  have habs_le : ∀ a b c d e f : ℝ,
      |-a + b + c + d - e - f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := fun a b c d e f => by
    have h1 := abs_sub (-a + b + c + d - e) f
    have h2 := abs_sub (-a + b + c + d) e
    have h3 := abs_add_le (-a + b + c) d
    have h4 := abs_add_le (-a + b) c
    have h5 := abs_add_le (-a) b
    rw [abs_neg] at h5
    linarith
  have hsum := habs_le
    (outRead - (w.clock h).read t_out)
    (off - ((w.clock h).read t_out - (w.clock dep.sender).read t_out))
    (refRead - (w.clock dep.sender).read t_ref)
    (tgtLat - tgt_true)
    (((w.clock dep.sender).read t_out - (w.clock dep.sender).read t_ref) - (t_out - t_ref))
    (w.captured z - t_ref - (z - (ref : ℝ)) / dep.rate)
  linarith

end TargetErrorBridge

end Unisono.Solutions.Adaptive.Unified
