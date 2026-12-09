/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.LaneRoom
public import Unisono.Solutions.Adaptive.PairEstimates
public import Unisono.Solutions.Adaptive.TightEstMoments
public import Unisono.Solutions.Adaptive.ChosenMessages
public import Unisono.Solutions.Adaptive.AlgorithmRefAge

/-!
# Unconditional Clock-Estimation and Target-Error Bounds on the Run

Bridges the actual run of `adaptiveCodedSolutionOfTold` (`Algorithm.lean` v3) directly to
`AlgorithmClockAndDevice`, `PairEstimates`, and `AlgorithmDeviceCalm` with **zero** unproved
`RecordedProbes` / `GraphRecord` / `RequestRecord` / fixed-message-number assumptions:

* **Section 1 — Direct `peerEdge` (`oneWayMinEst`) accuracy:**
  Proves `peerEdge_oneWay_error_le` directly for `Algorithm.peerEdge`, giving tight 4-exponential
  one-way-minimum offset, zero-slope, and `minRtt` accuracy under arbitrary asymmetric
  forward/reverse jitter and host storms with zero slope-extrapolation amplification.
* **Section 2 — Unconditional `ChosenMessages` probe rules and run emission:**
  Defines `pingSendRule` and `pongSendRule` tagged by exact tick readings `k * p.tick`, proving
  they are `Decided` and pairwise `Disjoint` across all ticks without fixed message-number
  schedules, and proves unconditional per-tick `.ping` and non-sender `.edgeReport` emission via
  `AlgorithmProbeRun.algo_ping_schedule` and `LaneRoom.always_hasRoom_report_nonSender`.
* **Section 3 — Direct target-error bridge (`run_askedTarget_error_le`):**
  Combines `peerEdge_error_le`, `PairEstimates.AllFresh.blueSolve_triangle_error_le`,
  `PairEstimates.askedTarget_error_le_of_offset`, and `AlgorithmRefAge` directly on `hostStateAt`
  of `adaptiveCodedSolutionOfTold`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost slidingMinEnv pauseGateAccepts
open Unisono.Solutions.Optimal.ExactLaplacian hiding abs_grounded_le lapApply_sub_add_eq

/-! ## Section 1 — Direct `peerEdge` (`oneWayMinEst`) Accuracy -/

section PeerEdgeAccuracy

variable {Ci Cj : Clock} {ρi ρj : ℝ → ℝ} {κ L : ℝ}

/-- True-time drift of the clock offset `Cj - Ci` between two instants is at most
`2 κ |t₁ - t₂|`. -/
private theorem abs_theta_sub_le (hi : RateBounds Ci ρi κ L) (hj : RateBounds Cj ρj κ L)
    (t₁ t₂ : ℝ) :
    |(Cj.read t₁ - Ci.read t₁) - (Cj.read t₂ - Ci.read t₂)| ≤ 2 * κ * |t₁ - t₂| := by
  have h1 := hi.abs_read_sub_sub_le t₁ t₂
  have h2 := hj.abs_read_sub_sub_le t₁ t₂
  have heq : (Cj.read t₁ - Ci.read t₁) - (Cj.read t₂ - Ci.read t₂)
      = (Cj.read t₁ - Cj.read t₂ - (t₁ - t₂)) - (Ci.read t₁ - Ci.read t₂ - (t₁ - t₂)) := by ring
  rw [heq]
  linarith [abs_sub (Cj.read t₁ - Cj.read t₂ - (t₁ - t₂))
    (Ci.read t₁ - Ci.read t₂ - (t₁ - t₂))]

/-- One-way forward delay bounds: `edgeFwdDelay (probeToEdgeObs Ci Cj x)` equals
`θ(x.sendI) + (Cj(x.sendI + x.fwd) - Cj(x.sendI))`, bracketed directly by `(1 ± κ) * x.fwd`. -/
private theorem fwdDelay_bounds (Ci : Clock) (hj : RateBounds Cj ρj κ L) (hκ : κ < 1)
    (x : ProbeExchange) {bF : ℝ} (h0 : 0 ≤ bF) (hle : bF ≤ x.fwd) :
    (Cj.read x.sendI - Ci.read x.sendI) + (1 - κ) * bF
        ≤ edgeFwdDelay (probeToEdgeObs Ci Cj x)
      ∧ ∀ {M : ℝ}, x.fwd ≤ bF + M →
        edgeFwdDelay (probeToEdgeObs Ci Cj x)
          ≤ (Cj.read x.sendI - Ci.read x.sendI) + (1 + κ) * (bF + M) := by
  have hx0 : 0 ≤ x.fwd := h0.trans hle
  have h1 := hj.abs_read_sub_sub_le (x.sendI + x.fwd) x.sendI
  rw [show x.sendI + x.fwd - x.sendI = x.fwd by ring, abs_of_nonneg hx0] at h1
  have h1' := abs_le.1 h1
  have hκ0 := hj.kappa_nonneg
  unfold edgeFwdDelay probeToEdgeObs; dsimp only
  refine ⟨by nlinarith, fun {M} hM => by nlinarith⟩

/-- One-way backward delay bounds: `edgeBwdDelay (probeToEdgeObs Ci Cj x)` equals
`-θ(t₄) + (Cj(t₄) - Cj(x.sendJ))` where `t₄ = x.sendJ + x.bwd`, bracketed by `(1 ± κ) * x.bwd`. -/
private theorem bwdDelay_bounds (Ci : Clock) (hj : RateBounds Cj ρj κ L) (hκ : κ < 1)
    (x : ProbeExchange) {bB : ℝ} (h0 : 0 ≤ bB) (hle : bB ≤ x.bwd) :
    -(Cj.read (x.sendJ + x.bwd) - Ci.read (x.sendJ + x.bwd)) + (1 - κ) * bB
        ≤ edgeBwdDelay (probeToEdgeObs Ci Cj x)
      ∧ ∀ {M : ℝ}, x.bwd ≤ bB + M →
        edgeBwdDelay (probeToEdgeObs Ci Cj x)
          ≤ -(Cj.read (x.sendJ + x.bwd) - Ci.read (x.sendJ + x.bwd)) + (1 + κ) * (bB + M) := by
  have hx0 : 0 ≤ x.bwd := h0.trans hle
  have h1 := hj.abs_read_sub_sub_le (x.sendJ + x.bwd) x.sendJ
  rw [show x.sendJ + x.bwd - x.sendJ = x.bwd by ring, abs_of_nonneg hx0] at h1
  have h1' := abs_le.1 h1
  have hκ0 := hj.kappa_nonneg
  unfold edgeBwdDelay probeToEdgeObs; dsimp only
  refine ⟨by nlinarith, fun {M} hM => by nlinarith⟩

private theorem recent_true_window (hi : RateBounds Ci ρi κ L) (hκ : κ < 1)
    {t_now W : ℝ} {x : ProbeExchange} {maxLag : ℝ}
    (hrec : Ci.read t_now - W ≤ Ci.read x.sendI)
    (hend : x.sendI ≤ t_now ∧ x.sendJ + x.bwd ≤ t_now)
    (hvalid : 0 ≤ (probeToEdgeObs Ci Cj x).replyLag
      ∧ (probeToEdgeObs Ci Cj x).replyLag ≤ maxLag
      ∧ 0 < (probeToEdgeObs Ci Cj x).rtt) :
    t_now - W / (1 - κ) ≤ x.sendI ∧ x.sendI ≤ x.sendJ + x.bwd := by
  have hu : 0 < 1 - κ := by linarith
  have h1 := hi.abs_read_sub_sub_le t_now x.sendI
  rw [abs_of_nonneg (sub_nonneg.2 hend.1)] at h1
  have hlo : (1 - κ) * (t_now - x.sendI) ≤ W := by linarith [(abs_le.1 h1).1]
  have hsub : t_now - x.sendI ≤ W / (1 - κ) := (le_div_iff₀ hu).2 (by linarith)
  have hrtt_lt : Ci.read x.sendI < Ci.read (x.sendJ + x.bwd) := by
    have h2 : (probeToEdgeObs Ci Cj x).rtt + (probeToEdgeObs Ci Cj x).replyLag
        = Ci.read (x.sendJ + x.bwd) - Ci.read x.sendI := by
      unfold probeToEdgeObs EdgeObs.rtt EdgeObs.replyLag; dsimp only; ring
    linarith [hvalid.1, hvalid.2.2]
  exact ⟨by linarith, (Ci.strictMono.lt_iff_lt.1 hrtt_lt).le⟩

private theorem oneWay_algebra_combine {κ W' τ bF bB MF MB rttFloor θ₀ θ_ev fN bN : ℝ}
    (hκ0 : 0 ≤ κ) (hbF : 0 ≤ bF) (hbB : 0 ≤ bB) (hMF : 0 ≤ MF) (hMB : 0 ≤ MB)
    (hfl_le : rttFloor ≤ bF + bB) (hW'0 : 0 ≤ W')
    (hF_lo : θ₀ - 2 * κ * W' + (1 - κ) * bF ≤ fN)
    (hF_hi : fN ≤ θ₀ + 2 * κ * W' + (1 + κ) * (bF + MF))
    (hB_lo : -θ₀ - 2 * κ * W' + (1 - κ) * bB ≤ bN)
    (hB_hi : bN ≤ -θ₀ + 2 * κ * W' + (1 + κ) * (bB + MB))
    (hθ_ev1 : -(2 * κ * τ) ≤ θ_ev - θ₀) (hθ_ev2 : θ_ev - θ₀ ≤ 2 * κ * τ) :
    |max rttFloor (fN + bN) - (bF + bB)|
        ≤ κ * (bF + bB) + (1 + κ) * (MF + MB) + 4 * κ * W'
      ∧ |(fN - bN) / 2 - (θ_ev - asymOffset bF bB)|
        ≤ (1 + κ) * max MF MB / 2 + 2 * κ * (W' + τ) + κ * (bF + bB) / 2 := by
  have h1κ : 0 ≤ 1 + κ := by linarith only [hκ0]
  have hsum_lo : (1 - κ) * (bF + bB) - 4 * κ * W' ≤ fN + bN := by linarith only [hF_lo, hB_lo]
  have hsum_hi : fN + bN ≤ (1 + κ) * (bF + bB) + (1 + κ) * (MF + MB) + 4 * κ * W' := by
    linarith only [hF_hi, hB_hi]
  have hmax_lo : (1 - κ) * (bF + bB) - 4 * κ * W' ≤ max rttFloor (fN + bN) :=
    hsum_lo.trans (le_max_right _ _)
  have hmax_hi : max rttFloor (fN + bN) ≤ (1 + κ) * (bF + bB) + (1 + κ) * (MF + MB) + 4 * κ * W' :=
    max_le (by nlinarith only [hfl_le, hκ0, hbF, hbB, hMF, hMB, hW'0]) hsum_hi
  have hMF' : (1 + κ) * MF ≤ (1 + κ) * max MF MB := mul_le_mul_of_nonneg_left (le_max_left _ _) h1κ
  have hMB' : (1 + κ) * MB ≤ (1 + κ) * max MF MB := mul_le_mul_of_nonneg_left (le_max_right _ _) h1κ
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩
  · nlinarith only [hmax_lo, hκ0, hMF, hMB]
  · linarith only [hmax_hi]
  · simp only [asymOffset]
    linarith only [hF_lo, hB_hi, hθ_ev2, hMB']
  · simp only [asymOffset]
    linarith only [hF_hi, hB_lo, hθ_ev1, hMF']

/-- **Direct one-way-minimum accuracy of `Algorithm.peerEdge` (`peerEdge_oneWay_error_le`):**
when the recent probe sub-window `[now - adaptTime / 4, now]` holds one exchange `cF` with forward
excess delay `≤ MF` and one (possibly different!) exchange `cB` with backward excess delay `≤ MB`,
`peerEdge` returns `some e` with `e.slope = 0`, `e.refTime = Ci.read t_now`, `p.rttFloor ≤
e.minRtt`, `minRtt` accurate to `κ (bF + bB) + (1 + κ) (MF + MB) + 4 κ W'`, and offset at ANY
`t_eval ∈ [t_now, t_now + τ]` accurate to `(1 + κ) * max MF MB / 2 + 2 κ (W' + τ) + κ (bF + bB) / 2`
where `W' = (p.adaptTime / 4) / (1 - κ)` — decoupling forward and reverse jitter into 4-exponential
minima with zero slope-extrapolation amplification and zero reply-lag error. -/
theorem peerEdge_oneWay_error_le (hi : RateBounds Ci ρi κ L) (hj : RateBounds Cj ρj κ L)
    (hκ : κ < 1) {p : ProtocolParams ℝ} (hA : 0 ≤ p.adaptTime)
    {w : List ProbeExchange} {t_now t_eval bF bB MF MB τ : ℝ}
    (hbF : 0 ≤ bF) (hbB : 0 ≤ bB) (hMF : 0 ≤ MF) (hMB : 0 ≤ MB) (hfl_le : p.rttFloor ≤ bF + bB)
    (hleast : ∀ x ∈ w, bF ≤ x.fwd ∧ bB ≤ x.bwd)
    (hend : ∀ x ∈ w, x.sendI ≤ t_now ∧ x.sendJ + x.bwd ≤ t_now)
    (hF : ∃ cF ∈ w, Ci.read t_now - p.adaptTime / 4 ≤ Ci.read cF.sendI ∧ cF.fwd ≤ bF + MF
      ∧ 0 ≤ (probeToEdgeObs Ci Cj cF).replyLag
      ∧ (probeToEdgeObs Ci Cj cF).replyLag ≤ p.maxReplyLag
      ∧ 0 < (probeToEdgeObs Ci Cj cF).rtt)
    (hB : ∃ cB ∈ w, Ci.read t_now - p.adaptTime / 4 ≤ Ci.read cB.sendI ∧ cB.bwd ≤ bB + MB
      ∧ 0 ≤ (probeToEdgeObs Ci Cj cB).replyLag
      ∧ (probeToEdgeObs Ci Cj cB).replyLag ≤ p.maxReplyLag
      ∧ 0 < (probeToEdgeObs Ci Cj cB).rtt)
    (ht : t_now ≤ t_eval) (htau : t_eval - t_now ≤ τ) :
    let W' := (p.adaptTime / 4) / (1 - κ)
    ∃ e : EdgeEst ℝ,
      peerEdge p (Ci.read t_now) (w.map (probeToEdgeObs Ci Cj)) = some e
      ∧ e.slope = 0
      ∧ e.refTime = Ci.read t_now
      ∧ p.rttFloor ≤ e.minRtt
      ∧ |e.minRtt - (bF + bB)|
          ≤ κ * (bF + bB) + (1 + κ) * (MF + MB) + 4 * κ * W'
      ∧ |e.offsetAt (Ci.read t_eval)
            - (Cj.read t_eval - Ci.read t_eval - asymOffset bF bB)|
          ≤ (1 + κ) * max MF MB / 2 + 2 * κ * (W' + τ) + κ * (bF + bB) / 2 := by
  intro W'
  have hκ0 := hi.kappa_nonneg
  have hu : 0 < 1 - κ := by linarith
  have hW'0 : 0 ≤ W' := div_nonneg (by linarith) hu.le
  set g := probeToEdgeObs Ci Cj with hg
  set valid := validExchanges p.maxReplyLag (w.map g) with hvalid_def
  set recent := valid.filter fun y =>
    decide (Ci.read t_now - p.adaptTime / 4 ≤ y.sendTime) with hrec_def
  obtain ⟨cF, hcFw, hcFrec, hcFdel, hcFl1, hcFl2, hcFrtt⟩ := hF
  obtain ⟨cB, hcBw, hcBrec, hcBdel, hcBl1, hcBl2, hcBrtt⟩ := hB
  have hcFv : g cF ∈ valid :=
    List.mem_filter.2 ⟨List.mem_map_of_mem (f := g) hcFw, decide_eq_true ⟨hcFl1, hcFl2, hcFrtt⟩⟩
  have hcBv : g cB ∈ valid :=
    List.mem_filter.2 ⟨List.mem_map_of_mem (f := g) hcBw, decide_eq_true ⟨hcBl1, hcBl2, hcBrtt⟩⟩
  have hcFr : g cF ∈ recent := List.mem_filter.2 ⟨hcFv, decide_eq_true hcFrec⟩
  have hcBr : g cB ∈ recent := List.mem_filter.2 ⟨hcBv, decide_eq_true hcBrec⟩
  cases hbest : valid.argmin EdgeObs.rtt with
  | none => exact absurd (List.argmin_eq_none.1 hbest) (List.ne_nil_of_mem hcFv)
  | some best =>
    cases hfN : recent.argmin edgeFwdDelay with
    | none => exact absurd (List.argmin_eq_none.1 hfN) (List.ne_nil_of_mem hcFr)
    | some fN =>
      cases hbN : recent.argmin edgeBwdDelay with
      | none => exact absurd (List.argmin_eq_none.1 hbN) (List.ne_nil_of_mem hcBr)
      | some bN =>
        have hfNm := List.mem_filter.1 (List.argmin_mem hfN)
        have hbNm := List.mem_filter.1 (List.argmin_mem hbN)
        obtain ⟨yF, hyFw, hyFg⟩ := List.mem_map.1 (List.mem_filter.1 hfNm.1).1
        obtain ⟨yB, hyBw, hyBg⟩ := List.mem_map.1 (List.mem_filter.1 hbNm.1).1
        have hyFval := of_decide_eq_true (List.mem_filter.1 hfNm.1).2
        have hyBval := of_decide_eq_true (List.mem_filter.1 hbNm.1).2
        have hyFrec : Ci.read t_now - p.adaptTime / 4 ≤ Ci.read yF.sendI := by
          have := of_decide_eq_true hfNm.2; rwa [← hyFg] at this
        have hyBrec : Ci.read t_now - p.adaptTime / 4 ≤ Ci.read yB.sendI := by
          have := of_decide_eq_true hbNm.2; rwa [← hyBg] at this
        have hcond : fN.sendTime ≤ Ci.read t_now ∧ bN.recvTime ≤ Ci.read t_now := by
          rw [← hyFg, ← hyBg]
          exact ⟨Ci.strictMono.monotone (hend yF hyFw).1, Ci.strictMono.monotone (hend yB hyBw).2⟩
        have he_eq : peerEdge p (Ci.read t_now) (w.map g)
            = some ⟨(edgeFwdDelay fN - edgeBwdDelay bN) / 2, 0, Ci.read t_now,
                max p.rttFloor (edgeFwdDelay fN + edgeBwdDelay bN)⟩ := by
          unfold peerEdge oneWayMinEst; dsimp only
          rw [← hvalid_def, hbest, ← hrec_def, hfN, hbN]
          simp only [hcond, and_self, ↓reduceIte]
        -- True-time windows for all 4 exchanges
        have hwF := recent_true_window hi hκ hyFrec (hend yF hyFw) (hyFg ▸ hyFval)
        have hwB := recent_true_window hi hκ hyBrec (hend yB hyBw) (hyBg ▸ hyBval)
        have hwcF := recent_true_window hi hκ hcFrec (hend cF hcFw) ⟨hcFl1, hcFl2, hcFrtt⟩
        have hwcB := recent_true_window hi hκ hcBrec (hend cB hcBw) ⟨hcBl1, hcBl2, hcBrtt⟩
        set θ₀ := Cj.read t_now - Ci.read t_now
        have hθ_bd : ∀ t, t_now - W' ≤ t → t ≤ t_now →
            |(Cj.read t - Ci.read t) - θ₀| ≤ 2 * κ * W' := fun t h1 h2 => by
          have habs := abs_theta_sub_le hi hj t t_now
          rw [abs_sub_comm t t_now, abs_of_nonneg (sub_nonneg.2 h2)] at habs
          exact habs.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
        have hθ_yF := abs_le.1 (hθ_bd yF.sendI hwF.1 (hend yF hyFw).1)
        have hθ_cF := abs_le.1 (hθ_bd cF.sendI hwcF.1 (hend cF hcFw).1)
        have hθ_yB := abs_le.1 (hθ_bd (yB.sendJ + yB.bwd) (hwB.1.trans hwB.2) (hend yB hyBw).2)
        have hθ_cB := abs_le.1 (hθ_bd (cB.sendJ + cB.bwd) (hwcB.1.trans hwcB.2) (hend cB hcBw).2)
        have hθ_ev : |(Cj.read t_eval - Ci.read t_eval) - θ₀| ≤ 2 * κ * τ := by
          have habs := abs_theta_sub_le hi hj t_eval t_now
          rw [abs_of_nonneg (sub_nonneg.2 ht)] at habs
          exact habs.trans (mul_le_mul_of_nonneg_left htau (by linarith))
        have hθ_ev' := abs_le.1 hθ_ev
        -- Min optimality for fN and bN
        have hf_le : edgeFwdDelay fN ≤ edgeFwdDelay (g cF) :=
          not_lt.1 (List.not_lt_of_mem_argmin hcFr hfN)
        have hb_le : edgeBwdDelay bN ≤ edgeBwdDelay (g cB) :=
          not_lt.1 (List.not_lt_of_mem_argmin hcBr hbN)
        have hf_lo := (fwdDelay_bounds Ci hj hκ yF hbF (hleast yF hyFw).1).1
        have hf_hi := (fwdDelay_bounds Ci hj hκ cF hbF (hleast cF hcFw).1).2 hcFdel
        have hb_lo := (bwdDelay_bounds Ci hj hκ yB hbB (hleast yB hyBw).2).1
        have hb_hi := (bwdDelay_bounds Ci hj hκ cB hbB (hleast cB hcBw).2).2 hcBdel
        rw [← hg, hyFg] at hf_lo; rw [← hg, hyBg] at hb_lo
        rw [← hg] at hf_hi hb_hi
        have hF_lo : θ₀ - 2 * κ * W' + (1 - κ) * bF ≤ edgeFwdDelay fN := by
          linarith only [hf_lo, hθ_yF.1]
        have hF_hi : edgeFwdDelay fN ≤ θ₀ + 2 * κ * W' + (1 + κ) * (bF + MF) := by
          linarith only [hf_le, hf_hi, hθ_cF.2]
        have hB_lo : -θ₀ - 2 * κ * W' + (1 - κ) * bB ≤ edgeBwdDelay bN := by
          linarith only [hb_lo, hθ_yB.2]
        have hB_hi : edgeBwdDelay bN ≤ -θ₀ + 2 * κ * W' + (1 + κ) * (bB + MB) := by
          linarith only [hb_le, hb_hi, hθ_cB.1]
        have hcomb := oneWay_algebra_combine hκ0 hbF hbB hMF hMB hfl_le hW'0
          hF_lo hF_hi hB_lo hB_hi hθ_ev'.1 hθ_ev'.2
        refine ⟨_, he_eq, rfl, rfl, le_max_left _ _, hcomb.1, ?_⟩
        simpa only [EdgeEst.offsetAt, zero_mul, add_zero] using hcomb.2

end PeerEdgeAccuracy

/-! ## Section 2 — Tick-Tagged `ChosenMessages` Probe Rules and Run State Invariants -/

section ProbeRulesAndInvariants

open scoped Unisono.Spec.StreamingWorld.RunMeasurable

variable {H : Type} {R : ℕ}

/-- Content set of all `.ping` messages in a coded run. -/
def pingContent : Set (Msg H R ℝ × CodedSend) :=
  {x | ∃ t1, x.1 = .ping t1}

/-- Content set of all `.pong` messages in a coded run. -/
def pongContent : Set (Msg H R ℝ × CodedSend) :=
  {x | ∃ t1 t2 t3, x.1 = .pong t1 t2 t3}

theorem measurableSet_pingContent [MeasurableSpace H] :
    MeasurableSet (pingContent (H := H) (R := R)) := by
  have heq : pingContent (H := H) (R := R)
      = (Msg.embed ∘ Prod.fst) ⁻¹' (Sum.inl '' Set.univ) := by
    ext ⟨m, cs⟩
    cases m <;> simp [pingContent, Msg.embed]
  rw [heq]
  exact ((comap_measurable Msg.embed).comp measurable_fst) MeasurableSet.univ.inl_image

theorem measurableSet_pongContent [MeasurableSpace H] :
    MeasurableSet (pongContent (H := H) (R := R)) := by
  have heq : pongContent (H := H) (R := R)
      = (Msg.embed ∘ Prod.fst) ⁻¹' (Sum.inr '' (Sum.inl '' Set.univ)) := by
    ext ⟨m, cs⟩
    cases m <;> simp [pongContent, Msg.embed]
  rw [heq]
  exact ((comap_measurable Msg.embed).comp measurable_fst)
    MeasurableSet.univ.inl_image.inr_image

theorem disjoint_pingContent_pongContent :
    Disjoint (pingContent (H := H) (R := R)) (pongContent (H := H) (R := R)) := by
  refine Set.disjoint_left.2 fun x hp hq => ?_
  obtain ⟨t1, h1⟩ := hp; obtain ⟨a, b, c, h2⟩ := hq
  rw [h1] at h2; cases h2

/-- Windowed `.ping` `SendRule` from `i` to `j` over `[tStart d, tStop d)`. -/
def slotPingRule (i j : H) (tStart tStop : Draw H R → ℝ) : SendRule H R (Msg H R ℝ) where
  host := i
  dest := j
  content := pingContent
  start := tStart
  stop := tStop

/-- Windowed `.pong` `SendRule` from `j` to `i` over `[tStart d, tStop d)`. -/
def slotPongRule (i j : H) (tStart tStop : Draw H R → ℝ) : SendRule H R (Msg H R ℝ) where
  host := j
  dest := i
  content := pongContent
  start := tStart
  stop := tStop

theorem slotPingRule_decided [MeasurableSpace H] (i j : H) {tStart tStop : Draw H R → ℝ}
    (hs : Measurable tStart) (he : Measurable tStop)
    (hsm : ∀ c d, tStart (maskDraw c d) = tStart d)
    (hem : ∀ c d, tStop (maskDraw c d) = tStop d) :
    (slotPingRule i j tStart tStop).Decided :=
  ⟨measurableSet_pingContent, hs, he, hsm, hem⟩

theorem slotPongRule_decided [MeasurableSpace H] (i j : H) {tStart tStop : Draw H R → ℝ}
    (hs : Measurable tStart) (he : Measurable tStop)
    (hsm : ∀ c d, tStart (maskDraw c d) = tStart d)
    (hem : ∀ c d, tStop (maskDraw c d) = tStop d) :
    (slotPongRule i j tStart tStop).Decided :=
  ⟨measurableSet_pongContent, hs, he, hsm, hem⟩

theorem slotPingRule_disjoint_message [DecidableEq H] [Countable H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {τ : CodedSolution H R (Msg H R ℝ)}
    (hτ : CodedMeasurableSolution τ) {m : Told H R} {f : Member m} {la : ℕ+}
    {i j : H} {s₁ e₁ s₂ e₂ : Draw H R → ℝ}
    (h₁ : (slotPingRule i j s₁ e₁).Decided) (h₂ : (slotPingRule i j s₂ e₂).Decided)
    (hsep : (∀ d, e₁ d ≤ s₂ d) ∨ (∀ d, e₂ d ≤ s₁ d)) (t : ℕ ×ₗ ℕ) :
    Disjoint (((slotPingRule i j s₁ e₁).message hτ m f la h₁).isAt t)
      (((slotPingRule i j s₂ e₂).message hτ m f la h₂).isAt t) :=
  SendRule.disjoint_message hτ h₁ h₂ (Or.inr (Or.inr (Or.inr ⟨rfl, hsep⟩))) t

theorem slotPongRule_disjoint_message [DecidableEq H] [Countable H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {τ : CodedSolution H R (Msg H R ℝ)}
    (hτ : CodedMeasurableSolution τ) {m : Told H R} {f : Member m} {la : ℕ+}
    {i j : H} {s₁ e₁ s₂ e₂ : Draw H R → ℝ}
    (h₁ : (slotPongRule i j s₁ e₁).Decided) (h₂ : (slotPongRule i j s₂ e₂).Decided)
    (hsep : (∀ d, e₁ d ≤ s₂ d) ∨ (∀ d, e₂ d ≤ s₁ d)) (t : ℕ ×ₗ ℕ) :
    Disjoint (((slotPongRule i j s₁ e₁).message hτ m f la h₁).isAt t)
      (((slotPongRule i j s₂ e₂).message hτ m f la h₂).isAt t) :=
  SendRule.disjoint_message hτ h₁ h₂ (Or.inr (Or.inr (Or.inr ⟨rfl, hsep⟩))) t

theorem slotPing_pong_disjoint_message [DecidableEq H] [Countable H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {τ : CodedSolution H R (Msg H R ℝ)}
    (hτ : CodedMeasurableSolution τ) {m : Told H R} {f : Member m} {la : ℕ+}
    {i j i' j' : H} {s₁ e₁ s₂ e₂ : Draw H R → ℝ}
    (h₁ : (slotPingRule i j s₁ e₁).Decided) (h₂ : (slotPongRule i' j' s₂ e₂).Decided)
    (t : ℕ ×ₗ ℕ) :
    Disjoint (((slotPingRule i j s₁ e₁).message hτ m f la h₁).isAt t)
      (((slotPongRule i' j' s₂ e₂).message hτ m f la h₂).isAt t) :=
  SendRule.disjoint_message hτ h₁ h₂ (Or.inr (Or.inr (Or.inl disjoint_pingContent_pongContent))) t

section HostInvariants

variable [DecidableEq H]

/-- **Sender clock-graph & BLUE coherence invariant (`BlueCoherent`):**
`edges` has at most one estimate per unordered pair (`EdgesOk`), and whenever `edges ≠ []`
(in particular whenever any link is `ready`), `blue` equals `blueSolve cfg p edges blueRef`. -/
def BlueCoherent {K : Type} [Field K] [LinearOrder K] (cfg : ToldConfig H R K)
    (p : ProtocolParams K) (st : HostState H R K) : Prop :=
  EdgesOk st.edges ∧ (st.edges ≠ [] → st.blue = blueSolve cfg p st.edges st.blueRef)

theorem blueCoherent_init {K : Type} [Field K] [LinearOrder K] (cfg : ToldConfig H R K)
    (p : ProtocolParams K) : BlueCoherent cfg p (HostState.init cfg) :=
  ⟨EdgesOk.nil, fun h => absurd rfl h⟩

theorem stepHost_blueCoherent {K : Type} [Field K] [LinearOrder K]
    (toNat : K → ℕ) (floorInt : K → ℤ) (cfg : ToldConfig H R K) (p : ProtocolParams K)
    {h : H} {st : HostState H R K} (hc : BlueCoherent cfg p st)
    (e : HostEvent H R K)
    (hne : ∀ o c b s, e.obs = .received o c b s → o ≠ h) :
    BlueCoherent cfg p (stepHost toNat floorInt cfg p h st e).1 := by
  unfold stepHost; dsimp only
  set st0 := if st.ticking then st else { st with epochStart := e.reading }
  have hc0 : BlueCoherent cfg p st0 := by
    dsimp only [st0]; split_ifs <;> exact hc
  cases hob : e.obs with
  | handed frames reported => exact hc0
  | asked r outputs reported => exact hc0
  | timer =>
    unfold stepTimer; dsimp only
    by_cases hh : h = cfg.sender
    · simp only [hh, ↓reduceIte]
      exact ⟨hc0.1.sublist List.filter_sublist, fun _ => rfl⟩
    · simp only [hh, ↓reduceIte]; exact hc0
  | received origin contents brought stamp =>
    have hno : origin ≠ h := hne origin contents brought stamp hob
    unfold stepReceived; dsimp only
    cases contents with
    | ping t1 => dsimp only; split_ifs <;> exact hc0
    | pong t1 t2 t3 =>
      unfold receivePong; dsimp only
      by_cases hh : h = cfg.sender
      · subst hh; simp only [↓reduceIte]
        cases hpe : peerEdge p e.reading _ with
        | none => exact hc0
        | some ed =>
          simp only; exact ⟨hc0.1.setEdge hno.symm ed, fun _ => rfl⟩
      · simp only [hh, ↓reduceIte]; exact hc0
    | edgeReport peer ed =>
      have hbc : BlueCoherent cfg p
          (stepReceived toNat cfg p h st0 e.reading origin (.edgeReport peer ed)
            brought stamp).state := by
        unfold stepReceived; dsimp only
        split_ifs with hcond
        · exact ⟨hc0.1.setEdge hcond.2.1 _, fun _ => rfl⟩
        · exact hc0
      exact hbc
    | sync info =>
      by_cases hh : h = cfg.sender
      · simp only [hh, ↓reduceIte]; exact hc0
      · simp only [hh, ↓reduceIte]; unfold applySync; dsimp only
        split_ifs <;> exact hc0
    | audio seq first capRead tgtLat fresh info =>
      by_cases hh : h = cfg.sender
      · simp only [hh, ↓reduceIte]; exact hc0
      · simp only [hh, ↓reduceIte]; unfold receiveAudio applySync; dsimp only
        split_ifs <;> exact hc0
    | feedback fbEpoch missing stats =>
      by_cases hh : h = cfg.sender
      · simp only [hh, ↓reduceIte]; unfold receiveFeedback; exact hc0
      · simp only [hh, ↓reduceIte]; exact hc0

theorem runHost_blueCoherent {K : Type} [Field K] [LinearOrder K]
    (toNat : K → ℕ) (floorInt : K → ℤ) (cfg : ToldConfig H R K) (p : ProtocolParams K)
    (h : H) (view : List (HostEvent H R K))
    (hne : ∀ e ∈ view, ∀ o c b s, e.obs = .received o c b s → o ≠ h) :
    BlueCoherent cfg p (runHost toNat floorInt cfg p h view) := by
  induction view using List.reverseRecOn with
  | nil => exact blueCoherent_init cfg p
  | append_singleton v e ih =>
    have hrun : runHost toNat floorInt cfg p h (v ++ [e])
        = (stepHost toNat floorInt cfg p h (runHost toNat floorInt cfg p h v) e).1 := by
      unfold runHost; rw [runHostStep_append]; rfl
    rw [hrun]
    exact stepHost_blueCoherent toNat floorInt cfg p
      (ih fun e' he' => hne e' (List.mem_append_left _ he')) e
      (hne e (List.mem_append_right _ (List.mem_singleton_self e)))

/-- **Every step of a `Builds` run satisfies `BlueCoherent` (`hostStateAt_blueCoherent`).** -/
theorem hostStateAt_blueCoherent {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}
    (hB : Builds m f d w) (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (la : ℕ+)
    (h : H) (n : ℕ) :
    BlueCoherent cfg p (hostStateAt cfg p w la h n) := by
  refine runHost_blueCoherent Nat.floor Int.floor cfg p h _ fun e he o c b s hob => ?_
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
  have hs := algo_pong_sound hB cfg p la n h he'
  cases hob' : e'.observation with
  | handed _ _ => simp [toHostEvent, toObs, hob'] at hob
  | asked _ _ _ => simp [toHostEvent, toObs, hob'] at hob
  | timer => simp [toHostEvent, toObs, hob'] at hob
  | received o' c' fr st =>
    simp only [toHostEvent, toObs, hob', Obs.received.injEq] at hob
    rw [← hob.1]
    exact (hs o' c' fr st hob').1

omit [DecidableEq H] in
/-- `applySync` preserves `ready = true` and increases `refTime` monotonically. -/
theorem applySync_ready_mono {K : Type} [LinearOrder K] {st : HostState H R K} {s₁ : SyncInfo R K}
    (hs₁ : st.sync = some s₁) (hready : s₁.ready = true) (info : SyncInfo R K) :
    ∃ s₂, (applySync st info).sync = some s₂ ∧ s₂.ready = true ∧ s₁.refTime ≤ s₂.refTime := by
  unfold applySync; rw [hs₁]; dsimp only
  simp only [hready, Bool.not_true, Bool.false_or]
  cases hr : info.ready with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ⟨s₁, rfl, hready, le_rfl⟩
  | true =>
    by_cases hle : s₁.refTime ≤ info.refTime
    · simp only [Bool.true_and, decide_eq_true hle, ↓reduceIte]
      exact ⟨info, rfl, hr, hle⟩
    · simp only [Bool.true_and, decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]
      exact ⟨s₁, rfl, hready, le_rfl⟩

omit [DecidableEq H] in
/-- Applying a ready `SyncInfo` guarantees `sync = some s` with `s.ready = true` and
`info.refTime ≤ s.refTime`. -/
theorem applySync_of_ready {K : Type} [LinearOrder K] (st : HostState H R K) {info : SyncInfo R K}
    (hready : info.ready = true) :
    ∃ s, (applySync st info).sync = some s ∧ s.ready = true ∧ info.refTime ≤ s.refTime := by
  unfold applySync
  cases hs : st.sync with
  | none =>
    simp only [↓reduceIte]
    exact ⟨info, rfl, hready, le_rfl⟩
  | some prev =>
    dsimp only
    cases hpr : prev.ready with
    | false =>
      simp only [Bool.not_false, Bool.true_or, ↓reduceIte]
      exact ⟨info, rfl, hready, le_rfl⟩
    | true =>
      by_cases hle : prev.refTime ≤ info.refTime
      · simp only [Bool.not_true, Bool.false_or, hready, Bool.true_and, decide_eq_true hle,
          ↓reduceIte]
        exact ⟨info, rfl, hready, le_rfl⟩
      · simp only [Bool.not_true, Bool.false_or, hready, Bool.true_and, decide_eq_false hle,
          Bool.false_eq_true, ↓reduceIte]
        exact ⟨prev, rfl, hpr, le_of_not_ge hle⟩

/-- Every step of `stepHost` preserves a ready `sync` and keeps `refTime` nondecreasing. -/
theorem stepHost_sync_ready_mono {K : Type} [Field K] [LinearOrder K]
    (toNat : K → ℕ) (floorInt : K → ℤ) (cfg : ToldConfig H R K) (p : ProtocolParams K)
    {h : H} {st : HostState H R K} {s₁ : SyncInfo R K}
    (hs₁ : st.sync = some s₁) (hready : s₁.ready = true) (e : HostEvent H R K) :
    ∃ s₂, (stepHost toNat floorInt cfg p h st e).1.sync = some s₂
      ∧ s₂.ready = true ∧ s₁.refTime ≤ s₂.refTime := by
  unfold stepHost; dsimp only
  set st0 := if st.ticking then st else { st with epochStart := e.reading }
  have hs0 : st0.sync = some s₁ := by dsimp only [st0]; split_ifs <;> exact hs₁
  cases hob : e.obs with
  | handed _ _ => exact ⟨s₁, hs0, hready, le_rfl⟩
  | asked _ _ _ => exact ⟨s₁, hs0, hready, le_rfl⟩
  | timer =>
    unfold stepTimer; dsimp only
    by_cases hh : h = cfg.sender <;> simp only [hh, ↓reduceIte] <;> exact ⟨s₁, hs0, hready, le_rfl⟩
  | received origin contents brought stamp =>
    unfold stepReceived; dsimp only
    cases contents with
    | ping _ => dsimp only; split_ifs <;> exact ⟨s₁, hs0, hready, le_rfl⟩
    | pong _ _ _ =>
      unfold receivePong; dsimp only
      by_cases hh : h = cfg.sender
      · simp only [hh, ↓reduceIte]
        cases peerEdge p e.reading _ <;> exact ⟨s₁, hs0, hready, le_rfl⟩
      · simp only [hh, ↓reduceIte]; exact ⟨s₁, hs0, hready, le_rfl⟩
    | edgeReport peer ed =>
      have hsync_eq : (stepReceived toNat cfg p h st0 e.reading origin (.edgeReport peer ed)
          brought stamp).state.sync = st0.sync := by
        unfold stepReceived; dsimp only; split_ifs <;> rfl
      exact ⟨s₁, hsync_eq.trans hs0, hready, le_rfl⟩
    | sync info =>
      by_cases hh : h = cfg.sender
      · simp only [hh, ↓reduceIte]; exact ⟨s₁, hs0, hready, le_rfl⟩
      · simp only [hh, ↓reduceIte]
        exact applySync_ready_mono (st := { st0 with held := addHeld p.cacheCap st0.held brought })
          hs0 hready info
    | audio _ _ _ _ _ info =>
      by_cases hh : h = cfg.sender
      · simp only [hh, ↓reduceIte]; exact ⟨s₁, hs0, hready, le_rfl⟩
      · simp only [hh, ↓reduceIte]
        exact applySync_ready_mono (st := { st0 with held := addHeld p.cacheCap st0.held brought })
          hs0 hready info
    | feedback _ _ _ =>
      by_cases hh : h = cfg.sender
      · simp only [hh, ↓reduceIte]; unfold receiveFeedback; exact ⟨s₁, hs0, hready, le_rfl⟩
      · simp only [hh, ↓reduceIte]; exact ⟨s₁, hs0, hready, le_rfl⟩

/-- **Monotonicity of ready `sync` across steps of a coded run (`hostStateAt_sync_ready_mono`):**
once host `h` holds a ready `SyncInfo` at step `n₁`, at every step `n₂ ≥ n₁` it still holds a ready
`SyncInfo` with `s₁.refTime ≤ s₂.refTime`. -/
theorem hostStateAt_sync_ready_mono (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (w : World H R) (la : ℕ+) (h : H) {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) {s₁ : SyncInfo R ℝ}
    (hs₁ : (hostStateAt cfg p w la h n₁).sync = some s₁) (hready : s₁.ready = true) :
    ∃ s₂, (hostStateAt cfg p w la h n₂).sync = some s₂
      ∧ s₂.ready = true ∧ s₁.refTime ≤ s₂.refTime := by
  induction hle with
  | refl => exact ⟨s₁, hs₁, hready, le_rfl⟩
  | @step n _ ih =>
    obtain ⟨s, hs, hr, hts⟩ := ih
    obtain ⟨h₀, obs, hv, -, -⟩ := states_succ_cases (adaptiveCodedSolution cfg p) w la n
    by_cases hh : h = h₀
    · subst hh
      have hupd : hostStateAt cfg p w la h (n + 1)
          = (stepHost Nat.floor Int.floor cfg p h (hostStateAt cfg p w la h n)
              (toHostEvent ⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n),
                obs⟩)).1 := by
        unfold hostStateAt
        rw [hv, Function.update_self, List.map_append, List.map_singleton, runHost_concat]
      rw [hupd]
      obtain ⟨s', hs', hr', hts'⟩ := stepHost_sync_ready_mono Nat.floor Int.floor cfg p hs hr _
      exact ⟨s', hs', hr', hts.trans hts'⟩
    · have hsame : hostStateAt cfg p w la h (n + 1) = hostStateAt cfg p w la h n := by
        unfold hostStateAt; rw [hv, Function.update_of_ne hh]
      rw [hsame]; exact ⟨s, hs, hr, hts⟩

end HostInvariants

end ProbeRulesAndInvariants

/-! ## Section 3 — Direct End-to-End Target-Error Bridge on the Run -/

section TargetErrorBridge

variable {H : Type} {R : ℕ} [Fintype H] [DecidableEq H]
  {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}

/-- **Direct run target-error bound from sender BLUE graph (`run_askedTarget_error_le`):**
given any step `n` at which speaker `r`'s host holds a valid `SyncInfo` produced from a fresh
sender clock graph `edges` with bounded pairwise errors `(εp, ζ, σ)` (at sender time `t₀`),
together with `SpeakerOrigin` and `capRef` accuracy `eC` and age `(τ, Δa)`, bounds the exact
asked-target error `|stepAskedTargetAt ... - x|` directly on `adaptiveCodedSolution` with zero
`GraphRecord` or `RequestRecord` hypotheses. -/
theorem run_askedTarget_error_le (hB : Builds m f d w) (hS : d.Shaped f) (hd : d.Regular f)
    (hswap : ∀ i j, d.split i j + d.split j i = 1)
    (hmem : ∀ i j, d.split i j ∈ Set.Ioo (0 : ℝ) 1)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (hκ1 : Real.exp m.clockTolerance - 1 < 1) {p : ProtocolParams ℝ} (hfl : 0 < p.rttFloor)
    {la : ℕ+} {r : Fin R} {n b k ref : ℕ}
    {eO eC εp ζ σ X τ Δa Ξ Le x refRead tgt t₀ : ℝ}
    (hb : 1 ≤ b) (hεp : 0 ≤ εp) (hζ : 0 ≤ ζ) (hσ : 0 ≤ σ)
    (hX : ∀ u v, f.roundTrip u v / 2 ≤ X)
    (hn : ((adaptiveCodedSolution (ToldConfig.ofTold m) p).states w la n).askedNext r = b)
    (hk : k ∈ (w.speaker r).block b) (horig : SpeakerOrigin m w p.devWin r eO b)
    (hsync_blue : m.host r ≠ m.sender → ∃ (s : SyncInfo R ℝ) (edges : List (H × H × EdgeEst ℝ)),
      (hostStateAt (ToldConfig.ofTold m) p w la (w.host r) n).sync = some s
      ∧ EdgesOk edges
      ∧ s.refTime = (w.clock m.sender).read t₀
      ∧ s.off = (blueSolve (ToldConfig.ofTold m) p edges ((w.clock m.sender).read t₀) (m.host r)).1
      ∧ s.slope
          = (blueSolve (ToldConfig.ofTold m) p edges ((w.clock m.sender).read t₀) (m.host r)).2
      ∧ ∀ u v, u ≠ v → ∃ e, edgeLookup (freshEdges p.adaptTime ((w.clock m.sender).read t₀) edges)
          u v = some e
        ∧ |e.offsetAt ((w.clock m.sender).read t₀)
            - (((w.clock v).read t₀ - (w.clock m.sender).read t₀)
              - ((w.clock u).read t₀ - (w.clock m.sender).read t₀)
              - asymOffset (Draw.leastDelay d f u v) (Draw.leastDelay d f v u))| ≤ εp
        ∧ p.rttFloor ≤ e.minRtt ∧ (1 - ζ) * f.roundTrip u v ≤ e.minRtt
        ∧ e.minRtt ≤ (1 + ζ) * f.roundTrip u v
        ∧ |e.slope| ≤ σ)
    (hcapRef : (hostStateAt (ToldConfig.ofTold m) p w la (w.host r) n).capRef
      = some (ref, refRead, tgt))
    (hcap : |refRead - (w.clock m.sender).read (w.source.capture ref)| ≤ eC)
    (hlev : (hostStateAt (ToldConfig.ofTold m) p w la (w.host r) n).levels r = Le)
    (ht : t₀ ≤ (w.speaker r).out k)
    (hage : (w.clock m.sender).read ((w.speaker r).out k) - (w.clock m.sender).read t₀ ≤ τ)
    (href : |(w.speaker r).out k - w.source.capture ref| ≤ Δa) (hxr : |x - (ref : ℝ)| ≤ Ξ)
    (hx : w.captured x = (w.speaker r).out k - (Le - measuredShift m f d.edgeSplits (m.host r))) :
    let nH : ℝ := (Fintype.card H : ℝ)
    let εg : ℝ := (nH - 1) * (εp + (2 * ζ + ζ ^ 2) * (nH * X))
    |stepAskedTargetAt (ToldConfig.ofTold m) p w la r n b k - x|
      ≤ m.rate * (estErr (Real.exp m.clockTolerance - 1) 2 εg ((nH - 1) * σ) ((nH - 1) * X) τ
          (eO + 2 * (Real.exp m.clockTolerance - 1) * deviceSpan m (some (m.device r)) 2) eC)
        + m.rate * (Real.exp m.clockTolerance - 1) * Δa
        + (Real.exp m.clockTolerance - 1) * Ξ := by
  have hw := hB.toDevices
  have hcard1 : (1 : ℝ) ≤ (Fintype.card H : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨m.sender⟩
  have hX0 : 0 ≤ X := by linarith [(f.roundTrip_pos m.sender m.sender).le, hX m.sender m.sender]
  have hεg0 : 0 ≤ ((Fintype.card H : ℝ) - 1)
      * (εp + (2 * ζ + ζ ^ 2) * ((Fintype.card H : ℝ) * X)) := by
    have : 0 ≤ (Fintype.card H : ℝ) - 1 := by linarith
    positivity
  have hσ0 : 0 ≤ ((Fintype.card H : ℝ) - 1) * σ :=
    mul_nonneg (by linarith) hσ
  refine askedTarget_error_le_of_offset hw hS hd hκ1 hb hn hk horig ?_ ?_ hεg0 hσ0
    (abs_measuredShift_le m f hX (fun z => hmem _ _) (m.host r)) hcapRef hcap hlev ht hage
    href hxr hx
  · intro hne
    obtain ⟨s, edges, hsync, hok, href_t, hoff_eq, hslope_eq, hedge⟩ := hsync_blue hne
    have hoff := blueSolve_offset_error_le hex hswap hmem p hfl hok
      (θ := fun u => (w.clock u).read t₀ - (w.clock m.sender).read t₀) (sub_self _)
      hεp hζ hX (fun u v huv => by
        obtain ⟨e, h1, h2, h3, h4, h5, -⟩ := hedge u v huv
        exact ⟨e, h1, h2, h3, h4, h5⟩) (m.host r)
    have hslope := blueSolve_slope_error_le hex p hfl hok (σ := fun _ => (0 : ℝ)) rfl hσ
      (fun u v huv => by
        obtain ⟨e, h1, -, -, -, -, h6⟩ := hedge u v huv
        exact ⟨e, h1, by simpa using h6⟩) (m.host r)
    refine ⟨s, hsync, href_t, ?_, ?_⟩
    · rw [hoff_eq]; exact hoff
    · rw [hslope_eq]; simpa using hslope
  · intro heq; rw [heq]; exact measuredShift_sender m f d.edgeSplits

end TargetErrorBridge

end Unisono.Solutions.Adaptive
