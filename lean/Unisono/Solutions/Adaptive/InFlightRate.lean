/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.InFlightLookBack
public import Unisono.Solutions.Adaptive.RunCoverTails
public import Unisono.Solutions.Adaptive.RunMaster
public import Unisono.Solutions.Adaptive.RunHorizon

/-!
# The records in flight have mean rate zero

The bound of the cost of a run of the adaptive algorithm
(`Unisono.Solutions.Adaptive.MeanSetup`) asks for a bound `F N` of the weight of the records in
flight in every round up to the step that covers the first `N` seconds, with mean rate zero.
This file gives one in the streaming model (`exists_inFlight_meanRate`).

In every round the records in flight of a speaker number at most a constant, the blocks of the
round, and a multiple of the shortest good look-back at the second of the grid before the round
begins (`card_inFlight_round_le`, from `ae_card_inFlight_lookGood_le` of
`Unisono.Solutions.Adaptive.InFlightLookBack`). The shortest good look-back has one exponential
tail at every second, so its largest value up to the time that covers the first `N` seconds has
mean rate zero (`LinTail.runMax_index`); the blocks of a round do when the number of rounds and
the blocks handed over between two timer events of the sender do.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open MeasureTheory ProbabilityTheory Filter
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal NNReal Topology

section Run

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m}
  {p : ProtocolParams ℝ} {w : World H R} {la : ℕ+} {d : Draw H R}

/-- **The records in flight of speaker `r` in round `t`** (`flightCard`), among the records made
before step `M`: those that carry a round of at most `t` and that the sender does not hold when
round `t` begins. -/
abbrev flightCard (m : Told H R) (p : ProtocolParams ℝ) (w : World H R) (la : ℕ+) (r : Fin R)
    (M t : ℕ) : ℕ :=
  ((Finset.range (netList (ToldConfig.ofTold m) p w la M r).length).filter fun i =>
    (recSeq (ToldConfig.ofTold m) p w la r i).round ≤ t
      ∧ stepKnown (ToldConfig.ofTold m) p w la (roundEnd (ToldConfig.ofTold m) p w la M) t r
        ≤ i).card

/-- **The blocks counted when round `t` begins** (`roundCounted`), for the rounds up to step
`M`. -/
abbrev roundCounted (m : Told H R) (p : ProtocolParams ℝ) (w : World H R) (la : ℕ+) (M t : ℕ) :
    ℕ :=
  stepBlocks (ToldConfig.ofTold m) p w la (roundEnd (ToldConfig.ofTold m) p w la M) t

/-- **The blocks of a round** (`roundCounted_sub_le`): a round up to the one after the round of
step `M` holds at most the length of the rounds in blocks plus a bound `Gx` of the blocks handed
over since the last timer event of the sender. -/
theorem roundCounted_sub_le (hT : 0 ≤ p.adaptTime) (hbd : 0 < (ToldConfig.ofTold m).blockDur)
    {M : ℕ} {Gx : ℝ}
    (hG : ∀ s' ≤ M, (timerBlocks (ToldConfig.ofTold m) p w la s' : ℝ) ≤ Gx) {t : ℕ}
    (ht : t ≤ (hostAt (ToldConfig.ofTold m) p w la M (ToldConfig.ofTold m).sender).epochId + 1) :
    (roundCounted m p w la M (t + 1) : ℝ) - roundCounted m p w la M t
      ≤ (((hostAt (ToldConfig.ofTold m) p w la M (ToldConfig.ofTold m).sender).epochId : ℝ) + 1)
          * (p.adaptTime / (ToldConfig.ofTold m).blockDur) + Gx := by
  have hG0 : 0 ≤ Gx := (Nat.cast_nonneg _).trans (hG 0 (Nat.zero_le _))
  have hq : 0 ≤ p.adaptTime / (ToldConfig.ofTold m).blockDur := div_nonneg hT hbd.le
  rcases Nat.lt_or_ge t
    ((hostAt (ToldConfig.ofTold m) p w la M (ToldConfig.ofTold m).sender).epochId + 1)
    with hlt | hge
  · have h := roundEnd_blocks_le (ToldConfig.ofTold m) p w la hT (s := M) (e := t)
      (Nat.lt_succ_iff.1 hlt)
    have hg := hG _ (roundEnd_le (ToldConfig.ofTold m) p w la M t)
    have ht1 : ((t + 1 : ℕ) : ℝ)
        ≤ ((hostAt (ToldConfig.ofTold m) p w la M (ToldConfig.ofTold m).sender).epochId : ℝ)
          + 1 := by exact_mod_cast hlt
    have hc : ((t + 1 : ℕ) : ℝ) * (p.adaptTime / (ToldConfig.ofTold m).blockDur)
        * (ToldConfig.ofTold m).blockDur = ((t + 1 : ℕ) : ℝ) * p.adaptTime := by
      rw [mul_assoc, div_mul_cancel₀ _ hbd.ne']
    have h5 : (roundCounted m p w la M (t + 1) : ℝ) - roundCounted m p w la M t
        ≤ ((t + 1 : ℕ) : ℝ) * (p.adaptTime / (ToldConfig.ofTold m).blockDur)
          + timerBlocks (ToldConfig.ofTold m) p w la
            (roundEnd (ToldConfig.ofTold m) p w la M t) := by
      refine le_of_mul_le_mul_right ?_ hbd
      rw [add_mul, hc]
      exact h
    have h6 := mul_le_mul_of_nonneg_right ht1 hq
    linarith
  · obtain rfl : t = (hostAt (ToldConfig.ofTold m) p w la M
        (ToldConfig.ofTold m).sender).epochId + 1 := le_antisymm ht hge
    have e1 : roundEnd (ToldConfig.ofTold m) p w la M
        ((hostAt (ToldConfig.ofTold m) p w la M (ToldConfig.ofTold m).sender).epochId + 1)
        = M := roundEnd_of_le (ToldConfig.ofTold m) p w la (Nat.le_succ _)
    have e2 : roundEnd (ToldConfig.ofTold m) p w la M
        (hostAt (ToldConfig.ofTold m) p w la M (ToldConfig.ofTold m).sender).epochId = M :=
      roundEnd_of_le (ToldConfig.ofTold m) p w la le_rfl
    have e3 : roundCounted m p w la M
          ((hostAt (ToldConfig.ofTold m) p w la M (ToldConfig.ofTold m).sender).epochId + 1 + 1)
        = roundCounted m p w la M
          ((hostAt (ToldConfig.ofTold m) p w la M (ToldConfig.ofTold m).sender).epochId + 1) := by
      show (hostAt (ToldConfig.ofTold m) p w la (roundEnd (ToldConfig.ofTold m) p w la M
          ((hostAt (ToldConfig.ofTold m) p w la M (ToldConfig.ofTold m).sender).epochId + 1))
          (ToldConfig.ofTold m).sender).capCount
        = (hostAt (ToldConfig.ofTold m) p w la (roundEnd (ToldConfig.ofTold m) p w la M
          (hostAt (ToldConfig.ofTold m) p w la M (ToldConfig.ofTold m).sender).epochId)
          (ToldConfig.ofTold m).sender).capCount
      rw [e1, e2]
    rw [e3, sub_self]
    exact add_nonneg (mul_nonneg (by positivity) hq) hG0

/-- **The records in flight of a speaker in every round** (`card_inFlight_round_le`). In a run
read from a draw, at the step `Mx` after a time `Tx`: suppose that `Gx` bounds the blocks handed
over since the last timer event of the sender, and that, for a speaker on a host other than the
sender, the records in flight in round `e + 1` number at most the capacity of the cache, the
size of a group, the blocks of the round, `1`, and `a V j + b` for the second `j` of a time by
which the blocks counted when the round begins are handed over. Then in every round up to the
one after the round of step `Mx` the records in flight of the speaker number at most the
capacity of the cache, the size of a group, a bound of the blocks of a round, `1`, the blocks
captured before time `0`, and `a` times the largest `V j` up to the second of `Tx`, plus `b`. -/
theorem card_inFlight_round_le [Countable H] (hB : Builds m f d w)
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d) (hmax : 0 ≤ p.maxLat)
    (hT : 0 ≤ p.adaptTime) (hbd : 0 < (ToldConfig.ofTold m).blockDur)
    (hoff : |d.offset m.sender| ≤ f.offsetRange) {Mx : ℕ} {Tx Gx : ℝ}
    (hstep : Mx = stepAfter (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la hR.passes Tx)
    (hG : ∀ s' ≤ Mx, (timerBlocks (ToldConfig.ofTold m) p w la s' : ℝ) ≤ Gx)
    (r : Fin R) {V : ℕ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hV0 : ∀ j, 0 ≤ V j)
    (hV : m.host r ≠ m.sender → ∀ (e : ℕ) (τ : ℝ), 0 ≤ τ →
      τ ≤ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la
        (roundEnd (ToldConfig.ofTold m) p w la Mx e) →
      (∀ b < (hostAt (ToldConfig.ofTold m) p w la (roundEnd (ToldConfig.ofTold m) p w la Mx e)
        (ToldConfig.ofTold m).sender).capCount, w.source.handed b ≤ τ) →
      (flightCard m p w la r Mx (e + 1) : ℝ)
        ≤ p.cacheCap + ((p.fecK : ℕ) : ℝ)
          + ((roundCounted m p w la Mx (e + 1 + 1) : ℝ) - roundCounted m p w la Mx (e + 1))
          + 1 + (a * V ⌊τ⌋₊ + b))
    {e : ℕ}
    (he : e ≤ (hostAt (ToldConfig.ofTold m) p w la Mx (ToldConfig.ofTold m).sender).epochId
      + 1) :
    (flightCard m p w la r Mx e : ℝ)
      ≤ p.cacheCap + ((p.fecK : ℕ) : ℝ)
        + ((((hostAt (ToldConfig.ofTold m) p w la Mx (ToldConfig.ofTold m).sender).epochId : ℝ)
            + 1) * (p.adaptTime / (ToldConfig.ofTold m).blockDur) + Gx)
        + 1 + captureZeroBound m f / capBlockSpanLo m + (a * runMax V ⌊Tx⌋₊ + b) := by
  have hlo := capBlockSpanLo_pos m
  have hZ := captureZeroBound_nonneg m f
  have hZ0 : 0 ≤ captureZeroBound m f / capBlockSpanLo m := div_nonneg hZ hlo.le
  have hrun0 : 0 ≤ a * runMax V ⌊Tx⌋₊ + b :=
    add_nonneg (mul_nonneg ha ((hV0 0).trans (le_runMax V (Nat.zero_le _)))) hb
  have hbase := card_inFlight_le_blocks hB.toDevices p la hmax r Mx e
  have hRL := roundCounted_sub_le (m := m) (w := w) (la := la) hT hbd hG he
  by_cases hloc : (ToldConfig.ofTold m).host r = (ToldConfig.ofTold m).sender
  · rw [ite_eq_left hloc] at hbase
    linarith
  rw [ite_eq_right hloc, sub_zero] at hbase
  cases e with
  | zero =>
    have h0 : (roundCounted m p w la Mx 0 : ℝ) = 0 := Nat.cast_zero
    linarith
  | succ e' =>
    set τ : ℝ := min ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la
      (roundEnd (ToldConfig.ofTold m) p w la Mx e')) Tx with hτ
    have hτb : ∀ b < (hostAt (ToldConfig.ofTold m) p w la
        (roundEnd (ToldConfig.ofTold m) p w la Mx e') (ToldConfig.ofTold m).sender).capCount,
        w.source.handed b ≤ τ := by
      intro b hb
      obtain ⟨n, hn, htime⟩ := handed_step_lt hR hb
      rw [← htime]
      refine le_min (CodedSolution.eventTime_mono _ w la hn.le) ?_
      have hlt : n < stepAfter (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la
          hR.passes Tx := by
        rw [← hstep]
        exact hn.trans_le (roundEnd_le (ToldConfig.ofTold m) p w la Mx e')
      exact eventTime_le_of_lt_stepAfter _ w la hR.passes hlt
    rcases lt_or_ge τ 0 with hneg | hpos
    · have hcap := capCount_le_of_handed hB hR.regular hR.shaped (b₀ := 0)
        (x := d.captureAtM f 0) hτb (by rw [zero_mul])
      rw [Nat.cast_zero, zero_add] at hcap
      have hc0 := abs_le.1 (streaming_abs_capture_zero_le hB hR.shaped hoff)
      rw [(builds_times_eq_AtM hB hR.regular hR.shaped).1] at hc0
      have hm : max 0 (τ - d.captureAtM f 0) / capBlockSpanLo m
          ≤ captureZeroBound m f / capBlockSpanLo m :=
        div_le_div_of_nonneg_right (max_le hZ (by linarith [hc0.1])) hlo.le
      have hsb : (roundCounted m p w la Mx (e' + 1) : ℝ)
          = ((hostAt (ToldConfig.ofTold m) p w la (roundEnd (ToldConfig.ofTold m) p w la Mx e')
            (ToldConfig.ofTold m).sender).capCount : ℝ) := rfl
      linarith
    · have h1 := hV hloc e' τ hpos (min_le_left _ _) hτb
      have hfl : ⌊τ⌋₊ ≤ ⌊Tx⌋₊ := Nat.floor_le_floor (min_le_right _ Tx)
      have hV' := mul_le_mul_of_nonneg_left (le_runMax V hfl) ha
      linarith

end Run

section Rate

variable {H : Type} {R : ℕ} [DecidableEq H] [Fintype H] {m : Told H R} {f : Member m}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}

/-- **A bound with mean rate zero of the weight of the records in flight**
(`exists_inFlight_meanRate`). In the streaming model, when the delays of the links, the pauses
of the hosts, the storms on the medium of every host and on the shared channel, and the
handling jitter of the capture device have exponential moments, the fresh audio lane has room
for the blocks of one limiter window, and the feedback lane has room for one message per timer
event: for the steps `s N` after times `T N` that exceed `N` by a variable with an exponential
tail whose factor grows linearly, there is a bound `F N` of the weight of the records in flight
in every round up to the one after the round of step `s N`, with mean rate zero. The number of
rounds and a bound `G N` of the blocks handed over between two timer events of the sender are
assumed to have mean rate zero. -/
theorem exists_inFlight_meanRate (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (la : ℕ+) (c : Weights) (u : ℝ)
    {adaptTime : ℝ} (hadapt : 0 < adaptTime) {Nw : ℕ}
    (hmsg : (m.captureBuffer + Nw) + (paramsOfTold m la c u adaptTime).fecParities
        * ((m.captureBuffer + Nw) / ((paramsOfTold m la c u adaptTime).fecK : ℕ) + 1)
        + ((paramsOfTold m la c u adaptTime).fecParities + 1)
      ≤ (paramsOfTold m la c u adaptTime).freshMsgs)
    (hfr : (paramsOfTold m la c u adaptTime).freshMsgs * (ToldConfig.ofTold m).capBlock
      ≤ (paramsOfTold m la c u adaptTime).freshFrames)
    (hNw : Real.exp m.clockTolerance * (ToldConfig.ofTold m).rateBound
      ≤ Real.exp (-m.clockTolerance) * ((((Nw + 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate))
    {θ M θj Mj θd Md : ℝ} (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : ∀ h, SubExpLaw (f.stormLaw h) θ M) (hstS : ∀ h, f.stormRate h * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (hjit : JitterSubExp f θj Mj) (hdev : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (hbuf : capBlockSpanHi m + quietJitterBound m θd Md
      ≤ ((m.captureBuffer - 1 : ℕ) : ℝ) * capBlockSpanLo m)
    (htick : 0 < (paramsOfTold m la c u adaptTime).tick)
    (hroom : ⌊(ToldConfig.ofTold m).rateBound / (paramsOfTold m la c u adaptTime).tick⌋₊ + 1
      ≤ (paramsOfTold m la c u adaptTime).fbMsgs)
    (hbd : 0 < (ToldConfig.ofTold m).blockDur)
    {T : ℕ → Ω → ℝ} (hT : LinTail P (fun N ω => T N ω - (N : ℝ))) {s : Ω → ℕ → ℕ}
    (hs : ∀ᵐ ω ∂P, ∀ N, ∃ hpass : ∀ t : Time, ∃ n, t < (adaptiveCodedSolution
        (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)).eventTime (world ω) la n,
      s ω N = stepAfter (adaptiveCodedSolution (ToldConfig.ofTold m)
        (paramsOfTold m la c u adaptTime)) (world ω) la hpass (T N ω))
    {G : ℕ → Ω → ℝ}
    (hG : ∀ᵐ ω ∂P, ∀ N, ∀ s' ≤ s ω N, (timerBlocks (ToldConfig.ofTold m)
      (paramsOfTold m la c u adaptTime) (world ω) la s' : ℝ) ≤ G N ω)
    (hG0 : MeanRateLe P G 0)
    (hRd : MeanRateLe P
      (fun N ω => (senderRound m (world ω) la c u adaptTime (s ω N) : ℝ)) 0) :
    ∃ F : ℕ → Ω → ℝ, MeanRateLe P F 0
      ∧ ∀ᵐ ω ∂P, ∀ N : ℕ, ∀ e ≤ senderRound m (world ω) la c u adaptTime (s ω N) + 1,
        (runObsRecords (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (world ω) la
          (roundEnds m (world ω) la c u adaptTime (s ω N)) (s ω N)
          (senderRound m (world ω) la c u adaptTime (s ω N) + 1)).inFlight e ≤ F N ω := by
  have _ := hD.prob
  have hmax : (0 : ℝ) ≤ (paramsOfTold m la c u adaptTime).maxLat :=
    le_trans (by norm_num) (deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _)
  have hlate := lateWeight_nonneg m la c u adaptTime
  have hlo := capBlockSpanLo_pos m
  have hhi := capBlockSpanHi_pos m
  -- the shortest good look-back of every speaker
  have hper : ∀ r : Fin R, ∃ (V : ℕ → Ω → ℝ) (C α a b : ℝ), 0 ≤ C ∧ 0 < α ∧ 0 ≤ a ∧ 0 ≤ b
      ∧ (∀ j ω, 0 ≤ V j ω)
      ∧ (∀ j (x : ℝ), 0 ≤ x → P {ω | x < V j ω} ≤ ENNReal.ofReal (C * Real.exp (-α * x)))
      ∧ (m.host r ≠ m.sender → ∀ᵐ ω ∂P, ∀ (Mx e : ℕ) (τ : ℝ), 0 ≤ τ →
        τ ≤ (adaptiveCodedSolution (ToldConfig.ofTold m)
          (paramsOfTold m la c u adaptTime)).eventTime (world ω) la
          (roundEnd (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (world ω) la Mx e) →
        (∀ b < (hostAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (world ω) la
          (roundEnd (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (world ω) la Mx e)
          (ToldConfig.ofTold m).sender).capCount, (world ω).source.handed b ≤ τ) →
        (flightCard m (paramsOfTold m la c u adaptTime) (world ω) la r Mx (e + 1) : ℝ)
          ≤ (paramsOfTold m la c u adaptTime).cacheCap
            + (((paramsOfTold m la c u adaptTime).fecK : ℕ) : ℝ)
            + ((roundCounted m (paramsOfTold m la c u adaptTime) (world ω) la Mx (e + 1 + 1) : ℝ)
              - roundCounted m (paramsOfTold m la c u adaptTime) (world ω) la Mx (e + 1))
            + 1 + (a * V ⌊τ⌋₊ ω + b)) := by
    intro r
    by_cases hh : m.host r = m.sender
    · exact ⟨fun _ _ => 0, 1, 1, 0, 0, zero_le_one, zero_lt_one, le_rfl, le_rfl,
        fun _ _ => le_rfl, fun j x hx => by simp [not_lt.2 hx], fun h => absurd hh h⟩
    · obtain ⟨W, c₀, C, α, hW, hc₀, hC, hα, htail⟩ := exists_measure_not_lookGood_le hD hB hex
        la c u hadapt hmsg hfr hNw hsub hst hsubS hstS hsubC hstC hjit hdev hbuf r hh htick
        hroom hmax
      refine ⟨fun j ω => (lookBack (LookGood m f world D la c u adaptTime r W c₀) j ω : ℝ), C,
        α, (W + 5) / capBlockSpanLo m,
        ((W + 5) + c₀ + 2 * capBlockSpanHi m + 3) / capBlockSpanLo m, hC, hα,
        div_nonneg (by linarith) hlo.le, div_nonneg (by linarith) hlo.le,
        fun _ _ => Nat.cast_nonneg _, measure_lt_lookBack_le hC hα htail, fun _ => ?_⟩
      filter_upwards [ae_card_inFlight_lookGood_le hD hB hex la c u hadapt hmsg hfr hNw hmax r
        hh hW.le hc₀, ae_exists_of_exp_tail hα htail] with ω h1 h2 Mx e τ hτ0 hτe hτb
      refine (h1 Mx e ⌊τ⌋₊ _ τ (lookBack_spec (h2 ⌊τ⌋₊)) (Nat.floor_le hτ0)
        (Nat.lt_floor_add_one τ) hτe hτb).trans (le_of_eq ?_)
      push_cast
      ring
  choose V C α a b hC hα ha hb hV0 hVt hVc using hper
  -- the largest look-back up to the second of the time `T N`
  obtain ⟨C', α', hC', hα', hJ⟩ := LinTail.index_tail hT (J := fun N ω => ⌊T N ω⌋₊)
    (n := fun N => N) (a := 1) zero_lt_one fun N => ae_of_all _ fun ω => by
      have h1 : (⌊T N ω⌋₊ : ℝ) ≤ max 0 (T N ω) := by
        rcases le_or_gt 0 (T N ω) with h | h
        · exact (Nat.floor_le h).trans (le_max_right _ _)
        · rw [Nat.floor_of_nonpos h.le, Nat.cast_zero]
          exact le_max_left _ _
      have h2 : max 0 (T N ω) ≤ (N : ℝ) + max 0 (T N ω - (N : ℝ)) :=
        max_le (add_nonneg (Nat.cast_nonneg N) (le_max_left _ _))
          (by linarith [le_max_right 0 (T N ω - (N : ℝ))])
      linarith
  have hrunV : ∀ r, LinTail P (fun N ω => runMax (fun j => V r j ω) ⌊T N ω⌋₊) := fun r =>
    LinTail.runMax_index (n := fun N => N) (c := 1) (hC r) (hα r) zero_le_one hC' hα'
      (hVt r) (fun N => by linarith [Nat.cast_nonneg (α := ℝ) N]) hJ
  refine ⟨fun N ω => ((paramsOfTold m la c u adaptTime).weights.missed
      + (paramsOfTold m la c u adaptTime).weights.discontinuities)
    * ∑ r, ((paramsOfTold m la c u adaptTime).cacheCap
      + (((paramsOfTold m la c u adaptTime).fecK : ℕ) : ℝ)
      + (((senderRound m (world ω) la c u adaptTime (s ω N) : ℝ) + 1)
        * (adaptTime / (ToldConfig.ofTold m).blockDur) + G N ω)
      + 1 + captureZeroBound m f / capBlockSpanLo m
      + (a r * runMax (fun j => V r j ω) ⌊T N ω⌋₊ + b r)), ?_, ?_⟩
  · have hq : 0 ≤ adaptTime / (ToldConfig.ofTold m).blockDur := div_nonneg hadapt.le hbd.le
    have hX : ∀ r, MeanRateLe P (fun N ω => (paramsOfTold m la c u adaptTime).cacheCap
        + (((paramsOfTold m la c u adaptTime).fecK : ℕ) : ℝ)
        + (((senderRound m (world ω) la c u adaptTime (s ω N) : ℝ) + 1)
          * (adaptTime / (ToldConfig.ofTold m).blockDur) + G N ω)
        + 1 + captureZeroBound m f / capBlockSpanLo m
        + (a r * runMax (fun j => V r j ω) ⌊T N ω⌋₊ + b r)) 0 := fun r => by
      have h1 := MeanRateLe.const (P := P) ((paramsOfTold m la c u adaptTime).cacheCap
        + (((paramsOfTold m la c u adaptTime).fecK : ℕ) : ℝ)
        + adaptTime / (ToldConfig.ofTold m).blockDur + 1
        + captureZeroBound m f / capBlockSpanLo m + b r)
      have h2 := hRd.const_mul hq
      have h3 := (hrunV r).meanRateLe.const_mul (ha r)
      refine ((((h1.add h2).add hG0).add h3).mono (by simp)).mono_fun fun N =>
        ae_of_all _ fun ω => le_of_eq ?_
      ring
    exact ((MeanRateLe.sum Finset.univ fun r _ => hX r).const_mul hlate).mono (by simp)
  · have hVc' : ∀ᵐ ω ∂P, ∀ r, m.host r ≠ m.sender → ∀ (Mx e : ℕ) (τ : ℝ), 0 ≤ τ →
        τ ≤ (adaptiveCodedSolution (ToldConfig.ofTold m)
          (paramsOfTold m la c u adaptTime)).eventTime (world ω) la
          (roundEnd (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (world ω) la Mx e) →
        (∀ b < (hostAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (world ω) la
          (roundEnd (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (world ω) la Mx e)
          (ToldConfig.ofTold m).sender).capCount, (world ω).source.handed b ≤ τ) →
        (flightCard m (paramsOfTold m la c u adaptTime) (world ω) la r Mx (e + 1) : ℝ)
          ≤ (paramsOfTold m la c u adaptTime).cacheCap
            + (((paramsOfTold m la c u adaptTime).fecK : ℕ) : ℝ)
            + ((roundCounted m (paramsOfTold m la c u adaptTime) (world ω) la Mx (e + 1 + 1) : ℝ)
              - roundCounted m (paramsOfTold m la c u adaptTime) (world ω) la Mx (e + 1))
            + 1 + (a r * V r ⌊τ⌋₊ ω + b r) := by
      rw [ae_all_iff]
      intro r
      by_cases hh : m.host r = m.sender
      · exact ae_of_all _ fun ω h => absurd hh h
      · exact (hVc r hh).mono fun ω h _ => h
    filter_upwards [hs, hG, hVc', ae_runOfDraw hD hB hex la c u hadapt la,
      streaming_ae_abs_offset_le hD m.sender] with ω hsω hGω hVω hR hoff N e he
    obtain ⟨hpass, hstep⟩ := hsω N
    refine (runObsRecords_inFlight_le (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)
      (world ω) la (roundEnd_mono (ToldConfig.ofTold m)
      (paramsOfTold m la c u adaptTime) (world ω) la (s ω N)) (s ω N) he hlate
      (fun r => flightCard m (paramsOfTold m la c u adaptTime) (world ω) la r (s ω N) e)
      (fun r => le_rfl)).trans ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) hlate
    exact card_inFlight_round_le (hB ω) hR hmax (show 0 ≤ (paramsOfTold m la c u
      adaptTime).adaptTime from hadapt.le) hbd hoff hstep (hGω N) r (ha r) (hb r)
      (fun j => hV0 r j ω) (fun hh e' τ => hVω r hh (s ω N) e' τ) he

end Rate

end Unisono.Solutions.Adaptive
