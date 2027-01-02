-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.ProbeJitter
import Unisono.Solutions.Adaptive.UnifiedFullPriorMoments
import Unisono.Solutions.Adaptive.UnifiedMeasurable
import Unisono.Solutions.Adaptive.UnifiedTightSyncCox

/-!
# First and second moments of the delay of a probe and its reply

Keep the base-round-trip event in the delay integrals. The endpoints
share one propagation budget. The mark ceiling and the probe screen
are proof variables throughout.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.ProbeGrid
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming
open Unisono.Spec.UnifiedWorld.PathSample
open Unisono.Spec.Processes (pausedPath pausedPath_monotone)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.Unified
open Transit (Bound gate gate_ms)

set_option linter.concreteInstances false

variable {H : Type} {R : ℕ}
local notation "U" => UnifiedSpace H R
local notation "Θ" => HyperSpace H R
local notation "θ" p:max => extractHyper (Prod.fst p)

section Measurability

variable {Ω : Type} [MeasurableSpace Ω]

/-- The start index and number of summands are countable observations. -/
theorem measurable_interval_sum {E : Type} [AddCommMonoid E] [MeasurableSpace E]
    [MeasurableAdd₂ E] {lo hi : Ω → ℤ} (hl : Measurable lo) (hu : Measurable hi)
    {f : Ω → ℤ → E} (hf : ∀ m, Measurable fun v => f v m) :
    Measurable fun v => ∑ k ∈ range ((hi v - lo v).toNat + 1), f v (lo v + k) := by
  let g := fun q : Ω × (ℤ × ℤ) =>
    ∑ k ∈ range ((q.2.2-q.2.1).toNat + 1), f q.1 (q.2.1+k)
  have h : Measurable g := measurable_from_prod_countable_left fun e =>
    Finset.measurable_sum (range ((e.2-e.1).toNat+1)) fun k _ => hf (e.1+k)
  exact h.comp (measurable_id.prodMk (hl.prodMk hu))

variable [pop : WorldPrior ℝ]

theorem hostIndex_meas (i : H) {q : Ω → Θ} {t : Ω → Time} (hq : Measurable q)
    (ht : Measurable t) : Measurable fun v => hostRegime (extractHyper (q v)) i (t v) := by
  have hs := (measurable_pi_apply (.swHostCells i : HyperCoord H R)).comp hq
  have hr : Measurable fun z : Θ => hostSwRate (extractHyper z) i := by
    simp only [hostSwRate,logNorm,extractHyper,extractHyperCoord,id_eq]
    fun_prop
  exact Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp (hs.prodMk ((hr.comp hq).mul ht)))

theorem linkIndex_meas (i j : H) {q : Ω → Θ} {t : Ω → Time} (hq : Measurable q)
    (ht : Measurable t) : Measurable fun v => linkRegime (extractHyper (q v)) i j (t v) := by
  have hs := (measurable_pi_apply (.swLinkCells i j : HyperCoord H R)).comp hq
  have hr : Measurable fun z : Θ => linkSwRate (extractHyper z) i j := by
    simp only [linkSwRate,logNorm,extractHyper,extractHyperCoord,id_eq]
    fun_prop
  exact Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp (hs.prodMk ((hr.comp hq).mul ht)))

theorem net_meas (i : H) :
    Measurable fun t : Θ => xiNet (extractHyper t) i := by
  simp only [xiNet,extractHyper,extractHyperCoord,id_eq]
  fun_prop

private theorem hostWin_meas (i : H) (k v : HostDraw) {q : Ω → Θ} {a b : Ω → Time}
    (hq : Measurable q) (ha : Measurable a) (hb : Measurable b) :
    Measurable fun t => hostJitScaleWinSup i k v (a t) (b t) (q t) := by
  refine measurable_regimeNorm (hostIndex_meas i hq ha) (hostIndex_meas i hq hb)
    (f := fun t m => logNorm (Real.log pop.hostJitter.median + pop.hostJitter.slope *
      xiNet (extractHyper (q t)) i) pop.hostJitter.logSd ((q t) (.hostRegimeParam i k m)) *
       Real.exp (sigmoid (pop.volatilityCenter + pop.volatilityWidth * (q t) (.hostRegimeParam i v m)))) ?_
  intro m
  have hn := (net_meas i).comp hq
  unfold logNorm sigmoid
  fun_prop

private theorem linkWin_meas (i j : H) (l : Unisono.Spec.Exposure ℝ) (k v : LinkDraw)
    {q : Ω → Θ} {a b : Ω → Time} (hq : Measurable q) (ha : Measurable a) (hb : Measurable b) :
    Measurable fun t => linkJitScaleWinSup l i j k v (a t) (b t) (q t) := by
  refine measurable_regimeNorm (linkIndex_meas i j hq ha) (linkIndex_meas i j hq hb)
    (f := fun t m => logNorm (Real.log l.median + l.slope *
      xiPairNet (extractHyper (q t)) i j) l.logSd ((q t) (.linkRegimeParam i j k m)) *
       Real.exp (sigmoid (pop.volatilityCenter + pop.volatilityWidth * (q t) (.linkRegimeParam i j v m)))) ?_
  intro m
  have hn : Measurable fun t => xiPairNet (extractHyper (q t)) i j :=
    ((net_meas i).max (net_meas j)).comp hq
  unfold logNorm sigmoid
  fun_prop

private theorem slot_meas (i j : H) {q : Ω → Θ} {a b : Ω → Time} (hq : Measurable q)
    (ha : Measurable a) (hb : Measurable b) :
    Measurable fun t => retryWindow i j (a t) (b t) (q t) := by
  refine measurable_regimeNorm (linkIndex_meas i j hq ha) (linkIndex_meas i j hq hb)
    (f := fun t m => logNorm (Real.log pop.retrySlot.median + pop.retrySlot.slope *
      xiPairNet (extractHyper (q t)) i j) pop.retrySlot.logSd ((q t) (.linkRegimeParam i j .retrySlot m))) ?_
  intro m
  have hn : Measurable fun t => xiPairNet (extractHyper (q t)) i j :=
    ((net_meas i).max (net_meas j)).comp hq
  unfold logNorm
  fun_prop

variable [DecidableEq H]

private theorem route_meas (i j : H) {q : Ω → U} {a b : Ω → Time} (hq : Measurable q)
    (ha : Measurable a) (hb : Measurable b) :
    Measurable fun t => dynBaseDelayWinSup i j (a t) (b t) (q t) := by
  have hq' := measurable_fst.comp hq
  have hl := linkIndex_meas i j hq' ha
  have hu := linkIndex_meas i j hq' hb
  have hn : Measurable fun t => xiPairNet (θ (q t)) i j := ((net_meas i).max (net_meas j)).comp hq'
  have hp : Measurable fun t => xiPair (θ (q t)) i j := by
    by_cases he : i = j
    · simp only [xiPair,dite_eq_left he]
      exact measurable_const
    simp only [xiPair,dite_eq_right he,extractHyper,extractHyperCoord,id_eq]
    exact (measurable_pi_apply _).comp hq'
  let term := fun (l : Unisono.Spec.Exposure ℝ) (k : LinkDraw) (n : Ω → ℝ) t m =>
    logNorm (Real.log l.median + l.slope * n t) l.logSd ((q t).1 (.linkRegimeParam i j k m))
  have ht (l : Unisono.Spec.Exposure ℝ) (k : LinkDraw) (n : Ω → ℝ) (hm : Measurable n) :=
    measurable_interval_sum hl hu (f := term l k n) (by
      intro m
      unfold term logNorm
      fun_prop)
  have hj := measurable_interval_sum (measurable_routeJumpIndex i j hq ha)
    (measurable_routeJumpIndex i j hq hb)
    (f := fun t m => max 0 ((q t).2 (.routeJumpExp i j m) : ℝ))
    (fun m => measurable_const.max ((measurable_pi_apply _).comp (measurable_snd.comp hq)))
  exact ((ht pop.pairWander .pairWander _ hn).add
    (ht pop.directionWander .directionWander _ (hn.add (hp.const_mul pop.routeDirection)))).add
      ((ht pop.routeJump .routeJump _ hn).mul hj)

theorem envelope_meas (i j : H) (x z retry : ℝ) {q : Ω → U} {a b : Ω → Time}
    (hq : Measurable q) (ha : Measurable a) (hb : Measurable b) :
    Measurable fun t => delayEnvelope i j (a t) (b t) x z retry (q t) := by
  have hv := measurable_fst.comp hq
  exact (((((hostWin_meas i .txScale .txVolatility hv ha hb).add
      (hostWin_meas j .rxScale .rxVolatility hv ha hb)).add
      (linkWin_meas i j pop.linkJitter .jitterScale .jitterVolatility hv ha hb)).const_mul x).add
    (route_meas i j hq ha hb)).add (((linkWin_meas i j pop.packetJitter .packetScale
      .packetVolatility hv ha hb).add ((slot_meas i j hv ha hb).const_mul retry)).const_mul z)

end Measurability

/-- Bounds on both moments with the same event in both integrals.
The RMS is taken over the population, with zero delay outside the event. -/
structure WindowBound (S : Set U) (f : U → ℝ) (m r : ℝ) : Prop extends Bound S f m where
  rms_nonneg : 0 ≤ r
  second : (∫⁻ p, S.indicator (fun q => ENNReal.ofReal ((f q)^2)) p ∂unifiedMeasure) ≤
    ENNReal.ofReal (r^2)

namespace WindowBound

variable {S : Set (UnifiedSpace H R)} {f g : UnifiedSpace H R → ℝ} {m n r s : ℝ}

theorem of_sq (a : Bound S f m) {A : ℝ}
    (b : (∫⁻ p, S.indicator (fun q => ENNReal.ofReal ((f q)^2)) p ∂unifiedMeasure) ≤
      ENNReal.ofReal A) : WindowBound S f m (Real.sqrt A) :=
  ⟨a, Real.sqrt_nonneg _, b.trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mp (le_refl (Real.sqrt A))).2)⟩

private theorem mask_square (S : Set U) (f : U → ℝ) :
    (∫⁻ p, S.indicator (fun q => ENNReal.ofReal ((f q)^2)) p ∂unifiedMeasure) =
      ∫⁻ p, ENNReal.ofReal ((S.indicator f p)^2) ∂unifiedMeasure := by
  apply lintegral_congr
  intro p
  by_cases hp : p ∈ S <;> simp [hp]

/-- Minkowski keeps the cross terms even when the two delays coincide. -/
theorem add (a : WindowBound S f m r) (b : WindowBound S g n s) :
    WindowBound S (fun p => f p + g p) (m+n) (r+s) := by
  refine ⟨a.toBound.add b.toBound, add_nonneg a.rms_nonneg b.rms_nonneg, ?_⟩
  have hf := a.second
  have hg := b.second
  rw [mask_square] at hf hg ⊢
  have h := lintegral_sq_add_le_sqrt_add (a.meas.indicator a.ms)
    (sq_nonneg r) (sq_nonneg s) hf hg
  rw [Real.sqrt_sq a.rms_nonneg, Real.sqrt_sq b.rms_nonneg] at h
  refine le_trans (le_of_eq (lintegral_congr fun p => ?_)) h
  by_cases hp : p ∈ S <;> simp [hp]

theorem scale (a : WindowBound S f m r) {x : ℝ} (hx : 0 ≤ x) :
    WindowBound S (fun p => x * f p) (x*m) (x*r) := by
  have h : Bound S (fun p => (f p)^2) (r^2) :=
    ⟨a.ms, a.meas.pow_const 2, sq_nonneg _, a.second⟩
  refine ⟨a.toBound.scale hx, mul_nonneg hx a.rms_nonneg, ?_⟩
  simp only [mul_pow]
  exact (h.scale (sq_nonneg x)).avg

theorem gated [WorldPrior ℝ] [DecidableEq H] {i j : H} {B q : ℝ} {f : Θ → ℝ}
    (hf : Measurable f) (hm : 0 ≤ m)
    (ha : ((∫⁻ t, {v : Θ | baseRtt (extractHyper v) i j ≤ B}.indicator
        (fun v => ENNReal.ofReal (f v)) t ∂hyperMeasure) ≤ ENNReal.ofReal m) ∧
      (∫⁻ t, {v : Θ | baseRtt (extractHyper v) i j ≤ B}.indicator
        (fun v => ENNReal.ofReal ((f v)^2)) t ∂hyperMeasure) ≤ ENNReal.ofReal q) :
    WindowBound (gate i j B) (fun p => f p.1) m (Real.sqrt q) := by
  refine of_sq (Transit.gated hf hm ha.1) ?_
  exact le_trans (le_of_eq (lintegral_unified_fst ((hf.pow_const 2).ennreal_ofReal.indicator
    (measurableSet_le (measurable_baseRtt_hyper i j) (measurable_const (a := B)))))) ha.2

end WindowBound

section Price

variable [pop : WorldPrior ℝ] [support : TimingSupport pop]

private def hostMean (B w : ℝ) (pairs : ℕ) :=
  fpJitScaleL1 pop.hostJitter (fpHostSwFactor1 w)
    (Transit.gatedMoment Real.pi pop.hostJitter.slope B pairs false)

/-- One price for the maximum of the two endpoint scores. Directional
variation queries it at the shifted RTT cutoff. -/
private def linkScore (pairs : ℕ) (g α : ℝ) := Transit.gatedMoment Real.pi α g pairs true

private def linkMean (noise : Unisono.Spec.Exposure ℝ) (B w : ℝ) (pairs : ℕ) :=
  fpJitScaleL1 noise (fpLinkSwFactor1 w) (linkScore pairs B noise.slope)

private def retryMean (B w : ℝ) (pairs : ℕ) :=
  pop.retrySlot.median * Real.exp (pop.retrySlot.logSd ^ 2 / 2) * fpLinkSwFactor1 w *
    linkScore pairs B pop.retrySlot.slope

private def legMean (B w x z r : ℝ) (pairs : ℕ) :=
  x * (hostMean B w pairs + hostMean B w pairs + linkMean pop.linkJitter B w pairs) +
    fpDynBaseWinTruncL1 (linkScore pairs) B w +
    z * (linkMean pop.packetJitter B w pairs + r * retryMean B w pairs)

/-- The numerical price uses the same gated first moments as the
physical delay envelopes. Regime sums include their left endpoint. -/
private theorem mean_eq (B w x z r : ℝ) (pairs : ℕ) :
    (delayWindow Real.pi B w pairs).first.total x z r =
      legMean B w x z r pairs + legMean B w x z r pairs := by
  have he : regimeCountMean pop.routeRate w = fpRouteJumpFactor1 w := by
    have h := support.positive pop.routeRate.median (by simp [WorldPrior.positiveInputs])
    simp only [regimeCountMean,scaleMoment,fpRouteJumpFactor1,Nat.cast_one,one_mul,
      Real.exp_add,Real.exp_log h]
    ring
  have two : (sAdd s1 s1 : ℝ) = 2 := one_add_one_eq_two
  have hs (u : ℝ) : TraceObjectives.square u = u ^ 2 := (sq u).symm
  unfold DelayTerms.total delayWindow delayTerms
  simp only [Bool.false_eq_true, ↓reduceIte, regimeCountMoments_real,he,two,hs,jitterVolatility_real]
  change x * (2 * (hostMean B w pairs + hostMean B w pairs + linkMean pop.linkJitter B w pairs)) +
    2 * fpDynBaseWinTruncL1 (linkScore pairs) B w +
    z * (2 * linkMean pop.packetJitter B w pairs + r * (2 * retryMean B w pairs)) = _
  unfold legMean
  ring

private def hostSq (B w : ℝ) (pairs : ℕ) :=
  fpJitScaleSq pop.hostJitter (fpHostSwFactor1 w)
    (Transit.gatedMoment Real.pi (2 * pop.hostJitter.slope) B pairs false)

private def linkSq (noise : Unisono.Spec.Exposure ℝ) (B w : ℝ) (pairs : ℕ) :=
  fpJitScaleSq noise (fpLinkSwFactor1 w)
    (linkScore pairs B (2 * noise.slope))

private def retrySq (B w : ℝ) (pairs : ℕ) :=
  pop.retrySlot.median ^ 2 * Real.exp ((2 * pop.retrySlot.logSd) ^ 2 / 2) * fpLinkSwFactor1 w *
    linkScore pairs B (2 * pop.retrySlot.slope)

private def legRms (B w x z r : ℝ) (pairs : ℕ) :=
  x * (Real.sqrt (hostSq B w pairs) + Real.sqrt (hostSq B w pairs) +
    Real.sqrt (linkSq pop.linkJitter B w pairs)) +
    Real.sqrt (fpDynBaseWinTruncSq (linkScore pairs) B w) +
    z * (Real.sqrt (linkSq pop.packetJitter B w pairs) + r * Real.sqrt (retrySq B w pairs))

private theorem rms_eq (B w x z r : ℝ) (pairs : ℕ) :
    (delayWindow Real.pi B w pairs).rms.total x z r =
      legRms B w x z r pairs + legRms B w x z r pairs := by
  have he : 2 * regimeCountSecond pop.routeRate w = fpRouteJumpFactor2 w := by
    have h := support.positive pop.routeRate.median (by simp [WorldPrior.positiveInputs])
    simp only [regimeCountSecond,scaleMoment,fpRouteJumpFactor2,Nat.cast_one,Nat.cast_ofNat,
      one_mul, Real.exp_add,Real.exp_log h]
    rw [two_mul (Real.log _), Real.exp_add, Real.exp_log h]
    ring
  have two : (sAdd s1 s1 : ℝ) = 2 := one_add_one_eq_two
  have three : (sAdd (2 : ℝ) s1) = 3 := by change (2:ℝ) + 1 = 3; norm_num
  have hs (u : ℝ) : TraceObjectives.square u = u ^ 2 := (sq u).symm
  have hmul (u : ℝ) : sMul (2 : ℝ) u = 2 * u := rfl
  unfold DelayTerms.total delayWindow delayTerms
  simp only [↓reduceIte, regimeCountMoments_real,two,three,hs,hmul,he,jitterVolatility_real]
  change x * (2 * (Real.sqrt (hostSq B w pairs) + Real.sqrt (hostSq B w pairs) +
    Real.sqrt (linkSq pop.linkJitter B w pairs))) +
    2 * Real.sqrt (fpDynBaseWinTruncSq (linkScore pairs) B w) +
    z * (2 * Real.sqrt (linkSq pop.packetJitter B w pairs) +
      r * (2 * Real.sqrt (retrySq B w pairs))) = _
  unfold legRms
  ring

variable [DecidableEq H] {i j : H}

omit support in
/-- Both the network score and the RTT event depend only on the hyperprior.
Project the joint bound without conditioning on successful probes. -/
private def score (B : ℝ) (pairs : ℕ) (link : Bool) (X : Θ → ℝ) (hm : Measurable X)
    (h : ∀ α, Bound (gate i j B) (fun p => Real.exp (α * X p.1))
      (Transit.gatedMoment Real.pi α B pairs link)) : TruncatedScore i j B X where
  value α := Transit.gatedMoment Real.pi α B pairs link
  nonneg α := (h α).pos
  mean α := by
    have hX := (hm.const_mul α).exp.ennreal_ofReal.indicator
      (measurableSet_le (measurable_baseRtt_hyper i j) (measurable_const (a := B)))
    exact (lintegral_unified_fst hX).symm.le.trans (h α).avg

private theorem envelope_moments (hij : i ≠ j) {a b : Time} (hab : a ≤ b) (B : ℝ)
    (pairs : ℕ) {x z r : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hr : 0 ≤ r) :
    WindowBound (gate (R := R) i j B) (delayEnvelope i j a b x z r)
      (legMean B (b-a) x z r pairs) (legRms B (b-a) x z r pairs) := by
  have hw := sub_nonneg.mpr hab
  let host (h : H) (hh : h = i ∨ h = j) :=
    score (R := R) B pairs false (fun q => xiNet (extractHyper q) h) (net_meas h)
      (fun α => Transit.host_score hij hh α B pairs)
  let priced (g : ℝ) := score (R := R) g pairs true (fun q => xiPairNet (extractHyper q) i j)
    ((net_meas i).max (net_meas j)) (fun α => Transit.pair_score hij α g pairs)
  let link := priced B
  have hn : 0 ≤ hostMean B (b-a) pairs := fpJitScaleL1_nonneg
    (support.positive pop.hostJitter.median (by simp [WorldPrior.positiveInputs])).le
    (fpHostSwFactor1_nonneg hw) ((host i (.inl rfl)).nonneg _)
  have htx := WindowBound.gated (i := i) (j := j) (f := txJitScaleWinSup (R := R) i a b)
    (hostWin_meas i .txScale .txVolatility measurable_id measurable_const measurable_const)
    hn (unified_hostJitScaleWinSup_trunc_moments_le hij (.inl rfl)
      (idxS := .txScale) (idxV := .txVolatility) (by decide) hab B (host i (.inl rfl)))
  have hrx := WindowBound.gated (i := i) (j := j) (f := rxJitScaleWinSup (R := R) j a b)
    (hostWin_meas j .rxScale .rxVolatility measurable_id measurable_const measurable_const)
    hn (unified_hostJitScaleWinSup_trunc_moments_le hij (.inr rfl)
      (idxS := .rxScale) (idxV := .rxVolatility) (by decide) hab B (host j (.inr rfl)))
  have hl := support.positive pop.linkJitter.median (by simp [WorldPrior.positiveInputs])
  have hp := support.positive pop.packetJitter.median (by simp [WorldPrior.positiveInputs])
  have hs := support.positive pop.retrySlot.median (by simp [WorldPrior.positiveInputs])
  have how := WindowBound.gated (i := i) (j := j) (f := ownJitScaleWinSup (R := R) i j a b)
    (linkWin_meas i j pop.linkJitter .jitterScale .jitterVolatility
      measurable_id measurable_const measurable_const)
    (fpJitScaleL1_nonneg (noise := pop.linkJitter) hl.le (fpLinkSwFactor1_nonneg hw)
      (link.nonneg pop.linkJitter.slope))
    (unified_linkJitScaleWinSup_trunc_moments_le hij (noise := pop.linkJitter) hl
      (idxS := .jitterScale) (idxV := .jitterVolatility) (by decide) hab B link)
  have hpkt := WindowBound.gated (i := i) (j := j) (f := pktJitScaleWinSup (R := R) i j a b)
    (linkWin_meas i j pop.packetJitter .packetScale .packetVolatility
      measurable_id measurable_const measurable_const)
    (fpJitScaleL1_nonneg (noise := pop.packetJitter) hp.le (fpLinkSwFactor1_nonneg hw)
      (link.nonneg pop.packetJitter.slope))
    (unified_linkJitScaleWinSup_trunc_moments_le hij (noise := pop.packetJitter) hp
      (idxS := .packetScale) (idxV := .packetVolatility) (by decide) hab B link)
  have hslot : WindowBound (gate i j B) (fun p : U => retryWindow i j a b p.1)
      (retryMean B (b-a) pairs) (Real.sqrt (retrySq B (b-a) pairs)) := by
    refine WindowBound.gated (f := retryWindow i j a b)
      (slot_meas i j measurable_id measurable_const measurable_const) ?_ ⟨?_, ?_⟩
    · exact mul_nonneg (mul_nonneg (mul_nonneg hs.le (Real.exp_pos _).le)
        (fpLinkSwFactor1_nonneg hw)) (link.nonneg pop.retrySlot.slope)
    · refine le_trans (lintegral_mono ?_)
        (unified_linkRegimeLogNormSum_trunc_moments_le hij hs pop.retrySlot.slope
          pop.retrySlot.logSd .retrySlot hab B link).1
      intro t
      refine Set.indicator_le_indicator (ENNReal.ofReal_le_ofReal ?_)
      unfold retryWindow
      exact regimeNorm_le_sum fun _ => (logNorm_pos ..).le
    · -- Squaring the selected envelope sums lognormals with doubled tilts.
      refine le_trans (lintegral_mono ?_)
        (unified_linkRegimeLogNormSum_trunc_moments_le hij (pow_pos hs 2)
          (2 * pop.retrySlot.slope) (2 * pop.retrySlot.logSd) .retrySlot hab B link).1
      intro t
      refine Set.indicator_le_indicator (ENNReal.ofReal_le_ofReal ?_)
      unfold retryWindow
      rw [regimeNorm_sq]
      refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
      unfold logNorm
      rw [← Real.exp_natCast_mul, Real.log_pow]
      congr 1
      push_cast
      ring
  have hd : WindowBound (gate i j B) (dynBaseDelayWinSup (R := R) i j a b)
      (fpDynBaseWinTruncL1 (linkScore pairs) B (b-a))
      (Real.sqrt (fpDynBaseWinTruncSq (linkScore pairs) B (b-a))) := by
    have h := unified_dynBaseDelayWinSup_trunc_moments_le (R := R) hij hab B priced
    exact WindowBound.of_sq ⟨gate_ms .., route_meas i j measurable_id measurable_const
      measurable_const, fpDynBaseWinTruncL1_nonneg (score := linkScore pairs)
        (fun g => (priced g).nonneg) B hw, h.1⟩ h.2
  exact ((((htx.add hrx).add how).scale hx).add hd).add ((hpkt.add (hslot.scale hr)).scale hz)

/-- A common gate for the ping and its reply, with no factor for
conditioning and no independence assumption on the two directions. -/
theorem joint_envelope_mean (hij : i ≠ j) {a b : Time} (hab : a ≤ b) (B : ℝ)
    (pairs : ℕ) {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (test : RetryScreen ℝ) :
    WindowBound (gate (R := R) i j B) (fun p => delayEnvelope i j a b x z (test.backoff z) p +
      delayEnvelope j i a b x z (test.backoff z) p)
      ((delayWindow Real.pi B (b-a) pairs).first.total x z (test.backoff z))
      ((delayWindow Real.pi B (b-a) pairs).rms.total x z (test.backoff z)) := by
  have hr : 0 ≤ test.backoff z := macRetryBackoff_nonneg ..
  have f := envelope_moments (R := R) hij hab B pairs hx hz hr
  have g := envelope_moments (R := R) hij.symm hab B pairs hx hz hr
  have eq : (gate j i B : Set U) = gate i j B := by
    ext p
    exact iff_of_eq (congrArg (· ≤ B) (baseRtt_symm (θ p) j i))
  rw [eq] at g
  rw [mean_eq, rms_eq]
  exact f.add g

end Price

end Unisono.Solutions.Tight.Bellman.ProbeGrid
