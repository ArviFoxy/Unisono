-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Kernel
public import Unisono.Bellman.Commands
public import Unisono.Solutions.Adaptive.UnifiedTightClockRead
import Unisono.Solutions.Adaptive.UnifiedTightStartup

/-!
# Pricing clock correction on the receiver's own history

Bound the clock contribution to synchronization by the intersection of
the causal inequalities from the two directions of every returned probe.
No symmetry of the paths, stationarity of the probes or independence from
the playback decisions is required.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman.ProbeBand
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming
open Unisono.Solutions.Adaptive (asked_step_eq asked_step_views block_le handle_views_eq)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel

set_option linter.concreteInstances false

variable {H : Type} {R : ℕ} [DecidableEq H]
  [pop : WorldPrior ℝ] [support : TimingSupport pop]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (p : UnifiedSpace H R)

local notation "W" => unifiedWorld dep p
local notation "S" => unifiedTightSolution dep la c kn
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "readAt" => fun h => Clock.read (World.clock (W) h)

omit pop support in
private theorem stretch_eq : (stretch : ℝ) = Real.exp (2 * maxClockLogRate) := by
  unfold stretch
  rw [maxClockLogRateK_eq, two_mul]
  rfl

omit pop support in
private theorem drift_eq : (drift : ℝ) = tightSkewSlope := by
  unfold drift
  rw [stretch_eq]
  rfl

omit pop support in
private theorem drift_nonneg : (0 : ℝ) ≤ drift := drift_eq.symm ▸ tightSkewSlope_pos.le

private theorem comparison (h j : H) {s t : Time} (ht : s ≤ t) :
    (readAt) j t - (readAt) j s ≤ stretch * ((readAt) h t - (readAt) h s) := by
  have hp := sub_nonneg.mpr (((W).clock h).strictMono.monotone ht)
  have hd := unifiedWorld_clock_sub_le_inv dep p h hp le_rfl
  rw [stretch_eq, two_mul, Real.exp_add, mul_assoc]
  exact unifiedWorld_clock_sub_le_of_time_le dep p j (mul_nonneg (Real.exp_pos _).le hp) hd

private theorem offset_drift (h : H) {s t : Time} (ht : s ≤ t) :
    let d := fun u => (readAt) dep.sender u - (readAt) h u
    |d t - d s| ≤ drift * ((readAt) h t - (readAt) h s) := by
  have a := comparison dep p h dep.sender ht
  have b := comparison dep p dep.sender h ht
  change |(_ - _) - (_ - _)| ≤ ((stretch : ℝ) - 1) * _
  have hn : 0 ≤ (stretch : ℝ) - 1 := drift_nonneg
  apply abs_le.mpr
  constructor
  · rcases le_total ((readAt) h t - (readAt) h s)
        ((readAt) dep.sender t - (readAt) dep.sender s) with hl | hl
    · have hm := mul_nonneg hn (sub_nonneg.mpr (((W).clock h).strictMono.monotone ht))
      linarith only [hm, hl]
    · have hm := mul_le_mul_of_nonneg_left hl hn
      linarith only [hm, b]
  · linarith only [a]

/-- Intercepts must contain the true offset at the evaluation time,
after widening by the physical relative clock rate. -/
private def contains (localTime offset : ℝ) : Option (ℝ × ℝ) → Prop
  | none => True
  | some (l, u) => l ≤ offset + drift * localTime ∧ offset - drift * localTime ≤ u

private theorem pong (h : H) {s v z y t : Time}
    (h₁ : s ≤ v) (h₂ : v ≤ z) (h₃ : z ≤ y) (h₄ : y ≤ t) :
    let rh := (readAt) h
    let rs := (readAt) dep.sender
    let off := rs t - rh t
    rs z - rh y + drift * rh y ≤ off + drift * rh t ∧
      off - drift * rh t ≤ rs v - rh s - drift * rh s := by
  have lo := (abs_le.mp (offset_drift dep p h h₄)).1
  have hi := (abs_le.mp (offset_drift dep p h
    (h₁.trans (h₂.trans (h₃.trans h₄))))).2
  have hm := ((W).clock dep.sender).strictMono.monotone
  dsimp only
  exact ⟨by linarith only [lo, hm h₃], by linarith only [hi, hm h₁]⟩

variable (kn) in
/-- Two scalar accumulators. The fold runs over this host's observations
strictly before event n, just as the receiver does. -/
def observed (h : H) (n : ℕ) : Option (ℝ × ℝ) :=
  ((((S).states (W) la n).views h).map toAlgEvent).foldl (update dep.sender) none

include hk in
private theorem receive {n : ℕ} {m} (hm : m ∈ ((S).states (W) la n).inFlight)
    (hr : m.destination ≠ dep.sender) {t : Time} (ht : m.arrival ≤ t)
    {old : Option (ℝ × ℝ)}
    (hi : contains ((readAt) m.destination t) ((readAt) dep.sender t - (readAt) m.destination t) old)
    (now : ℝ) (brought : List ℕ) :
    contains ((readAt) m.destination t) ((readAt) dep.sender t - (readAt) m.destination t)
      (update dep.sender old (R := R) ⟨now, .received m.origin m.contents.1 brought
        ((readAt) m.destination m.reached)⟩) := by
  cases he : m.contents.1 with
  | pong a b d =>
    by_cases hs : m.origin = dep.sender
    · have hne : m.destination ≠ m.origin := hs.symm ▸ hr
      obtain ⟨s, v, z, h₁, h₂, h₃, h₄, ha, hb, hd⟩ :=
        (tightSyncInv_run dep la c hk p la n).inFlight_pong_good m hm _ _ _ he
      have forward := mul_pos (PathSample.baseSplit_pos (extractHyper p.1) (extractDyn p.2)
        m.destination m.origin) (PathSample.baseRtt_pos (extractHyper p.1) hne)
      have backward := mul_pos (PathSample.baseSplit_pos (extractHyper p.1) (extractDyn p.2)
        m.origin m.destination) (PathSample.baseRtt_pos (extractHyper p.1) hne.symm)
      have hp := pong dep p m.destination ((le_add_of_nonneg_right forward.le).trans h₁)
        h₂ ((le_add_of_nonneg_right backward.le).trans h₃) (h₄.trans ht)
      rw [hs] at hb hd
      simp only [update, ite_eq_left hs, ← ha, ← hb, ← hd]
      cases old with
      | none => exact hp
      | some q =>
        exact ⟨max_le hi.1 hp.1, le_min hi.2 hp.2⟩
    · simpa only [update, ite_eq_right hs] using hi
  | _ => exact hi

include hk in
private theorem history (h : H) (hr : h ≠ dep.sender) (t : Time) (n : ℕ)
    (ht : (S).eventTime (W) la n ≤ t) :
    contains ((readAt) h t) ((readAt) dep.sender t - (readAt) h t)
      (observed dep la c kn p h n) := by
  unfold observed
  induction n with
  | zero => trivial
  | succ n ih =>
    have hn := ((S).eventTime_mono (W) la (Nat.le_succ n)).trans ht
    specialize ih hn
    let st := (S).states (W) la n
    rw [CodedSolution.states, CodedState.step]
    cases he : earliest (st.toState.key (W)) st.toState.due with
    | none => exact ih
    | some e =>
      cases e with
      | handed | asked =>
        simp only [handle_views_eq, Function.update_apply]
        split
        · subst h
          rw [List.map_append, List.foldl_append]
          exact ih
        · exact ih
      | timer i =>
        dsimp only
        split
        · simp only [handle_views_eq, Function.update_apply]
          split
          · subst h
            rw [List.map_append, List.foldl_append]
            exact ih
          · exact ih
        · exact ih
      | arrival i =>
        dsimp only
        cases hm : st.inFlight[i]? with
        | none => exact ih
        | some m =>
          have ha : (S).eventTime (W) la n = m.arrival := by
            unfold CodedSolution.eventTime
            rw [he]
            change (st.toState.key (W) (.arrival i)).1 = m.arrival
            simp only [State.key, hm, Option.map_some, Option.getD_some]
          simp only [handle_views_eq, Function.update_apply]
          split
          next heq =>
            subst h
            rw [List.map_append, List.foldl_append]
            exact receive dep la c hk p (n := n) (List.mem_of_getElem? hm) hr
              (ha ▸ hn) ih _ _
          · exact ih

variable (r : Fin R)
local notation "Endpoint" => PlayedEndpoint (S) (W) la r
local notation "cap" => max 0 (startupClockError cfg tp r)

private theorem timely {n : ℕ} (a : Endpoint n) :
    ((W).speaker r).asked a.b < ((W).speaker r).out a.k :=
  ((S).toUncoded la).asked_lt_out_of_plays (W) la a.inBlock (by
    rw [CodedSolution.toUncoded_plays_eq]
    exact a.played)

include hk in
private theorem fallback {n : ℕ} (a : Endpoint n) :
    endpointClockError dep la c kn r p n a ≤ cap := by
  obtain ⟨b, m, he, hb, hn, hfresh, _, _, _, _, hfen, _⟩ :=
    unifiedTightSolution_plays_guard dep la c kn (w := W) rfl r a.played
  have hbeq : b = a.b := le_antisymm (block_le hb a.inBlock le_rfl) (block_le a.inBlock hb le_rfl)
  subst hbeq
  have hmeq : m = a.m := asked_step_eq (S) (W) la hn he a.next a.requested
  subst hmeq
  have ht := timely dep la c p r a
  have hc := fencedClockError_le dep la c r hk p a.inBlock a.next ht hfresh (by
    intro hr
    obtain ⟨t₁, t₃, t₄, info, hp, hs, ht₄, ha, _, hf⟩ := hfen hr
    exact ⟨t₁, t₃, t₄, info, hp, hs, ht₄, ha, hf⟩)
  have hd := unifiedTightSolution_outEst_err_det dep la c hk p r a.next a.inBlock ht
  obtain ⟨_, hr, he⟩ := clockTerms_nonneg dep la c r hk
  apply le_max_of_le_right
  unfold endpointClockError
  dsimp only
  rw [← mul_one_div]
  refine hc.trans ?_
  unfold startupClockError
  rw [startupDeviceError_real, show sSub (sExp (sMul (sQ 2 1) maxClockLogRateK)) (s1 : ℝ)
    = tightSkewSlope by
      rw [maxClockLogRateK_eq, show (sQ 2 1 : ℝ) = 2 by
        change ((2 : ℤ) : ℝ) / (↑(1 : ℕ)) = 2
        norm_num]
      rfl]
  exact add_le_add (add_le_add (sub_le_self _ (propagationCredit_nonneg dep p (dep.host r)))
    (mul_le_mul_of_nonneg_left (hostPairClockRate_le_tightSkewSlope dep p (dep.host r)) hr))
    (mul_le_mul (le_add_of_nonneg_right zero_le_one) hd (abs_nonneg _) (add_nonneg he zero_le_one))

omit pop support in
private theorem affine_error {δ slope start x length off l u pad : ℝ}
    (hx : start ≤ x) (hy : x - start ≤ length)
    (hl : l ≤ off + pad) (hu : off - pad ≤ u) :
    |δ + slope * x - off| ≤
      max 0 (max ((δ + slope * start) - (l - pad)) ((u + pad) - (δ + slope * start))) +
        |slope| * length := by
  have ha : |δ + slope * start - off| ≤
      max ((δ + slope * start) - (l - pad)) ((u + pad) - (δ + slope * start)) := by
    apply abs_le.mpr
    rw [neg_le]
    exact ⟨le_max_of_le_right (by linarith only [hu]), le_max_of_le_left (by linarith only [hl])⟩
  rw [show δ + slope * x - off = δ + slope * start - off + slope * (x - start) by ring]
  refine (abs_add_le _ _).trans (add_le_add (le_max_of_le_right ha) ?_)
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hx)]
  exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)

private theorem block_span {n : ℕ} (a : Endpoint n) :
    let start := ((a.b * (cfg).outBlock r : ℕ) : ℝ) / dep.rate
    start ≤ (a.k : ℝ) / dep.rate ∧ (a.k : ℝ) / dep.rate - start ≤ (cfg).outBlockDur r := by
  let B := dep.devBlockSize (some (dep.device r))
  have h := a.inBlock
  simp only [PlaybackDevice.block, List.mem_range'] at h
  obtain ⟨m, hm, hmk⟩ := h
  change m < (a.b+1)*B - a.b*B at hm
  rw [Nat.succ_mul] at hm
  rw [one_mul] at hmk
  change a.k = a.b*B + m at hmk
  have hl : a.b*B ≤ a.k := by omega
  have hu : a.k ≤ a.b*B + B := by omega
  have heq : (cfg).outBlock r = B := Nat.max_eq_right (dep.devBlockSize_pos _)
  change _ ∧ _ ≤ ((cfg).outBlock r : ℝ) / dep.rate
  rw [heq, ← sub_div]
  refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast hl) dep.rate_pos.le,
    div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr (by exact_mod_cast hu)) dep.rate_pos.le⟩

private theorem end_read {n : ℕ} (a : Endpoint n) :
    let rh := (readAt) (dep.host r)
    rh (((W).speaker r).out a.k) ≤ rh (((W).speaker r).asked a.b) +
      stretch * (dep.speakerLead r + (cfg).outBlockDur r) := by
  have hd : 0 ≤ dep.speakerLead r + (cfg).outBlockDur r :=
    add_nonneg (dep.speakerLead_pos r).le (div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le)
  rw [stretch_eq, two_mul, Real.exp_add, mul_assoc]
  exact sub_le_iff_le_add'.mp (unifiedWorld_clock_sub_le_of_time_le dep p (dep.host r)
    (mul_nonneg (Real.exp_pos _).le hd) (unifiedWorld_out_sub_asked_le dep p r a.inBlock))

/-- The inputs at the request are exactly the arguments to the shared
callback kernel. The point of playback is only used to test the bound. -/
def endpoint {n : ℕ} (a : Endpoint n) : ℝ :=
  let h := dep.host r
  let st := tightHostStateAt dep la c kn (W) la h a.m
  let now := (readAt) h (((W).speaker r).asked a.b)
  let orig := stepAskedOrig1 cfg tp st now r (((W).speaker r).block a.b)
    (((W).speaker r).reported a.b)
  radius cfg tp r a.b now orig (stepAskedSyncPair cfg h st orig)
    (observed dep la c kn p h a.m)

include hk in
/-- The affine prediction is the one already used in the receiver's
playback guard. All pongs can be delayed, reordered or absent. -/
theorem endpoint_le {n : ℕ} (a : Endpoint n) :
    endpointClockError dep la c kn r p n a ≤ endpoint dep la c p r a := by
  have eq : (cfg).host r = (cfg).sender ↔ dep.host r = dep.sender := Iff.rfl
  unfold endpoint radius
  dsimp only
  by_cases hr : dep.host r = dep.sender
  · rw [ite_eq_left (eq.mpr hr)]
    unfold endpointClockError
    dsimp only
    rw [stepAskedSyncPair, ite_eq_left (show dep.host r = (cfg).sender from hr)]
    simp only [hr, sub_self]
    change |(_ + (1 : ℝ) * (↑a.k * (1 / dep.rate)) - (_ + ↑a.k / dep.rate)) - 0| ≤ 0
    rw [one_mul, mul_one_div, sub_self, sub_self, abs_zero]
  rw [ite_eq_right (mt eq.mp hr)]
  have hb := fallback dep la c hk p r a
  cases hq : observed dep la c kn p (dep.host r) a.m with
  | none => exact hb
  | some q =>
    obtain ⟨l,u⟩ := q
    refine le_min hb ?_
    have hm : (S).eventTime (W) la a.m = ((W).speaker r).asked a.b := by
      unfold CodedSolution.eventTime
      rw [a.requested]
      rfl
    have hv := history dep la c hk p _ hr _ a.m (hm.trans_le (timely dep la c p r a).le)
    rw [hq] at hv
    have hp := mul_le_mul_of_nonneg_left (end_read dep la c p r a) drift_nonneg
    have hl := hv.1.trans (add_le_add le_rfl hp)
    have hu := (sub_le_sub_left hp _).trans hv.2
    obtain ⟨hx,hy⟩ := block_span dep la c p r a
    unfold endpointClockError
    dsimp only
    refine le_trans ?_ (affine_error hx hy hl hu)
    apply le_of_eq
    congr 1
    change (_ + _ * (↑a.k * (1 / dep.rate)) - (_ + ↑a.k / dep.rate)) - _ =
      _ - _ + (_ - 1) * (↑a.k / dep.rate) - _
    ring

variable (kn) in
/-- Range over exactly the two endpoints of the first covering step.
Repeats do not count. The supremum of an empty set of reals is zero. -/
def width (n : ℕ) : ℝ := sSup (Set.range (endpoint dep la c (kn := kn) p r (n := n)))

private theorem endpoint_cap {n : ℕ} (a : Endpoint n) :
    endpoint dep la c p r a ≤ cap := by
  unfold endpoint radius
  dsimp only
  split
  · exact le_max_left ..
  split
  · exact le_rfl
  · exact min_le_left ..

theorem width_le (n : ℕ) : width dep la c kn p r n ≤ cap :=
  Real.sSup_le (by rintro x ⟨a,rfl⟩; exact endpoint_cap dep la c p r a) (le_max_left ..)

include hk in
theorem width_nonneg (n : ℕ) : 0 ≤ width dep la c kn p r n :=
  Real.sSup_nonneg (by
    rintro x ⟨a,rfl⟩
    exact (abs_nonneg _).trans (endpoint_le dep la c hk p r a))

include hk in
theorem error_le_width {n : ℕ} (a : Endpoint n) :
    endpointClockError dep la c kn r p n a ≤ width dep la c kn p r n := by
  refine (endpoint_le dep la c hk p r a).trans (le_csSup ⟨cap, ?_⟩ ⟨a, rfl⟩)
  rintro x ⟨b,rfl⟩
  exact endpoint_cap dep la c p r b

section Mean
omit pop support

/-- Normalize before taking the square root. This permits different
speakers to have different uncertainties and correlated errors. -/
def rms (x : Fin R → ℝ) : ℝ := Real.sqrt ((R : ℝ)⁻¹ * ∑ j, (x j)^2)

theorem rms_sq (x : Fin R → ℝ) : (rms x)^2 = (R : ℝ)⁻¹ * ∑ j, (x j)^2 :=
  Real.sq_sqrt (by positivity)

theorem rms_sq_eq (hR : 0 < R) (x : Fin R → ℝ) :
    ENNReal.ofReal ((rms x)^2) = (R : ℝ≥0∞)⁻¹ * ∑ j, ENNReal.ofReal ((x j)^2) := by
  have hp : (0 : ℝ) < R := by exact_mod_cast hR
  rw [rms_sq, ENNReal.ofReal_mul (inv_nonneg.mpr hp.le),
    ENNReal.ofReal_inv_of_pos hp, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]

theorem rms_add (x y : Fin R → ℝ) :
    rms (fun j => x j + y j) ^ 2 ≤ (rms x + rms y) ^ 2 := by
  have hc : (R : ℝ)⁻¹ * (∑ j, x j * y j) ≤ rms x * rms y := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow, mul_pow, rms_sq, rms_sq, mul_mul_mul_comm, ← sq]
    exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq univ x y) (sq_nonneg _)
  rw [rms_sq, add_sq, rms_sq, rms_sq]
  simp only [add_sq, mul_assoc, sum_add_distrib, ← mul_sum]
  linarith only [hc]

end Mean

variable (kn) in
def risk (n : ℕ) : ℝ :=
  rms fun j => Real.exp maxClockLogRate * width dep la c kn p j n

/-- A shared duration-weighted second moment for any width with a
finite per-speaker cap. No measurability of the supremum is needed. -/
def widthMoment (w : UnifiedSpace H R → Fin R → ℕ → ℝ) : ℝ≥0∞ :=
  longRun fun T => ∫⁻ ω, (unifiedWorld dep ω).accruedFrames
    (fun n => ENNReal.ofReal ((rms fun j => Real.exp maxClockLogRate * w ω j n)^2)) T ∂unifiedMeasure

variable (kn) in
/-- Remaining prior quantity in the clock price. Duration and coverage
remain inside the same integral, including dependence on all actions.
The inequality below only needs the lower Lebesgue integral. -/
def moment : ℝ≥0∞ := widthMoment dep (width dep la c kn)

theorem widthMoment_le {w : UnifiedSpace H R → Fin R → ℕ → ℝ} {ceiling : Fin R → ℝ}
    (hw : ∀ ω j n, w ω j n ∈ Set.Icc 0 (ceiling j)) :
    widthMoment dep w ≤ ENNReal.ofReal ((rms fun j => Real.exp maxClockLogRate * ceiling j)^2) := by
  let peak (j : Fin R) := Real.exp maxClockLogRate * ceiling j
  have h : FrameBound dep (fun _ _ => rms peak) (rms peak) :=
    FrameBound.static (Real.sqrt_nonneg _) (by rw [lintegral_const, measure_univ, mul_one])
  refine le_trans ?_ h.2
  refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right ?_ _)
  refine lintegral_mono fun ω => (unifiedWorld dep ω).accruedFrames_mono (fun n => ?_) T
  refine ENNReal.ofReal_le_ofReal ?_
  rw [rms_sq, rms_sq]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by positivity)
  exact pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (hw ω j n).1)
    (mul_le_mul_of_nonneg_left (hw ω j n).2 (Real.exp_pos _).le) 2

theorem rms_bound {w : UnifiedSpace H R → Fin R → ℕ → ℝ} {ceiling : Fin R → ℝ}
    (hw : ∀ ω j n, w ω j n ∈ Set.Icc 0 (ceiling j)) :
    FrameBound dep (fun ω n => rms fun j => Real.exp maxClockLogRate * w ω j n)
      (Real.sqrt (widthMoment dep w).toReal) := by
  have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (widthMoment_le dep hw)
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ht]
  exact le_rfl

include hk in
theorem risk_bound :
    FrameBound dep (risk dep la c kn) (Real.sqrt (moment dep la c kn).toReal) :=
  rms_bound dep (w := width dep la c kn) (ceiling := fun j => max 0 (startupClockError cfg tp j))
    fun ω j n => ⟨width_nonneg dep la c hk ω j n, width_le dep la c ω j n⟩

section Local

variable (kn) in
/-- A readout of local events only. The request itself supplies the
device report and local time. The preceding events supply both the
receiver state and the two probe intercepts. -/
def fromView (v : List (Event H R (AlgMsg H R ℝ × CodedSend))) : ℝ :=
  match v.getLast? with
  | some ⟨now, .asked j outputs rep⟩ =>
    let events := v.dropLast.map toAlgEvent
    let h := dep.host j
    let st := runTightHost cfg tp h events
    let orig := stepAskedOrig1 cfg tp st now j outputs rep
    radius cfg tp j (assocGet st.outCount j 0) now orig (stepAskedSyncPair cfg h st orig)
      (events.foldl (update dep.sender) none)
  | _ => 0

variable [Fintype H]

/-- Evaluate the same readout at the request for a particular output.
There is no test for actual device success in the readout. -/
def atSlot (k : ℕ) : ℝ := fromView dep la c kn (requestView dep la c hk r k p)

theorem requestView_eq {n : ℕ} (a : Endpoint n) :
    requestView dep la c hk r a.k p =
      ((S).states (W) la a.m).views (dep.host r) ++
        [⟨((W).clock (dep.host r)).read (((W).speaker r).asked a.b),
          .asked r (((W).speaker r).block a.b) (((W).speaker r).reported a.b)⟩] := by
  obtain ⟨hs,he⟩ := Classical.choose_spec
    (unifiedTightSolution_exists_asked_step dep la c hk p la r a.b)
  have hm : requestStep dep la c hk p r a.b = a.m :=
    asked_step_eq (S) (W) la hs he a.next a.requested
  have hb : ((W).speaker r).blockOf a.k = a.b :=
    le_antisymm (block_le (((W).speaker r).mem_blockOf a.k) a.inBlock le_rfl)
      (block_le a.inBlock (((W).speaker r).mem_blockOf a.k) le_rfl)
  unfold requestView
  dsimp only
  rw [hb, hm, asked_step_views (S) (W) la a.requested]
  exact Function.update_self ..

theorem atSlot_eq {n : ℕ} (a : Endpoint n) :
    atSlot dep la c hk p r a.k = endpoint dep la c p r a := by
  have hcnt := ((tightSyncInv_run dep la c hk p la a.m).outRing_good r).1.trans a.next
  unfold atSlot
  rw [requestView_eq dep la c hk p r a, fromView, List.getLast?_concat, List.dropLast_concat]
  unfold endpoint
  rw [← hcnt]
  rfl

theorem width_eq {n k : ℕ} (hc : Covers ((S).plays (W) la r) k n)
    (hm : ∀ j < k, ¬ Covers ((S).plays (W) la r) j n) :
    width dep la c kn p r n = max (atSlot dep la c hk p r k) (atSlot dep la c hk p r (k+1)) := by
  obtain ⟨a,ha⟩ := playedEndpoint_exists dep la c kn r p hc hm (.inl rfl)
  obtain ⟨b,hb⟩ := playedEndpoint_exists dep la c kn r p hc hm (.inr rfl)
  have hx := atSlot_eq dep la c hk p r a
  have hy := atSlot_eq dep la c hk p r b
  rw [ha] at hx
  rw [hb] at hy
  have hu : BddAbove (Set.range (endpoint dep la c (kn := kn) p r (n := n))) :=
    ⟨cap, by rintro x ⟨e,rfl⟩; exact endpoint_cap dep la c p r e⟩
  refine le_antisymm (csSup_le (Set.range_nonempty_iff_nonempty.mpr ⟨a⟩) ?_)
    (max_le (hx.trans_le (le_csSup hu ⟨a,rfl⟩)) (hy.trans_le (le_csSup hu ⟨b,rfl⟩)))
  rintro x ⟨e,rfl⟩
  have he : e.first = k := le_antisymm (le_of_not_gt fun h => e.minimal _ h hc)
    (le_of_not_gt fun h => hm _ h e.covers)
  rw [← atSlot_eq dep la c hk p r e]
  rcases e.pair with h|h
  · rw [h,he]; exact le_max_left ..
  · rw [h,he]; exact le_max_right ..

/-- The evaluator charges exactly the two callbacks of this first
cover, even across a block boundary. -/
theorem covered_energy {n k : ℕ} (hc : Covers ((S).plays (W) la r) k n)
    (hm : ∀ j < k, ¬ Covers ((S).plays (W) la r) j n) :
    (Real.exp maxClockLogRate * width dep la c kn p r n)^2 =
      energy (atSlot dep la c hk p r k) (atSlot dep la c hk p r (k+1)) := by
  rw [width_eq dep la c hk p r hc hm, energy, maxClockLogRateK_eq, sq]
  rfl

omit [Fintype H] in
theorem uncovered_width {n : ℕ} (hm : ¬ PlaysFrame ((S).plays (W) la r) n) :
    width dep la c kn p r n = 0 := by
  have h : Set.range (endpoint dep la c (kn := kn) p r (n := n)) = ∅ := by
    exact Set.eq_empty_of_forall_notMem (by rintro x ⟨a,_⟩; exact hm ⟨a.first,a.covers⟩)
  rw [width, h, Real.sSup_empty]

end Local
end Unisono.Solutions.Tight.Bellman.ProbeBand
