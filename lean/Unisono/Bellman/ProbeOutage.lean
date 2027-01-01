-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.ProbeDrops
public import Unisono.Bellman.TransitMoments
import Unisono.Bellman.Forward
import Unisono.Solutions.Adaptive.UnifiedFullPriorDisturbances
import Unisono.Solutions.Adaptive.UnifiedMeasurable
import Unisono.Solutions.Adaptive.UnifiedTightMoments

/-!
# Sustained link outages during clock acquisition

Charge time spent draining either directed outage queue only on routes
inside the admission cutoffs. The event stays coupled to the queue load
through their shared network score under the full prior. The history
moves with the actual source clock. Overlapping histories count each
unit of service at most once per frame of the shift. Initial backlog
costs zero in the long-run average even without a first moment.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.ProbeGrid
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming
open Unisono.Spec.UnifiedWorld.PathSample (baseRtt)
open Unisono.Spec.Processes (Tame backlog isBacklog_backlog valueAfter_eq measurable_valueAfter)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.Unified

set_option linter.concreteInstances false

/-- Differences of this function count completed work, including
partial service of an episode that has yet to end. -/
def served (X : Time → ℝ) (t : Time) : ℝ := X t - backlog X t

section Paths
variable {X Y : Time → ℝ} (ht : Tame X) (hm : Monotone X)
include ht hm

private theorem served_step {a b : Time} (hab : a ≤ b) :
    min (backlog X a) (b-a) ≤ served X b - served X a := by
  have h := backlog_step_le ht hm hab
  unfold served
  rcases le_total (backlog X a) (b-a) with hl|hl
  · rw [max_eq_left (sub_nonpos.mpr hl)] at h
    rw [min_eq_left hl]
    linarith only [h]
  rw [max_eq_right (sub_nonneg.mpr hl)] at h
  rw [min_eq_right hl]
  linarith only [h]

theorem served_mono : Monotone (served X) := by
  intro a b hab
  exact sub_nonneg.mp ((le_min (backlog_nonneg X a) (sub_nonneg.mpr hab)).trans
    (served_step ht hm hab))

theorem served_le {a b : Time} (hab : a ≤ b) :
    served X b - served X a ≤ b-a := by
  have h : backlog X a ≤ backlog X b - (X b - X a) + (b-a) := by
    refine (isBacklog_backlog ht hm a).2 ?_
    rintro _ ⟨s,hs,rfl⟩
    have h := (isBacklog_backlog ht hm b).1
      (show X b - X s - (b-s) ∈ {x | ∃ t ≤ b, x = X b - X t - (b-t)} from
        ⟨s,hs.trans hab,rfl⟩)
    linarith only [h]
  unfold served
  linarith only [h]

/-- With no common clear instant the queues jointly serve at least
one second of work per second. The busy direction may change, even
infinitely often. -/
theorem served_pair_ge (hy : Tame Y) (hn : Monotone Y) {a b : Time} (hab : a ≤ b)
    (h : ∀ t ∈ Set.Icc a b, 0 < backlog X t ∨ 0 < backlog Y t) :
    b-a ≤ (served X b - served X a) + (served Y b - served Y a) := by
  let S := {t ∈ Set.Icc a b | t-a ≤ (served X t - served X a) + (served Y t - served Y a)}
  have ha : a ∈ S := ⟨⟨le_rfl,hab⟩,by simp only [sub_self,add_zero,le_refl]⟩
  have hne : S.Nonempty := ⟨a,ha⟩
  have hb : b ∈ upperBounds S := fun _ ht => ht.1.2
  let u := sSup S
  have hu : u ∈ Set.Icc a b := ⟨le_csSup ⟨b,hb⟩ ha,csSup_le hne hb⟩
  have hlim : u-a ≤ (served X u - served X a) + (served Y u - served Y a) := by
    refine sub_le_iff_le_add.mpr (csSup_le hne fun t ht' => sub_le_iff_le_add.mp ?_)
    have htu : t ≤ u := le_csSup ⟨b,hb⟩ ht'
    exact ht'.2.trans (add_le_add (sub_le_sub (served_mono ht hm htu) le_rfl)
      (sub_le_sub (served_mono hy hn htu) le_rfl))
  suffices b ≤ u by rwa [le_antisymm hu.2 this] at hlim
  by_contra! hub
  let v := min b (u + max (backlog X u) (backlog Y u))
  have hpos : 0 < max (backlog X u) (backlog Y u) := lt_max_iff.mpr (h u hu)
  have huv : u < v := lt_min hub (lt_add_of_pos_right _ hpos)
  have hstep : v-u ≤ (served X v - served X u) + (served Y v - served Y u) := by
    have hinc : v-u ≤ max (backlog X u) (backlog Y u) := by
      exact sub_le_iff_le_add'.mpr (min_le_right ..)
    rcases le_max_iff.mp hinc with hx|hy'
    · exact le_add_of_le_of_nonneg ((le_min hx le_rfl).trans (served_step ht hm huv.le))
        (sub_nonneg.mpr (served_mono hy hn huv.le))
    exact le_add_of_nonneg_of_le (sub_nonneg.mpr (served_mono ht hm huv.le))
      ((le_min hy' le_rfl).trans (served_step hy hn huv.le))
  exact huv.not_ge (le_csSup (s := S) ⟨b,hb⟩
    ⟨⟨hu.1.trans huv.le,min_le_left ..⟩,by linarith only [hlim,hstep]⟩)

/-- With no arriving work and backlog left at the end, the whole
interval has gone into service. -/
theorem drained {a b : Time} (hab : a ≤ b) (he : X a = X b)
    (hb : 0 < backlog X b) : b-a ≤ served X b - served X a := by
  have h := backlog_step_le ht hm hab
  rw [he,sub_self,add_zero] at h
  have ht' := (le_max_iff.mp h).resolve_left hb.not_ge
  unfold served
  linarith only [ht',he]

private theorem pair_drained (hy : Tame Y) (hn : Monotone Y) {a b : Time} (hab : a ≤ b)
    (he : X a + Y a = X b + Y b) (hb : 0 < backlog X b ∨ 0 < backlog Y b) :
    b-a ≤ served X b - served X a + (served Y b - served Y a) := by
  rcases hb with hx|hy'
  · exact le_add_of_le_of_nonneg
      (drained ht hm hab (by linarith only [he,hm hab,hn hab]) hx)
      (sub_nonneg.mpr (served_mono hy hn hab))
  exact le_add_of_nonneg_of_le (sub_nonneg.mpr (served_mono ht hm hab))
    (drained hy hn hab (by linarith only [he,hm hab,hn hab]) hy')

end Paths

/-- Each busy observation belongs to a disjoint slot of length w.
F is service since the start, Z is cumulative input and e is the
offset of the observation inside its slot. When the input changes,
one short burst can hit both sides of a slot boundary. -/
private theorem busy_count {w : ℝ} (F Z e : ℝ → ℝ) (xs : Finset ℝ)
    (hs : ∀ x ∈ xs, 0 ≤ F x ∧ 0 ≤ e x ∧ e x ≤ w)
    (hp : ∀ x ∈ xs, ∀ y ∈ xs, x < y → F x ≤ F y ∧ Z x ≤ Z y ∧
      (Z x = Z y → w + e y - e x ≤ F y - F x)) :
    ∀ a ∈ xs, (∀ x ∈ xs, x ≤ a) →
      xs.card * w + e a ≤ F a + 2 * (xs.image Z).card * w := by
  induction xs using Finset.induction_on_max with
  | empty => simp only [notMem_empty,IsEmpty.forall_iff,implies_true]
  | insert x s hlt ih =>
    intro a ha hmax
    have hnot : x ∉ s := fun h => (hlt x h).false
    have hx := mem_insert_self x s
    have hax : a = x := (mem_insert.mp ha).elim id fun h =>
      ((hlt a h).not_ge (hmax x hx)).elim
    subst a
    have hsub {t : ℝ} (ht : t ∈ s) : t ∈ insert x s := mem_insert_of_mem ht
    obtain ⟨hF,_,he⟩ := hs x hx
    rw [card_insert_of_notMem hnot,image_insert,Nat.cast_add_one]
    rcases s.eq_empty_or_nonempty with rfl|hne
    · rw [image_empty,card_empty,insert_empty_eq,card_singleton,Nat.cast_zero,Nat.cast_one]
      linarith only [hF,he]
    let b := s.max' hne
    have hb : b ∈ s := max'_mem _ _
    have htop : ∀ t ∈ s, t ≤ b := fun _ ht => le_max' s _ ht
    have ih' := ih (fun t ht => hs t (hsub ht))
      (fun t ht u hu => hp t (hsub ht) u (hsub hu)) b hb htop
    obtain ⟨h₁,h₂,h₃⟩ := hp b (hsub hb) x hx (hlt b hb)
    by_cases hz : Z x ∈ s.image Z
    · rw [insert_eq_of_mem hz]
      obtain ⟨t,ht,heq⟩ := mem_image.mp hz
      have hle : Z x ≤ Z b := by
        rw [← heq]
        rcases (htop t ht).eq_or_lt with h|h
        · rw [h]
        exact (hp t (hsub ht) b (hsub hb) h).2.1
      linarith only [ih',h₃ (le_antisymm h₂ hle)]
    rw [card_insert_of_notMem hz,Nat.cast_add_one]
    linarith only [ih',h₁,he,(hs b (hsub hb)).2.1]

private theorem shift_sum_le (Y : ℕ → ℝ) (u : ℝ) (hu : ∀ n, Y n ≤ u)
    (hl : ∀ n, Y 0 ≤ Y n) (K N : ℕ) :
    ∑ n ∈ range N, (Y (n+K) - Y n) ≤ K * (u - Y 0) := by
  have he : ∑ n ∈ range N, (Y (n+K) - Y n) = ∑ k ∈ range K, (Y (k+N) - Y k) := by
    have h := congrArg (fun m => ∑ i ∈ range m, Y i) (Nat.add_comm K N)
    simp only [sum_range_add] at h
    rw [sum_sub_distrib,sum_sub_distrib]
    simp_rw [Nat.add_comm _ K, Nat.add_comm _ N]
    linarith only [h]
  rw [he]
  refine (sum_le_sum fun k _ => sub_le_sub (hu (k+N)) (hl k)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]

open Unisono.Spec.Processes (ratAfter lt_ratAfter tendsto_ratAfter)
open Topology

/-- At least j strict increases on a half-open interval. For monotone
work, ordering the sampled values also orders the times. Rational
observations make the event measurable by a countable union. -/
def rises (X : Time → ℝ) (a b : Time) (j : ℕ) : Prop :=
  ∃ τ : Fin (j+1) → ℚ, (∀ i, a ≤ (τ i : ℝ) ∧ (τ i : ℝ) < b) ∧
    ∀ i l, i < l → X (τ i) < X (τ l)

private theorem rises_mono {X : Time → ℝ} {a b u v : Time} {j : ℕ}
    (ha : u ≤ a) (hb : b ≤ v) (hr : rises X a b j) : rises X u v j := by
  obtain ⟨τ,ht,ho⟩ := hr
  exact ⟨τ,fun i => ⟨ha.trans (ht i).1,(ht i).2.trans_le hb⟩,ho⟩

private theorem rises_meas {Ω : Type} [MeasurableSpace Ω] {X : Ω → Time → ℝ}
    {a b : Ω → Time} (hx : Measurable X) (ha : Measurable a) (hb : Measurable b) (j : ℕ) :
    MeasurableSet {p | rises (X p) (a p) (b p) j} := by
  simp only [rises,Set.ofPred_exists,Set.ofPred_and,Set.ofPred_forall]
  refine .iUnion fun τ => .inter (.iInter fun _ =>
    (measurableSet_le ha measurable_const).inter (measurableSet_lt measurable_const hb)) ?_
  exact .iInter fun _ => .iInter fun _ => .iInter fun _ =>
    measurableSet_lt ((measurable_pi_apply _).comp hx) ((measurable_pi_apply _).comp hx)

/-- Approximate all the observations from the right with the same
index. Strict comparisons persist, including across jumps. -/
private theorem rises_of_levels {X : Time → ℝ} (hx : ∀ t, ContinuousWithinAt X (Set.Ici t) t)
    {a b : Time} {j : ℕ} {levels : Finset ℝ} (hn : j < levels.card)
    (hobs : ∀ v ∈ levels, ∃ t, a ≤ t ∧ t < b ∧ X t = v) :
    rises X a b j := by
  let e : Fin (j+1) ↪o ℝ := levels.orderEmbOfCardLe hn
  choose t ht using fun i : Fin (j+1) => hobs (e i) (levels.orderEmbOfCardLe_mem hn i)
  have hc (i : Fin (j+1)) : Tendsto (fun n => X (ratAfter n (t i))) atTop (𝓝 (e i)) := by
    rw [← (ht i).2.2]
    exact (hx _).tendsto.comp (tendsto_ratAfter _)
  have hi : ∀ᶠ n in atTop, ∀ i, (ratAfter n (t i) : ℝ) < b :=
    eventually_all.mpr fun i => ((tendsto_ratAfter _).mono_right
      nhdsWithin_le_nhds).eventually (Iio_mem_nhds (ht i).2.1)
  have ho : ∀ᶠ n in atTop, ∀ i l, i < l → X (ratAfter n (t i)) < X (ratAfter n (t l)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun l => ?_
    by_cases he : i < l
    · exact ((hc i).eventually_lt (hc l) (e.strictMono he)).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => False.elim (he h)
  obtain ⟨n,hu,hm⟩ := (hi.and ho).exists
  exact ⟨fun i => ratAfter n (t i),fun i => ⟨(ht i).1.trans (lt_ratAfter n _).le,hu i⟩,hm⟩

variable {H : Type} {R : ℕ} [DecidableEq H] [pop : WorldPrior ℝ] [support : TimingSupport pop]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ) (hk : TightKnobsValid kn)
local notation "U" => UnifiedSpace H R
local notation "μ" => (unifiedMeasure : Measure U)
local notation "E" => Real.exp maxClockLogRate
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "L" => E * span tp
local notation "V" => E * kn.syncWin
local notation "shiftN" => historyShift cfg tp
local notation "duration" => historyDuration cfg tp

section Windows

omit pop support [DecidableEq H] in
include hk in
private theorem window_nonneg : 0 ≤ L + V := by
  have hs : 0 ≤ span tp :=
    add_nonneg (add_nonneg hk.syncWin_pos.le (div_nonneg hk.syncWin_pos.le (add_nonneg zero_le_one zero_le_one)))
      (tightParams_fenceAge_pos dep la c hk).le
  exact add_nonneg (mul_nonneg (Real.exp_pos _).le hs)
    (mul_nonneg (Real.exp_pos _).le hk.syncWin_pos.le)

omit pop support [DecidableEq H] in
private theorem duration_eq : duration = E / dep.rate * (shiftN : ℝ) := by
  rw [historyDuration,maxClockLogRateK_eq]
  rfl

private theorem shift_covers (p : U) (n : ℕ) :
    let t := (unifiedWorld dep p).source.capture
    t n + V ≤ t (n+shiftN) - L := by
  have hs : E * dep.rate * (L+V) ≤ (shiftN : ℝ) := by
    rw [historyShift,maxClockLogRateK_eq]
    change E * dep.rate * (L+V) ≤ (↑(⌊E * dep.rate * (L+V)⌋₊ + 1) : ℝ)
    rw [Nat.cast_add_one]
    exact (Nat.lt_floor_add_one _).le
  have he := (unifiedWorld_capture_sub_bounds dep p (Nat.le_add_right n (shiftN))).1
  rw [Nat.cast_add,add_sub_cancel_left,Real.exp_neg] at he
  have h : L+V ≤ E⁻¹ * ((shiftN : ℝ) / dep.rate) := by
    rw [le_inv_mul_iff₀ (Real.exp_pos _),le_div_iff₀ dep.rate_pos]
    rwa [mul_right_comm]
  dsimp only
  linarith only [h.trans he]

/-- Service accumulated over the complete range of admission probes
for one captured frame. The endpoints depend on the source clock. -/
def historyWork (X : U → Time → ℝ) (p : U) (n : ℕ) : ℝ≥0∞ :=
  let t := (unifiedWorld dep p).source.capture n
  ENNReal.ofReal (served (X p) (t+V) - served (X p) (t-L))

omit pop support [DecidableEq H] in
private theorem served_meas {X : U → Time → ℝ} (hx : WorkMeasurable X)
    {s : U → Time} (hs : Measurable s) :
    Measurable fun p => served (X p) (s p) := by
  have hv : Measurable fun p => X p (s p) := by
    have he : (fun p => X p (s p)) = (fun q : (Time → ℝ) × ℝ => Processes.valueAfter q.1 q.2)
        ∘ (fun p => (X p,s p)) := funext fun p => (valueAfter_eq (hx.right p (s p))).symm
    rw [he]
    exact measurable_valueAfter.comp (hx.path.prodMk hs)
  exact hv.sub (hx.busy hs)

include hk in
private theorem history_prefix (X : U → Time → ℝ)
    (ht : ∀ p, Tame (X p)) (hm : ∀ p, Monotone (X p)) (p : U) {T : Time} (hT : 0 ≤ T) :
    (unifiedWorld dep p).accruedFrames (historyWork dep la c kn X p) T ≤
      ENNReal.ofReal (duration) * ENNReal.ofReal (served (X p) (T+V) - served (X p) (-L)) := by
  let t := (unifiedWorld dep p).source.capture
  let F := served (X p)
  let Y := fun n => F (min (t n - L) (T+V))
  have mono := served_mono (ht p) (hm p)
  have hy : Monotone Y := fun _ _ h => mono (min_le_min
    (sub_le_sub ((unifiedWorld dep p).source.capture_strictMono.monotone h) le_rfl) le_rfl)
  have hi : Y 0 = F (-L) := by
    have h := window_nonneg dep la c kn hk
    have h0 : t 0 = 0 := unifiedWorld_capture_zero dep p
    dsimp only [Y]
    rw [h0,zero_sub,min_eq_left (by linarith only [h,hT])]
  have hu (n : ℕ) : Y n ≤ F (T+V) := mono (min_le_right ..)
  have he := (Real.exp_pos maxClockLogRate).le
  have hr := div_nonneg he dep.rate_pos.le
  rw [World.accruedFrames,ENNReal.tsum_eq_iSup_nat,duration_eq]
  refine iSup_le fun N => ?_
  have hm' (n : ℕ) : 0 ≤ Y (n+shiftN) - Y n :=
    sub_nonneg.mpr (hy (Nat.le_add_right ..))
  calc
    _ ≤ ∑ n ∈ range N, ENNReal.ofReal ((E / dep.rate) * (Y (n+shiftN) - Y n)) := by
      refine sum_le_sum fun n _ => ?_
      split
      · next hn =>
        rw [ENNReal.ofReal_mul hr,mul_comm]
        have hw := shift_covers dep la c kn p n
        have hw' : F (t n+V) ≤ Y (n+shiftN) := mono (le_min hw (add_le_add hn.le le_rfl))
        have hd := (unifiedWorld_capture_sub_bounds dep p (Nat.le_succ n)).2
        rw [Nat.cast_add_one,add_sub_cancel_left,mul_one_div] at hd
        have hy' : Y n ≤ F (t n-L) := mono (min_le_left ..)
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hd) (ENNReal.ofReal_le_ofReal (sub_le_sub hw' hy'))
      exact zero_le
    _ = ENNReal.ofReal ((E / dep.rate) * ∑ n ∈ range N, (Y (n+shiftN) - Y n)) := by
      rw [mul_sum,ENNReal.ofReal_sum_of_nonneg (fun n _ => mul_nonneg hr (hm' n))]
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hr (Nat.cast_nonneg _)),mul_assoc]
      have h := shift_sum_le Y _ hu (fun n => hy (Nat.zero_le n)) (shiftN) N
      rw [hi] at h
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h hr)

omit pop [DecidableEq H] support in
theorem served_average (X : U → Time → ℝ) (ht : ∀ p, Tame (X p))
    (hm : ∀ p, Monotone (X p)) (hx : WorkMeasurable X) {a b l : ℝ}
    (A : Set U) (hab : a ≤ b) (hinc : ∀ s t, s ≤ t →
      ∫⁻ p, A.indicator (fun q => ENNReal.ofReal (X q t - X q s)) p ∂μ ≤ ENNReal.ofReal (l * (t-s))) :
    longRun (fun T => ∫⁻ p, A.indicator (fun q =>
      ENNReal.ofReal (served (X q) (T+b) - served (X q) a)) p ∂μ)
      ≤ ENNReal.ofReal l := by
  let B := fun p => ENNReal.ofReal (backlog (X p) a)
  let start := fun T => ∫⁻ p, min (ENNReal.ofReal (2*T)) (B p) ∂μ
  have hb : Measurable B := (hx.busy measurable_const).ennreal_ofReal
  have hs : longRun start = 0 := longRun_min_linear_finite_eq_zero (P := μ) hb
    (fun _ => ENNReal.ofReal_ne_top) (by norm_num)
  let future := fun T => ENNReal.ofReal (l*T + l*(b-a))
  have h : longRun (fun T => start T + future T) ≤ ENNReal.ofReal l := by
    refine (longRun_add_le start future).trans ?_
    rw [hs,zero_add]
    exact longRun_ofReal_linear_add_const_le ..
  refine le_trans ?_ h
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop (b-a)] with T hT
  have ha : a ≤ T+b := by linarith only [hab,hT]
  have hwork : (∫⁻ p, A.indicator (fun q => ENNReal.ofReal (X q (T+b) - X q a)) p ∂μ)
      ≤ future T := by
    unfold future
    rw [← mul_add,← add_sub_assoc]
    exact hinc _ _ ha
  refine ENNReal.div_le_div_right (le_trans ?_ (add_le_add le_rfl hwork)) _
  unfold start
  rw [← lintegral_add_left (measurable_const.min hb)]
  refine lintegral_mono fun p => ?_
  by_cases hmem : p ∈ A
  case neg => rw [Set.indicator_of_notMem hmem]; exact zero_le
  rw [Set.indicator_of_mem hmem,Set.indicator_of_mem hmem]
  rw [← min_add_add_right]
  refine le_min (le_add_right (ENNReal.ofReal_le_ofReal
    ((served_le (ht p) (hm p) ha).trans (by linarith only [hT])))) ?_
  unfold B
  rw [← ENNReal.ofReal_add (backlog_nonneg _ _)
    (sub_nonneg.mpr (hm p ha))]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold served
  linarith only [backlog_nonneg (X p) (T+b)]

include hk in
private theorem history_rate (X : U → Time → ℝ)
    (ht : ∀ p, Tame (X p)) (hm : ∀ p, Monotone (X p)) (hx : WorkMeasurable X)
    (A : Set U) (ha : MeasurableSet A) {l : ℝ} (hl : 0 ≤ l) (hinc : ∀ s t, s ≤ t →
      ∫⁻ p, A.indicator (fun q => ENNReal.ofReal (X q t - X q s)) p ∂μ ≤ ENNReal.ofReal (l * (t-s))) :
    Charge dep (fun p n => A.indicator (fun q => historyWork dep la c kn X q n) p) (duration * l) := by
  have hw : 0 ≤ duration := by
    rw [duration_eq]
    exact mul_nonneg (div_nonneg (Real.exp_pos _).le dep.rate_pos.le) (Nat.cast_nonneg _)
  refine ⟨mul_nonneg hw hl,?_,?_⟩
  · intro n
    have h := (unifiedWorld_measurableWorld dep).capture n
    exact (((served_meas hx (h.add_const _)).sub
      (served_meas hx (h.sub_const _))).ennreal_ofReal).indicator ha
  have hab : -L ≤ V := by linarith only [window_nonneg dep la c kn hk]
  have h := served_average X ht hm hx A hab hinc
  rw [ENNReal.ofReal_mul hw]
  refine le_trans ?_ ((longRun_const_mul_le ENNReal.ofReal_ne_top _).trans
    (mul_le_mul_of_nonneg_left h zero_le))
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  refine ENNReal.div_le_div_right ?_ _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  by_cases hmem : p ∈ A
  · simp only [Set.indicator_of_mem hmem]
    exact history_prefix dep la c kn hk X ht hm p hT
  simp only [Set.indicator_of_notMem hmem,World.accruedFrames,ite_self,mul_zero,zero_mul,
    tsum_zero,le_refl]

end Windows

omit pop support [DecidableEq H] in
private theorem busy_below {X Y : Time → ℝ} (hx : Tame X) (mx : Monotone X)
    (hy : Tame Y) (my : Monotone Y) {clock : Time → ℝ} (hc : StrictMono clock)
    (hc' : ∀ a b, a ≤ b → clock b - clock a ≤ E * (b-a))
    {w s t : ℝ} (hw : 0 < w) {steps : ℕ} (hs : 0 < steps)
    (hu : E * (served X t - served X s + (served Y t - served Y s)) < steps * w)
    (xs : Finset ℝ) (obs : ℝ → Time)
    (sep : ∀ x ∈ xs, ∀ y ∈ xs, x < y → x+w ≤ y)
    (ho : ∀ x ∈ xs, s ≤ obs x ∧ obs x ≤ t ∧ x < clock (obs x) ∧ clock (obs x) ≤ x+w ∧
      (0 < backlog X (obs x) ∨ 0 < backlog Y (obs x))) :
    xs.card < steps + 2 * (xs.image fun x => X (obs x) + Y (obs x)).card := by
  let F x := E * (served X (obs x) - served X s + (served Y (obs x) - served Y s))
  let Z x := X (obs x) + Y (obs x)
  let e x := clock (obs x) - x
  have hf {a b : ℝ} (h : a ≤ b) :=
    mul_le_mul_of_nonneg_left (add_le_add (served_mono hx mx h) (served_mono hy my h))
      (Real.exp_pos maxClockLogRate).le
  have hi : ∀ x ∈ xs, 0 ≤ F x ∧ 0 ≤ e x ∧ e x ≤ w := by
    intro x h
    obtain ⟨hl,_,h₁,h₂,_⟩ := ho x h
    exact ⟨mul_nonneg (Real.exp_pos _).le (add_nonneg (sub_nonneg.mpr (served_mono hx mx hl))
      (sub_nonneg.mpr (served_mono hy my hl))),sub_nonneg.mpr h₁.le,sub_le_iff_le_add'.mpr h₂⟩
  have hpair : ∀ x ∈ xs, ∀ y ∈ xs, x < y → F x ≤ F y ∧ Z x ≤ Z y ∧
      (Z x = Z y → w + e y - e x ≤ F y - F x) := by
    intro x h y h' hxy
    have hg := sep x h y h' hxy
    obtain ⟨_,_,h₁,_,hb⟩ := ho y h'
    have ht := hc.le_iff_le.mp (((ho x h).2.2.2.1.trans hg).trans h₁.le)
    refine ⟨?_,add_le_add (mx ht) (my ht),fun he => ?_⟩
    · unfold F
      linarith only [hf ht]
    have htime := (hc' _ _ ht).trans (mul_le_mul_of_nonneg_left
      (pair_drained hx mx hy my ht he hb) (Real.exp_pos _).le)
    unfold F e
    linarith only [hg,htime]
  rcases xs.eq_empty_or_nonempty with rfl|hne
  · rw [card_empty]
    exact hs.trans_le (Nat.le_add_right ..)
  let a := xs.max' hne
  have ha : a ∈ xs := max'_mem ..
  have h := busy_count F Z e xs hi hpair a ha (fun _ h => le_max' xs _ h)
  have ht : F a < steps * w := by
    unfold F
    linarith only [hf (ho a ha).2.1,hu]
  have hb : (xs.card : ℝ) * w < ((steps + 2 * (xs.image Z).card : ℕ) : ℝ) * w := by
    push_cast
    linarith only [h,ht,(hi a ha).2.1]
  exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right hb hw.le)

section Outages

/-- Work arriving at the loss queue of a directed link. -/
def linkWork (i j : H) (p : U) : Time → ℝ :=
  PathSample.outage (extractHyper p.1) (extractDyn p.2) i j

omit support [DecidableEq H] in
private theorem outageLoad_eq : (outageLoad : ℝ) = QueueModulation.ratio * fpOutageLoad := by
  rw [outageLoad,show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two,
    queueModulationRatio,QueueModulation.ratioAt_real]
  rfl

private theorem route_moment {i j : H} (hij : i ≠ j) (α B : ℝ) (pairs : ℕ) :
    (∫⁻ θ, ENNReal.ofReal (({θ : HyperSpace H R | baseRtt (extractHyper θ) i j ≤ B}).indicator (fun x =>
      Real.exp (α * PathSample.xiPairNet (extractHyper x) i j)) θ)
      ∂hyperMeasure) ≤ ENNReal.ofReal (Transit.gatedMoment Real.pi α B pairs true) := by
  let event := {θ : HyperSpace H R | baseRtt (extractHyper θ) i j ≤ B}
  have hs := gated_pair_reads (R := R) hij α B measurable_id
  have a := Transit.pair_score (R := R) hij α B pairs
  refine le_trans (lintegral_unified_fst hs.meas.ennreal_ofReal).symm.le ?_
  refine le_trans (lintegral_mono fun p => ?_) a.avg
  by_cases hp : p ∈ Transit.gate i j B
  · rw [Set.indicator_of_mem (show p.1 ∈ event from hp),Set.indicator_of_mem hp]
    exact le_rfl
  rw [Set.indicator_of_notMem (show p.1 ∉ event from hp),ENNReal.ofReal_zero]
  exact zero_le

/-- Work queued behind earlier MAC transmissions on this directed link. -/
def stallWork (i j : H) (p : U) : Time → ℝ :=
  PathSample.macHolPaused (extractHyper p.1) (extractDyn p.2) i j

/-- Full-prior work and new inputs on routes inside the two cutoffs.
An unusually high network score affects the stall logit and the
probability of being within the round-trip gate on the same draw. -/
theorem route_stalls {i j : H} (hij : i ≠ j) (B : ℝ) (pairs : ℕ) :
    let rate := routeStallMoments Real.pi B pairs
    0 ≤ rate.1 ∧ 0 ≤ rate.2 ∧ ∀ s t, s ≤ t →
      (∫⁻ p : U, (Transit.gate i j B).indicator (fun q =>
        ENNReal.ofReal (stallWork i j q t - stallWork i j q s)) p ∂μ ≤
          ENNReal.ofReal (rate.1 * (t-s))) ∧
      μ {p | p ∈ Transit.gate i j B ∧ stallWork i j p s < stallWork i j p t} ≤
        ENNReal.ofReal (rate.2 * (t-s)) := by
  let α := pop.stallLoad.slope
  let g := Transit.gatedMoment Real.pi α B pairs true
  let work := pop.stallCap * g * Real.exp (pop.stallLoad.intercept + pop.stallLoad.sd ^ 2 / 2)
  let event := {θ : HyperSpace H R | baseRtt (extractHyper θ) i j ≤ B}
  have he : MeasurableSet event := measurableSet_le (measurable_baseRtt_hyper i j) measurable_const
  have hs := gated_pair_reads (R := R) hij α B measurable_id
  have hm : 0 ≤ g := (Transit.pair_score (R := R) hij α B pairs).pos
  have hc := (support.fractions pop.stallCap (by simp [WorldPrior.fractions])).1.le
  have hd := support.positive pop.stallDuration.median (by simp [WorldPrior.positiveInputs])
  have hw : 0 ≤ work := mul_nonneg (mul_nonneg hc hm) (Real.exp_pos _).le
  have hrate : routeStallMoments Real.pi B pairs =
      (work, work * (1 / pop.stallDuration.median * Real.exp (pop.stallDuration.logSd ^ 2 / 2))) := by
    rw [routeStallMoments,show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two,sq]
    unfold work
    rw [sq]
    rfl
  rw [hrate]
  exact ⟨hw,mul_nonneg hw (mul_nonneg (one_div_pos.mpr hd).le (Real.exp_pos _).le),fun _ _ h =>
    unified_stall_inc_and_jump_on_le hij event he hs hm (route_moment hij α B pairs) h⟩

private theorem route_queue_inc (queue : LinkQueue) {i j : H} (hij : i ≠ j) (B : ℝ) (pairs : ℕ) :
    0 ≤ routeQueueLoad Real.pi B pairs queue.load ∧ ∀ s t, s ≤ t →
    (∫⁻ p : U, (Transit.gate i j B).indicator (fun q =>
      ENNReal.ofReal (queue.work i j q t - queue.work i j q s)) p ∂μ) ≤
        ENNReal.ofReal (routeQueueLoad Real.pi B pairs queue.load * (t-s)) := by
  let event := {θ : HyperSpace H R | baseRtt (extractHyper θ) i j ≤ B}
  have he : MeasurableSet event := measurableSet_le (measurable_baseRtt_hyper i j) measurable_const
  have hs := gated_pair_reads (R := R) hij queue.load.slope B measurable_id
  have a := Transit.pair_score (R := R) hij queue.load.slope B pairs
  have hint := route_moment (R := R) hij queue.load.slope B pairs
  have hc := (support.fractions pop.linkLoadCap (by simp [WorldPrior.fractions])).1.le
  have eq : routeQueueLoad Real.pi B pairs queue.load = QueueModulation.ratio *
      (pop.linkLoadCap * Transit.gatedMoment Real.pi queue.load.slope B pairs true *
        Real.exp (queue.load.intercept + 1 + queue.load.sd ^ 2 / 2)) := by
    rw [routeQueueLoad,queueModulationRatio,QueueModulation.ratioAt_real,
      show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two,sq]
    rfl
  rw [eq]
  exact ⟨mul_nonneg QueueModulation.ratio_mem.1.le
    (mul_nonneg (mul_nonneg hc a.pos) (Real.exp_pos _).le),fun _ _ h =>
      unified_link_inc_on_le queue hij event he hs a.pos hint h⟩

theorem route_inc {i j : H} (hij : i ≠ j) (B : ℝ) (pairs : ℕ) :
    0 ≤ routeOutageLoad Real.pi B pairs ∧ ∀ s t, s ≤ t →
    (∫⁻ p : U, (Transit.gate i j B).indicator (fun q =>
      ENNReal.ofReal (linkWork i j q t - linkWork i j q s)) p ∂μ) ≤
        ENNReal.ofReal (routeOutageLoad Real.pi B pairs * (t-s)) := by
  obtain ⟨hn,hi⟩ := route_queue_inc (R := R) .outage hij B pairs
  rw [routeOutageLoad,outageLoad_eq]
  refine ⟨le_min (mul_nonneg QueueModulation.ratio_mem.1.le fpOutageLoad_nonneg) hn,fun s t h => ?_⟩
  change _ ≤ ENNReal.ofReal (min _ _ * _)
  rw [min_mul_of_nonneg _ _ (sub_nonneg.mpr h),ENNReal.ofReal_min]
  refine le_min ?_ (hi s t h)
  exact le_trans (lintegral_mono fun p => Set.indicator_le_self' (fun _ _ => zero_le) p)
    (unified_outage_inc_and_jump_le_modulated i j h).1

/-- The same path event that prices draining time limits the
probability of any new work. Keep both phase lengths symbolic. -/
private theorem separate_jump {i j : H} (hij : i ≠ j) (B : ℝ) (pairs : ℕ) :
    0 ≤ separateOutageStarts Real.pi B pairs ∧ ∀ s t, s ≤ t →
      μ {p | p ∈ Transit.gate i j B ∧ linkWork i j p s < linkWork i j p t} ≤
        ENNReal.ofReal (separateOutageStarts Real.pi B pairs * (t-s)) := by
  let α := pop.outageLoad.slope - pop.outage.slope
  let event := {θ : HyperSpace H R | baseRtt (extractHyper θ) i j ≤ B}
  have he : MeasurableSet event := measurableSet_le (measurable_baseRtt_hyper i j) measurable_const
  have hx := gated_pair_reads (R := R) hij α B measurable_id
  have hm := (Transit.pair_score (R := R) hij α B pairs).pos
  have hc := (support.fractions pop.linkLoadCap (by simp [WorldPrior.fractions])).1.le
  have h₁ : 0 < pop.outage.first := support.positive _ (by simp [WorldPrior.positiveInputs])
  have h₂ : 0 < pop.outage.second := support.positive _ (by simp [WorldPrior.positiveInputs])
  have heq : separateOutageStarts Real.pi B pairs =
      QueueModulation.ratio * (pop.linkLoadCap * Transit.gatedMoment Real.pi α B pairs true *
        Real.exp (pop.outageLoad.intercept + 1 + (pop.outageLoad.sd^2 + pop.outage.logSd^2)/2) *
        (1/pop.outage.first + 1/pop.outage.second)) := by
    rw [separateOutageStarts,queueModulationRatio,QueueModulation.ratioAt_real,
      show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two,sq,sq]
    rfl
  rw [heq]
  refine ⟨mul_nonneg QueueModulation.ratio_mem.1.le (by positivity),fun s t h => ?_⟩
  exact unified_outage_jump_on_le hij event he hx hm (route_moment hij α B pairs) h

private theorem route_mixed_jump (queue : LinkQueue) {i j : H} (hij : i ≠ j) (B : ℝ) (pairs : ℕ) :
    let term := fun a => routeMixTerm Real.pi B pairs a queue.load queue.duration queue.sensitivity
    let rate := QueueModulation.ratio * ((term (1/2) + term (-(1/2)))/2)
    0 ≤ rate ∧ ∀ s t, s ≤ t →
      μ {p | p ∈ Transit.gate i j B ∧ queue.work i j p s < queue.work i j p t} ≤
        ENNReal.ofReal (rate * (t-s)) := by
  intro term rate
  let event := {θ : HyperSpace H R | baseRtt (extractHyper θ) i j ≤ B}
  let α (a : ℝ) := queue.load.slope - queue.duration.slope - a * queue.sensitivity
  let b (a : ℝ) := Transit.gatedMoment Real.pi (α a) B pairs true
  have hb (a) : 0 ≤ b a := (Transit.pair_score (R := R) hij (α a) B pairs).pos
  have he : MeasurableSet event := measurableSet_le (measurable_baseRtt_hyper i j) measurable_const
  have hc := (support.fractions pop.linkLoadCap (by simp [WorldPrior.fractions])).1.le
  have hm (a : ℝ) : term a = pop.linkLoadCap * b a *
      Real.exp (queue.load.intercept + 1 + a * pop.mixtureCenter -
        (Real.log queue.duration.first + Real.log queue.duration.second)/2 +
        (queue.load.sd^2 + (a * pop.mixtureWidth)^2 + queue.duration.logSd^2/2)/2) := by
    unfold term
    exact mixedQueueTerm_real _ _ _ _ _
  have hn (a) : 0 ≤ term a := by
    rw [hm]
    exact mul_nonneg (mul_nonneg hc (hb a)) (Real.exp_pos _).le
  refine ⟨mul_nonneg QueueModulation.ratio_mem.1.le
    (div_nonneg (add_nonneg (hn _) (hn _)) (by norm_num)), fun s t h => ?_⟩
  unfold rate
  rw [hm,hm]
  exact unified_link_jump_mix_on_le queue hij event he
    (fun a => gated_pair_reads hij (α a) B measurable_id) hb
    (fun a => route_moment hij (α a) B pairs) h

/-- Keep the event and the two exponential tilts together. Either bound
pays for every increase of incoming work. Only the public inputs
determine which allowance is smaller. -/
theorem route_jump {i j : H} (hij : i ≠ j) (B : ℝ) (pairs : ℕ) :
    0 ≤ routeOutageStarts Real.pi B pairs ∧ ∀ s t, s ≤ t →
      μ {p | p ∈ Transit.gate i j B ∧ linkWork i j p s < linkWork i j p t} ≤
        ENNReal.ofReal (routeOutageStarts Real.pi B pairs * (t-s)) := by
  have heq : routeOutageStarts Real.pi B pairs = min (separateOutageStarts Real.pi B pairs)
      (QueueModulation.ratio * ((outageMixTerm Real.pi B pairs (1/2) +
        outageMixTerm Real.pi B pairs (-(1/2)))/2)) := by
    rw [routeOutageStarts,queueModulationRatio,QueueModulation.ratioAt_real,
      show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two]
    rfl
  rw [heq]
  obtain ⟨h₁,h₂⟩ := separate_jump (R := R) hij B pairs
  obtain ⟨hn,hi⟩ := route_mixed_jump (R := R) .outage hij B pairs
  refine ⟨le_min h₁ hn,fun s t h => ?_⟩
  rw [min_mul_of_nonneg _ _ (sub_nonneg.mpr h),ENNReal.ofReal_min]
  exact le_min (h₂ s t h) (hi s t h)

/-- A busy directed FIFO after departure from the host adds waiting
time before both the loss test and the MAC queue. -/
def fifoWork (i j : H) (p : U) : Time → ℝ :=
  PathSample.linkPaused (extractHyper p.1) (extractDyn p.2) i j

/-- Unnormalized work and start rates on the same route event.
Only the mixture logit is independent of the static network score. -/
theorem route_fifo {i j : H} (hij : i ≠ j) (B : ℝ) (pairs : ℕ) :
    let rate := routeFifoMoments Real.pi B pairs
    0 ≤ rate.1 ∧ 0 ≤ rate.2 ∧ ∀ s t, s ≤ t →
      (∫⁻ p : U, (Transit.gate i j B).indicator (fun q =>
        ENNReal.ofReal (fifoWork i j q t - fifoWork i j q s)) p ∂μ ≤
          ENNReal.ofReal (rate.1 * (t-s))) ∧
      μ {p | p ∈ Transit.gate i j B ∧ fifoWork i j p s < fifoWork i j p t} ≤
        ENNReal.ofReal (rate.2 * (t-s)) := by
  obtain ⟨hn,hi⟩ := route_queue_inc (R := R) .fifo hij B pairs
  obtain ⟨hr,hj⟩ := route_mixed_jump (R := R) .fifo hij B pairs
  rw [routeFifoMoments,queueModulationRatio,QueueModulation.ratioAt_real,
    show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two]
  exact ⟨hn,hr,fun s t h => ⟨hi s t h,hj s t h⟩⟩

omit support in
private theorem stormMoments_real (c : ℝ) (b : ℝ → ℝ) (l : Logit ℝ) (d : Durations ℝ) :
    stormMoments c b l d =
      (QueueModulation.ratio * (stormBounds c b l d).1, QueueModulation.ratio * (stormBounds c b l d).2) := by
  rw [stormMoments,queueModulationRatio,QueueModulation.ratioAt_real,
    show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two]
  unfold stormBounds
  rw [sq]
  rfl

/-- A private medium storm follows the transmitting host's network
score, which also enters the round trip selection. -/
theorem route_medium {i j : H} (hij : i ≠ j) (B : ℝ) (pairs : ℕ) :
    let rate := mediumMoments Real.pi B pairs
    let work (p : U) := PathSample.mediumStorm (extractHyper p.1) (extractDyn p.2) i
    0 ≤ rate.1 ∧ 0 ≤ rate.2 ∧ ∀ s t, s ≤ t →
      (∫⁻ p : U, (Transit.gate i j B).indicator (fun q =>
        ENNReal.ofReal (work q t - work q s)) p ∂μ ≤ ENNReal.ofReal (rate.1 * (t-s))) ∧
      μ {p | p ∈ Transit.gate i j B ∧ work p s < work p t} ≤ ENNReal.ofReal (rate.2 * (t-s)) := by
  let event := {θ : HyperSpace H R | baseRtt (extractHyper θ) i j ≤ B}
  let b (a : ℝ) := Transit.gatedMoment Real.pi a B pairs false
  have he : MeasurableSet event := measurableSet_le (measurable_baseRtt_hyper i j) measurable_const
  have hs (a) := Transit.host_score (R := R) hij (Or.inl rfl) a B pairs
  have hb (a) : 0 ≤ b a := (hs a).pos
  have hc := (support.fractions pop.hostLoadCap (by simp [WorldPrior.fractions])).1.le
  have hn := stormBounds_nonneg pop.mediumLoad pop.mediumStorm hc hb
  rw [mediumMoments,stormMoments_real]
  refine ⟨mul_nonneg QueueModulation.ratio_mem.1.le hn.1,
    mul_nonneg QueueModulation.ratio_mem.1.le hn.2,fun _ _ hst =>
      unified_mediumStorm_on_le event hij he (fun a => gated_host_reads hij a B) hb ?_ hst⟩
  intro a
  have hr := gated_host_reads (R := R) hij a B
  refine le_trans (lintegral_unified_fst hr.meas.ennreal_ofReal).symm.le ?_
  refine le_trans (lintegral_mono fun p => ?_) (hs a).avg
  by_cases hp : p ∈ Transit.gate i j B
  · rw [Set.indicator_of_mem (show p.1 ∈ event from hp),Set.indicator_of_mem hp]
  rw [Set.indicator_of_notMem (show p.1 ∉ event from hp),ENNReal.ofReal_zero]
  exact zero_le

/-- The marginal host score at zero tilt counts the admitted paths.
The lower probability of a long round trip gives another upper bound
on the same mass, including when the private loading is negative. -/
theorem route_pass {i j : H} (hij : i ≠ j) (B : ℝ) (pairs : ℕ) :
    RouteMass {θ : HyperSpace H R | baseRtt (extractHyper θ) i j ≤ B}
      (routePass Real.pi B pairs) := by
  let A := {θ : HyperSpace H R | baseRtt (extractHyper θ) i j ≤ B}
  have ha : MeasurableSet A := measurableSet_le (measurable_baseRtt_hyper i j) measurable_const
  have hr : QueueModulation.Reads routeInputs (A.indicator (fun _ => (1 : ℝ≥0∞))) := by
    have h := gated_pair_reads (R := R) hij 0 B (f := fun _ => (1 : ℝ≥0∞)) measurable_const
    have hs : routeCoords (R := R) hij ⊆ routeInputs := by
      intro k hk
      simp only [routeCoords,Set.mem_insert_iff,Set.mem_singleton_iff] at hk
      rcases hk with rfl|rfl|rfl|rfl|rfl <;> exact True.intro
    exact ⟨h.meas,fun θ θ' e => h.agree θ θ' fun k hk => e k (hs hk)⟩
  refine ⟨ha,hr,?_⟩
  simp only [routePass,show AlgScalar.lt s0 B = true ↔ 0 < B from decide_eq_true_iff]
  by_cases hb : 0 < B
  case neg =>
    have hz : A = ∅ := Set.eq_empty_of_forall_notMem fun θ h =>
      hb ((PathSample.baseRtt_pos (extractHyper θ) hij).trans_le h)
    change hyperMeasure.real A ≤ _
    rw [ite_eq_right hb,hz,measureReal_empty]
    exact le_rfl
  rw [ite_eq_left hb]
  change hyperMeasure.real A ≤ min 1 (min (1-longRttMass Real.pi B pairs)
    (Transit.gatedMoment Real.pi 0 B pairs false))
  refine le_min measureReal_le_one (le_min ?_ ?_)
  · rw [le_sub_comm, ← probReal_compl_eq_one_sub ha,
      ← ENNReal.ofReal_le_ofReal_iff measureReal_nonneg,ofReal_measureReal,
      ← lintegral_indicator_one ha.compl]
    refine le_trans (longRttMass_le (R := R) hij hb pairs) (lintegral_mono fun θ => ?_)
    simp only [Set.indicator,Set.mem_compl_iff,A,Set.mem_ofPred_eq,not_le,Pi.one_apply,le_refl]
  have h := Transit.host_score (R := R) hij (Or.inl rfl) 0 B pairs
  rw [← ENNReal.ofReal_le_ofReal_iff h.pos,ofReal_measureReal,← lintegral_indicator_one ha]
  refine le_trans (lintegral_unified_fst hr.meas).symm.le ?_
  simpa only [zero_mul,Real.exp_zero,ENNReal.ofReal_one] using! h.avg

/-- The route can affect actual host work through the shared load
cap. The pointwise bounds on OS work and starts use separate draws. -/
theorem route_host {i j : H} (hij : i ≠ j) (B : ℝ) (pairs : ℕ) :
    let rate := routeHostMoments Real.pi B pairs
    let work (p : U) := PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) i
    0 ≤ rate.1 ∧ 0 ≤ rate.2 ∧ ∀ s t, s ≤ t →
      (∫⁻ p : U, (Transit.gate i j B).indicator (fun q =>
        ENNReal.ofReal (work q t - work q s)) p ∂μ ≤ ENNReal.ofReal (rate.1 * (t-s))) ∧
      μ {p | p ∈ Transit.gate i j B ∧ work p s < work p t} ≤ ENNReal.ofReal (rate.2 * (t-s)) := by
  have g := route_pass (R := R) hij B pairs
  rw [routeHostMoments,queueModulationRatio,QueueModulation.ratioAt_real]
  have h := QueueModulation.ratio_mem.1.le
  exact ⟨mul_nonneg g.nonneg (mul_nonneg h fpHostPausedLoad_nonneg),
    mul_nonneg g.nonneg (mul_nonneg h fpHostPausedRate_nonneg),
    fun _ _ hst => unified_hostPaused_on_le i g hst⟩

/-- A single shared channel process covers both directions. Its
work and starts are needed only on the same admitted routes. -/
theorem route_channel {i j : H} (hij : i ≠ j) (B : ℝ) (pairs : ℕ) :
    let rate := routeChannelMoments Real.pi B pairs
    let work (p : U) := PathSample.channelStorm (extractHyper p.1) (extractDyn p.2)
    0 ≤ rate.1 ∧ 0 ≤ rate.2 ∧ ∀ s t, s ≤ t →
      (∫⁻ p : U, (Transit.gate i j B).indicator (fun q =>
        ENNReal.ofReal (work q t - work q s)) p ∂μ ≤ ENNReal.ofReal (rate.1 * (t-s))) ∧
      μ {p | p ∈ Transit.gate i j B ∧ work p s < work p t} ≤ ENNReal.ofReal (rate.2 * (t-s)) := by
  have hc := (support.fractions pop.channelLoadCap (by simp [WorldPrior.fractions])).1.le
  have hn := stormBounds_nonneg pop.channelLoad pop.channelStorm hc
    (fun a => (Real.exp_pos (a^2/2)).le)
  have heq : (fun a : ℝ => sExp (sDiv (squared a) (sAdd s1 s1))) =
      (fun a => Real.exp (a^2/2)) := by
    funext a
    rw [show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two,sq]
    rfl
  have g := route_pass (R := R) hij B pairs
  rw [routeChannelMoments,channelMoments,heq,stormMoments_real]
  have h := QueueModulation.ratio_mem.1.le
  exact ⟨mul_nonneg g.nonneg (mul_nonneg h hn.1),
    mul_nonneg g.nonneg (mul_nonneg h hn.2),fun _ _ hst => unified_channelStorm_mix_le g hst⟩

/-- Service in the admission history on a fixed set of routes. -/
def routeWork (i j : H) (A : Set U) (p : U) (n : ℕ) : ℝ≥0∞ :=
  A.indicator (fun q => historyWork dep la c kn (linkWork i j) q n) p

include hk in
private theorem leg_rate {i j : H} (hij : i ≠ j) (B : ℝ) (pairs : ℕ) :
    Charge dep (routeWork dep la c kn i j (Transit.gate i j B))
      (duration * routeOutageLoad Real.pi B pairs) := by
  obtain ⟨hl,hi⟩ := route_inc (R := R) hij B pairs
  exact history_rate dep la c kn hk _ (fun _ => switchedCox_tame ..)
    (fun _ => switchedCox_monotone ..) (workMeasurable_outage i j)
    (Transit.gate i j B) (Transit.gate_ms i j B) hl hi

variable (r : Fin R)
local notation "i₀" => dep.sender
local notation "j₀" => dep.host r
local notation "fwd" => linkWork (R := R) i₀ j₀
local notation "rev" => linkWork (R := R) j₀ i₀

/-- Each directed queue pays in proportion to the time it drains.
A single admission window pays at most once in total. -/
def sustainedPaid (A : Set U) (gap : ℝ) (p : U) (n : ℕ) : ℝ≥0∞ :=
  if j₀ = i₀ then 0 else
    if 0 < gap then min 1 (ENNReal.ofReal (1/gap) *
      (routeWork dep la c kn i₀ j₀ A p n + routeWork dep la c kn j₀ i₀ A p n))
    else 1

include hk in
theorem sustainedPaid_rate (B gap : ℝ) (pairs : ℕ) :
    Charge dep (sustainedPaid dep la c kn r (Transit.gate i₀ j₀ B) gap)
      (sustainedShare cfg tp r gap (routeOutageLoad Real.pi B pairs)) := by
  unfold sustainedShare sustainedPaid
  by_cases hr : j₀ = i₀
  · simp only [ite_eq_left (show (cfg).host r = (cfg).sender from hr),ite_eq_left hr,
      show (s0 : ℝ) = 0 from rfl]
    simpa only [ENNReal.ofReal_zero] using Charge.const (dep := dep) (le_refl (0 : ℝ))
  have h : AlgScalar.lt s0 gap = true ↔ 0 < gap := decide_eq_true_iff
  rw [ite_eq_right (show (cfg).host r ≠ (cfg).sender from hr)]
  have hb : Charge dep (fun _ _ => 1) 1 := by
    simpa only [ENNReal.ofReal_one] using Charge.const (dep := dep) zero_le_one
  simp only [ite_eq_right hr,h]
  split
  · next hg =>
    have hrev := leg_rate dep la c kn hk hr B pairs
    have he : Transit.gate (R := R) j₀ i₀ B = Transit.gate i₀ j₀ B := by
      ext p
      change baseRtt (extractHyper p.1) j₀ i₀ ≤ B ↔ baseRtt (extractHyper p.1) i₀ j₀ ≤ B
      rw [baseRtt_symm]
    rw [he] at hrev
    exact hb.min (((leg_rate dep la c kn hk (Ne.symm hr) B pairs).add hrev).scale
      (one_div_nonneg.mpr hg.le))
  exact hb

/-- Only the fraction left after accounting for service on both
directions remains in the physical failure rate. -/
def intermittent (d cut z y : ℝ) (k width steps : ℕ) (p : U) (n : ℕ) : ℝ≥0∞ :=
  screenedResidual dep la c kn r d cut z y k width p n -
    sustainedPaid dep la c kn r Set.univ (serviceSpan tp d k width steps) p n

/-- Restricting the work estimate to routes inside both cutoffs leaves
the unpriced part of each frame unchanged, even before taking means. -/
theorem intermittent_eq (d cut z y : ℝ) (k width steps : ℕ) (p : U) (n : ℕ) :
    intermittent dep la c kn r d cut z y k width steps p n =
    screenedResidual dep la c kn r d cut z y k width p n -
      sustainedPaid dep la c kn r (Transit.gate i₀ j₀ (min d cut))
        (serviceSpan tp d k width steps) p n := by
  unfold intermittent
  by_cases ha : p ∈ Transit.gate i₀ j₀ (min d cut)
  · simp only [sustainedPaid,routeWork,Set.indicator_of_mem ha,Set.indicator_univ]
  have hg : ¬ baseRtt (extractHyper p.1) i₀ j₀ ≤ min d cut := ha
  have hz (v : ℝ) : admissionResidual dep la c kn r d cut (.repeated v k width) p n = 0 := by
    by_cases hc : baseRtt (extractHyper p.1) i₀ j₀ ≤ cut
    · have hd : ¬ baseRtt (extractHyper p.1) i₀ j₀ ≤ d := fun h => hg (le_min h hc)
      simp only [admissionResidual,filteredFailure,remainingFailure,hd,false_and,ite_false,ite_self]
    simp only [admissionResidual,hc,and_false,ite_false]
  simp only [screenedResidual,physicalResidual,hz,zero_tsub]

private theorem drain_lt (p : U) {n : ℕ} {gap : ℝ} (hr : j₀ ≠ i₀)
    (hp : sustainedPaid dep la c kn r Set.univ gap p n < 1) :
    let t := (unifiedWorld dep p).source.capture n
    0 < gap ∧ served (fwd p) (t+V) - served (fwd p) (t-L) +
      (served (rev p) (t+V) - served (rev p) (t-L)) < gap := by
  simp only [sustainedPaid,ite_eq_right hr,routeWork,Set.indicator_univ] at hp
  split at hp
  · next hg =>
    have h := (min_lt_iff.mp hp).resolve_left (lt_irrefl _)
    rw [one_div,ENNReal.ofReal_inv_of_pos hg,mul_comm,← div_eq_mul_inv,
      ENNReal.div_lt_iff (.inl (ENNReal.ofReal_pos.mpr hg).ne') (.inl ENNReal.ofReal_ne_top),
      one_mul] at h
    exact ⟨hg,lt_of_not_ge fun he => h.not_ge
      ((ENNReal.ofReal_le_ofReal he).trans ENNReal.ofReal_add_le)⟩
  exact (lt_irrefl _ hp).elim

omit pop [DecidableEq H] support in
private theorem clear_between {X Y : Time → ℝ} (ht : Tame X) (hm : Monotone X)
    (hy : Tame Y) (hn : Monotone Y) {s t a b g : Time}
    (hs : s ≤ a) (ht' : b ≤ t) (hg : 0 < g) (hd : g < b-a)
    (hu : served X t - served X s + (served Y t - served Y s) < g) :
    ∃ u ∈ Set.Ioo a b, backlog X u = 0 ∧ backlog Y u = 0 := by
  let e := (b-a-g)/4
  have he : 0 < e := div_pos (by linarith only [hd]) (by norm_num)
  have hgap : g ≤ b-e-(a+e) := by unfold e; linarith only [hd]
  have h₁ : s ≤ a+e := hs.trans (le_add_of_nonneg_right he.le)
  have h₂ : b-e ≤ t := (sub_le_self _ he.le).trans ht'
  by_contra hall
  have h := served_pair_ge ht hm hy hn (sub_nonneg.mp (hg.le.trans hgap))
  have hlow := h fun u ⟨ha,hb⟩ => by
    by_cases hx : 0 < backlog X u
    · exact .inl hx
    refine .inr (lt_of_not_ge fun h => hall ⟨u,?_,?_,?_⟩)
    · exact ⟨(lt_add_of_pos_right _ he).trans_le ha,hb.trans_lt (sub_lt_self _ he)⟩
    · exact le_antisymm (not_lt.mp hx) (backlog_nonneg _ _)
    exact le_antisymm h (backlog_nonneg _ _)
  exact hu.not_ge (hgap.trans (hlow.trans (add_le_add
    (sub_le_sub (served_mono ht hm h₂) (served_mono ht hm h₁))
    (sub_le_sub (served_mono hy hn h₂) (served_mono hy hn h₁)))))

include hk in
private theorem unpaid (p : U) {d cut z y : ℝ} {n k width steps : ℕ}
    (hf : Fits tp d) (hy : y ≤ z)
    (hp : intermittent dep la c kn r d cut z y k width steps p n ≠ 0) :
    let t := (unifiedWorld dep p).source.capture n
    obstructed dep la c kn r p d cut z k width n ∧
      0 < serviceSpan tp d k width steps ∧
      served (fwd p) (t+V) - served (fwd p) (t-L) +
        (served (rev p) (t+V) - served (rev p) (t-L)) < serviceSpan tp d k width steps := by
  have hlt : sustainedPaid dep la c kn r Set.univ (serviceSpan tp d k width steps) p n <
      screenedResidual dep la c kn r d cut z y k width p n :=
    tsub_pos_iff_lt.mp (pos_iff_ne_zero.mpr hp)
  have h := screenedResidual_obstructed dep la c kn hk r p hf hy (ne_of_gt (zero_le.trans_lt hlt))
  have hpaid := hlt.trans_le (screenedResidual_le_one dep la c kn r _ _ _ _ _ _ p n)
  exact ⟨h,drain_lt dep la c kn r p h.1 hpaid⟩

omit pop support [DecidableEq H] in
include hk in
private theorem span_le {d : ℝ} (hd : 0 ≤ d) {k width steps : ℕ} :
    serviceSpan tp d k width steps ≤ obstructionSpan tp d (max k width) ∧
    serviceSpan tp d k width steps ≤ Real.exp (-maxClockLogRate) * (steps * attemptSpan tp d) := by
  have hn := (tightParams_tick_pos dep la c hk.syncUpdatePeriod_pos).le.trans
    (span_ge dep la c kn hk hd)
  have bound (x : ℕ) (hx : min (max k width) (steps+1) - 1 ≤ x) :
      serviceSpan tp d k width steps ≤ Real.exp (-maxClockLogRate) * (x * attemptSpan tp d) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx) hn)
      (Real.exp_pos _).le
  exact ⟨bound _ (Nat.sub_le_sub_right (min_le_left ..) 1),bound _ (by omega)⟩

include hk in
/-- The remaining physical failures straddle an instant when both
outage queues are clear. Storm losses, late replies and repeated
outages with a recovery between them still need to be priced. -/
theorem intermittent_witness (p : U) {d cut z y : ℝ} {n k width steps : ℕ}
    (hf : Fits tp d) (hy : y ≤ z)
    (hp : intermittent dep la c kn r d cut z y k width steps p n ≠ 0)
    {forward : ℝ} (hforward : forward ≤ d) :
    obstructed dep la c kn r p d cut z k width n ∧
    ∃ a b, (unifiedWorld dep p).source.capture n - L ≤ a ∧
      b ≤ (unifiedWorld dep p).source.capture n + V ∧
      obstructionSpan tp d (max k width) < b-a ∧ b-a ≤ E * probeWindow tp ∧
      routeObstacle dep r p z d forward a ∧ routeObstacle dep r p z d forward b ∧
      ∃ u ∈ Set.Ioo a b, backlog (fwd p) u = 0 ∧ backlog (rev p) u = 0 := by
  obtain ⟨h,hg',hu⟩ := unpaid dep la c kn hk r p hf hy hp
  have hspan := (span_le dep la c kn hk (k := k) (width := width) (steps := steps) hf.nonneg).1
  have hg := hg'.trans_le hspan
  have hpos : 0 < max k width := by
    by_contra! hz
    rw [obstructionSpan,show max k width - 1 = 0 by omega] at hg
    change 0 < _ * ((↑(0 : ℕ) : ℝ) * _) at hg
    simp only [Nat.cast_zero,zero_mul,mul_zero,lt_self_iff_false] at hg
  obtain ⟨a,b,ha,hb,hd,hs,ox,oy⟩ := obstructed_span dep la c kn hk r p hf h hpos hforward
  exact ⟨h,a,b,ha,hb,hd,hs,ox,oy,clear_between (switchedCox_tame ..) (switchedCox_monotone ..)
    (switchedCox_tame ..) (switchedCox_monotone ..) ha hb hg hd (hu.trans_le hspan)⟩

local notation "rs" p:max => Clock.read (World.clock (unifiedWorld dep p) dep.sender)

/-- Probe slots with an obstruction even though neither outage queue
is busy at the observed time. All starts use the sender clock. -/
def otherAttempts (p : U) (d z forward l : ℝ) (other : Finset ℝ) (screen : ProbeScreen := .outage)
    (mac : Option ℝ := none) (purpose : ProbeUse := .admission) : Prop :=
    (∀ x ∈ other, ∀ y ∈ other, x < y → x + attemptSpan tp d ≤ y) ∧
    (∀ x ∈ other, l ≤ x ∧ x + attemptSpan tp d < l + purpose.interval tp ∧
      ∃ s, x < (rs p) s ∧ (rs p) s ≤ x + attemptSpan tp d ∧
        routeObstacle dep r p z d forward s screen mac ∧
        backlog (fwd p) s = 0 ∧ backlog (rev p) s = 0)

/-- A test on the physical trajectory alone. All the observations must
fit in one probe interval. The other attempts have disjoint slots and find
both outage queues empty. Distinct cumulative work levels require
distinct increases after the first observed level. -/
def recurrent (p : U) (d cut z : ℝ) (k steps n : ℕ) : Prop :=
  j₀ ≠ i₀ ∧ baseRtt (extractHyper p.1) i₀ j₀ ≤ min d cut ∧
  ∀ forward ≤ d, ∃ (l : ℝ) (other levels : Finset ℝ),
    searchLeft dep la c kn r .admission ((rs p) ((unifiedWorld dep p).source.capture n)) ≤ l ∧
    l + probeWindow tp ≤ searchRight dep la c kn r .admission ((rs p) ((unifiedWorld dep p).source.capture n)) ∧
    residualCount k steps ≤ other.card + 2 * (levels.card - 1) ∧
    otherAttempts dep la c kn r p d z forward l other ∧
    ∀ v ∈ levels, ∃ s, l < (rs p) s ∧ (rs p) s < l + probeWindow tp ∧
      (0 < backlog (fwd p) s ∨ 0 < backlog (rev p) s) ∧ fwd p s + rev p s = v

include hk in
/-- A residual due entirely to link outages needs at least
ceil((k − steps)/2) new inputs after the first observation. Each
attempt with a different cause can replace one unit of this count. -/
theorem intermittent_recurrent (p : U) {d cut z y : ℝ} {n k width steps : ℕ}
    (hf : Fits tp d) (hy : y ≤ z)
    (hp : intermittent dep la c kn r d cut z y k width steps p n ≠ 0) :
    recurrent dep la c kn r p d cut z k steps n := by
  obtain ⟨h,hg,hu⟩ := unpaid dep la c kn hk r p hf hy hp
  have hg' := (span_le dep la c kn hk (k := k) (width := width) (steps := steps) hf.nonneg).2
  have hsteps : 0 < steps := Nat.pos_of_ne_zero fun he => by
    have hp' := hg.trans_le hg'
    rw [he,Nat.cast_zero,zero_mul,mul_zero] at hp'
    exact (lt_irrefl _ hp')
  have ht := mul_lt_mul_of_pos_left (hu.trans_le hg') (Real.exp_pos maxClockLogRate)
  rw [← mul_assoc E,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at ht
  have hw := (tightParams_tick_pos dep la c hk.syncUpdatePeriod_pos).trans_le
    (span_ge dep la c kn hk hf.nonneg)
  refine ⟨h.1,h.2.1,fun forward hforward => ?_⟩
  obtain ⟨l,xs,hl,hr,hn,_,hs,ho⟩ := h.2.2 forward hforward
  choose! obs hobs using fun x hx => (ho x hx).2.2
  let busy x := 0 < backlog (fwd p) (obs x) ∨ 0 < backlog (rev p) (obs x)
  let hits := xs.filter busy
  let other := xs.filter fun x => ¬ busy x
  let Z x := fwd p (obs x) + rev p (obs x)
  have time {x : ℝ} (hx : x ∈ xs) :
      l < (rs p) (obs x) ∧ (rs p) (obs x) < l + probeWindow tp :=
    ⟨(ho x hx).1.trans_lt (hobs x hx).1,(hobs x hx).2.1.trans_lt (ho x hx).2.1⟩
  have count : hits.card < steps + 2 * (hits.image Z).card := by
    refine busy_below (switchedCox_tame ..) (switchedCox_monotone ..)
      (switchedCox_tame ..) (switchedCox_monotone ..)
      ((unifiedWorld dep p).clock dep.sender).strictMono
      (fun _ _ hab => (unifiedWorld_clock_sub_bounds dep p dep.sender hab).2)
      hw hsteps ht hits obs (fun x hx u hu => hs x (mem_filter.mp hx).1 u (mem_filter.mp hu).1) ?_
    intro x hx
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    obtain ⟨ha,hd⟩ := send_bounds dep la c kn hk r p (hl.trans (time hx).1.le)
      ((time hx).2.le.trans hr)
    exact ⟨ha,hd,(hobs x hx).1,(hobs x hx).2.1,hb⟩
  refine ⟨l,other,hits.image Z,hl,hr,?_,
    ⟨fun x hx u hu => hs x (mem_filter.mp hx).1 u (mem_filter.mp hu).1,?_⟩,?_⟩
  · have he : hits.card + other.card = xs.card := card_filter_add_card_filter_not busy
    unfold residualCount
    omega
  · intro x hx
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    exact ⟨(ho x hx).1,(ho x hx).2.1,obs x,(hobs x hx).1,(hobs x hx).2.1,(hobs x hx).2.2,
      le_antisymm (not_lt.mp fun hv => hb (.inl hv)) (backlog_nonneg _ _),
      le_antisymm (not_lt.mp fun hv => hb (.inr hv)) (backlog_nonneg _ _)⟩
  intro v hv
  obtain ⟨x,hx,he⟩ := mem_image.mp hv
  obtain ⟨hx,hb⟩ := mem_filter.mp hx
  exact ⟨obs x,(time hx).1,(time hx).2,hb,he⟩

/-- A deterministic-time event on the two links of a remote route.
The cutoff and the two directions share their latent network history. -/
def riseEvent (B : ℝ) (j : ℕ) (a b : Time) : Set U :=
  {p | j₀ ≠ i₀ ∧ p ∈ Transit.gate i₀ j₀ B ∧ rises (fun t => fwd p t + rev p t) a b j}

/-- A uniform probability under the full prior. This needs no
independence between probe scheduling, either link or the source clock. -/
def riseRisk (B D : ℝ) (j : ℕ) : ℝ≥0∞ :=
  ⨆ a : Time, μ (riseEvent dep r B j a (a+D))

def riseScan (B h D : ℝ) (j N : ℕ) (u : Time) (p : U) : Prop :=
  ∃ i ∈ range N, p ∈ riseEvent dep r B j (u+i*h) (u+i*h+D)

private theorem riseScan_meas {Ω : Type} [MeasurableSpace Ω] {p : Ω → U} {u : Ω → Time}
    (hp : Measurable p) (hu : Measurable u) (B h D : ℝ) (j N : ℕ) :
    MeasurableSet {x | riseScan dep r B h D j N (u x) (p x)} := by
  have hm : Measurable (fun x t => fwd (p x) t + rev (p x) t) :=
    Measurable.of_eval fun t =>
      ((measurable_pi_apply t).comp ((workMeasurable_outage i₀ j₀).path.comp hp)).add
        ((measurable_pi_apply t).comp ((workMeasurable_outage j₀ i₀).path.comp hp))
  simp only [riseScan,riseEvent,Set.ofPred_exists,Set.ofPred_and]
  exact .iUnion fun i => .inter (.const _) (.inter (.const _)
    (.inter ((Transit.gate_ms i₀ j₀ B).preimage hp)
      (rises_meas hm (hu.add_const _) ((hu.add_const _).add_const _) j)))

private theorem riseScan_cost (B h D : ℝ) (j N : ℕ) (u : Time) :
    (∫⁻ p, if riseScan dep r B h D j N u p then 1 else 0 ∂μ) ≤
      ENNReal.ofReal (N * (riseRisk dep r B D j).toReal) := by
  have hm : MeasurableSet {p | riseScan dep r B h D j N u p} :=
    riseScan_meas dep r measurable_id measurable_const B h D j N
  have he : (∫⁻ p, if riseScan dep r B h D j N u p then 1 else 0 ∂μ) =
      μ {p | riseScan dep r B h D j N u p} := by
    rw [← setLIntegral_one,← lintegral_indicator hm]
    rfl
  have hf : riseRisk dep r B D j ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (iSup_le fun _ => prob_le_one) ENNReal.one_lt_top)
  rw [he,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,ENNReal.ofReal_toReal hf]
  let A := fun i : ℕ => riseEvent dep r B j (u+i*h) (u+i*h+D)
  have hu : {p | riseScan dep r B h D j N u p} = ⋃ i ∈ range N, A i := by
    ext p
    simp only [Set.mem_ofPred_eq,riseScan,Set.mem_iUnion,A,exists_prop]
  rw [hu]
  refine (measure_biUnion_finset_le (range N) A).trans ?_
  calc
    _ ≤ ∑ _i ∈ range N, riseRisk dep r B D j :=
      sum_le_sum fun i _ => le_iSup (fun a => μ (riseEvent dep r B j a (a+D))) (u+i*h)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

/-- At the source frame, count any qualifying window once. -/
def burstPaid (B h : ℝ) (j : ℕ) (p : U) (n : ℕ) : ℝ≥0∞ :=
  if riseScan dep r B h (h+E*probeWindow tp) j (riseWindows tp h)
      ((unifiedWorld dep p).source.capture n - L) p then 1 else 0

/-- Move to deterministic times by enlarging each window by at most
one source period. Union bound over windows, never over probe times. -/
theorem burstPaid_rate (B h : ℝ) (j : ℕ) :
    Charge dep (burstPaid dep la c kn r B h j)
      (riseWindows tp h * (riseRisk dep r B (riseDuration cfg tp h) j).toReal) := by
  let g (p : U) (s : Time) : ℝ≥0∞ :=
    if riseScan dep r B h (riseDuration cfg tp h) j (riseWindows tp h)
        (s-E/dep.rate-L) p then 1 else 0
  refine charge_of_trueTime dep (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
    ?_ g ?_ (fun s => riseScan_cost dep r _ _ _ _ _ _) ?_
  · intro n
    exact Measurable.ite (riseScan_meas dep r measurable_id
      (((unifiedWorld_measurableWorld dep).capture n).sub_const _) ..) measurable_const measurable_const
  · exact Measurable.ite (riseScan_meas dep r measurable_fst
      ((measurable_snd.sub_const _).sub_const _) ..) measurable_const measurable_const
  intro p n s hs
  dsimp only [burstPaid,g]
  split
  · next ha =>
    obtain ⟨i,hi,hr,hg,ht⟩ := ha
    refine le_of_eq (Eq.symm (ite_eq_left ⟨i,hi,hr,hg,rises_mono ?_ ?_ ht⟩))
    · linarith only [hs.2,frame_duration_le dep p n]
    have hd : riseDuration cfg tp h = h+E*probeWindow tp+E/dep.rate := by
      rw [riseDuration,maxClockLogRateK_eq]
      rfl
    rw [hd]
    linarith only [hs.1]
  exact zero_le

omit pop support [DecidableEq H] in
private theorem rise_cell {h t a : Time} (hh : 0 < h)
    (hl : t-L ≤ a) (hu : a ≤ t+V) :
    ∃ i ∈ range (riseWindows tp h), t-L+i*h ≤ a ∧ a < t-L+i*h+h := by
  let i := ⌊(a-(t-L))/h⌋₊
  have lo : (i : ℝ)*h ≤ a-(t-L) :=
    (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hl) hh.le))
  have hi : a-(t-L) < ((i : ℝ)+1)*h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)
  refine ⟨i,mem_range.mpr ?_,by linarith only [lo],by linarith only [hi]⟩
  rw [riseWindows,maxClockLogRateK_eq]
  change i < ⌊(L+V)/h⌋₊ + 1
  exact Nat.lt_succ_of_le (Nat.floor_mono
    (div_le_div_of_nonneg_right (by linarith only [hu]) hh.le))

include hk in
/-- The earliest observation fixes one covering interval. Its upper
endpoint is strictly after all the observations, so jumps at the last
probe are counted even if the source and the links are dependent. -/
private theorem riseScan_of_levels (p : U) {h B l : ℝ} {n j : ℕ} {levels : Finset ℝ}
    (hh : 0 < h) (hr : j₀ ≠ i₀) (hg : p ∈ Transit.gate i₀ j₀ B)
    (hl : searchLeft dep la c kn r .admission ((rs p) ((unifiedWorld dep p).source.capture n)) ≤ l)
    (hu : l + probeWindow tp ≤ searchRight dep la c kn r .admission
      ((rs p) ((unifiedWorld dep p).source.capture n)))
    (hn : j < levels.card)
    (hobs : ∀ v ∈ levels, ∃ s, l < (rs p) s ∧ (rs p) s < l + probeWindow tp ∧
      (0 < backlog (fwd p) s ∨ 0 < backlog (rev p) s) ∧ fwd p s + rev p s = v) :
    riseScan dep r B h (h+E*probeWindow tp) j (riseWindows tp h)
      ((unifiedWorld dep p).source.capture n - L) p := by
  choose! t ht using hobs
  obtain ⟨v,hv,hmin⟩ := exists_min_image levels t (card_pos.mp ((Nat.zero_le _).trans_lt hn))
  obtain ⟨ha,hb⟩ := send_bounds dep la c kn hk r p (hl.trans (ht v hv).1.le)
    ((ht v hv).2.1.le.trans hu)
  obtain ⟨i,hi,hlo,hhi⟩ := rise_cell dep la c kn hh ha hb
  refine ⟨i,hi,hr,hg,rises_of_levels (fun u =>
    ((workMeasurable_outage i₀ j₀).right p u).add
      ((workMeasurable_outage j₀ i₀).right p u)) hn ?_⟩
  intro w hw
  have hs : (rs p) (t w) - (rs p) (t v) ≤ probeWindow tp := by
    linarith only [(ht w hw).2.1,(ht v hv).1]
  have hw' := clock_duration dep p dep.sender
    ((sub_nonneg.mpr (((unifiedWorld dep p).clock dep.sender).strictMono.monotone
      (hmin w hw))).trans hs) hs
  exact ⟨t w,hlo.trans (hmin w hw),by linarith only [hhi,hw'],(ht w hw).2.2.2⟩

/-- Disjoint failures witnessed while both directed link queues
are empty, on a route inside both cutoffs. -/
def otherFailures (p : U) (d cut z : ℝ) (count n : ℕ) (screen : ProbeScreen := .outage)
    (purpose : ProbeUse := .admission) (mac : Option ℝ := none) : Prop :=
  j₀ ≠ i₀ ∧ baseRtt (extractHyper p.1) i₀ j₀ ≤ min d cut ∧
  ∀ forward ≤ d, ∃ (l : ℝ) (other : Finset ℝ),
    searchLeft dep la c kn r purpose ((rs p) ((unifiedWorld dep p).source.capture n)) ≤ l ∧
    l + purpose.interval tp ≤ searchRight dep la c kn r purpose
      ((rs p) ((unifiedWorld dep p).source.capture n)) ∧
    count ≤ other.card ∧ otherAttempts dep la c kn r p d z forward l other screen mac purpose

/-- If fewer than j rises occur, a minimum number of disjoint
attempts in one interval must have another physical obstruction. -/
def otherRun (p : U) (d cut z : ℝ) (k steps j n : ℕ) : Prop :=
  otherFailures dep la c kn r p d cut z (otherCount k steps j) n

include hk in
private theorem recurrent_split (p : U) {h d cut z : ℝ} {k steps n : ℕ}
    (hh : 0 < h) (j : ℕ) (hr : recurrent dep la c kn r p d cut z k steps n) :
    burstPaid dep la c kn r (min d cut) h j p n = 1 ∨
      otherRun dep la c kn r p d cut z k steps j n := by
  unfold burstPaid
  split
  · exact .inl rfl
  next he =>
    refine .inr ⟨hr.1,hr.2.1,fun forward hf => ?_⟩
    obtain ⟨l,other,levels,hl,hu,hn,ho,hobs⟩ := hr.2.2 forward hf
    have hb : levels.card ≤ j := le_of_not_gt fun hj => he
      (riseScan_of_levels dep la c kn hk r p hh hr.1 hr.2.1 hl hu hj hobs)
    refine ⟨l,other,hl,hu,?_,ho⟩
    unfold otherCount
    omega

end Outages

section Rate
variable (δ cut z β y α : Fin R → ℝ) (k width steps : Fin R → ℕ)

/-- Unpaid failures retain the service deduction on each frame. -/
def intermittentRate :=
  frameRate dep (fun j =>
    intermittent dep la c kn j (δ j) (cut j) (z j) (y j) (k j) (width j) (steps j))

include hk in
/-- Under the full prior, only histories passing both physical tests
can contribute to the remaining cost. Their frequency is still open. -/
theorem intermittentRate_le_recurrent (hf : ∀ j, Fits tp (δ j)) (hy : ∀ j, y j ≤ z j) :
    intermittentRate dep la c kn δ cut z y k width steps ≤
      frameRate dep (fun j ω n =>
        if obstructed dep la c kn j ω (δ j) (cut j) (z j) (k j) (width j) n ∧
          recurrent dep la c kn j ω (δ j) (cut j) (z j) (k j) (steps j) n then 1 else 0) := by
  refine frameRate_mono dep fun j p n => ?_
  by_cases he : intermittent dep la c kn j (δ j) (cut j) (z j) (y j) (k j) (width j) (steps j) p n = 0
  · rw [he]; exact zero_le
  have ho := (unpaid dep la c kn hk j p (hf j) (hy j) he).1
  have hr := intermittent_recurrent dep la c kn hk j p (hf j) (hy j) he
  rw [ite_eq_left (And.intro ho hr)]
  exact le_trans tsub_le_self (screenedResidual_le_one dep la c kn j _ _ _ _ _ _ p n)

include hk in
/-- Full-prior bound on the intermittent term of `sustainedEstimate`.
The first term uses fixed-time probabilities on each route. The second
retains failures witnessed with both link outage queues clear. -/
theorem intermittentRate_le_windows (hR : 0 < R) (hf : ∀ r, Fits tp (δ r))
    (hy : ∀ r, y r ≤ z r) (h : Fin R → ℝ) (hh : ∀ r, 0 < h r) (j : Fin R → ℕ) :
    intermittentRate dep la c kn δ cut z y k width steps ≤
      ENNReal.ofReal (speakerMean fun r => riseWindows tp (h r) *
        (riseRisk dep r (min (δ r) (cut r)) (riseDuration cfg tp (h r)) (j r)).toReal) +
      frameRate dep (fun r p n =>
        if otherRun dep la c kn r p (δ r) (cut r) (z r) (k r) (steps r) (j r) n then 1 else 0) := by
  have hp := Charge.mean hR fun r =>
    burstPaid_rate dep la c kn r (min (δ r) (cut r)) (h r) (j r)
  refine Charge.split_rate
    (g := fun p n => (R : ℝ≥0∞)⁻¹ * ∑ r,
      if otherRun dep la c kn r p (δ r) (cut r) (z r) (k r) (steps r) (j r) n then 1 else 0)
    (y := fun p n => (R : ℝ≥0∞)⁻¹ *
      ∑ r, intermittent dep la c kn r (δ r) (cut r) (z r) (y r) (k r) (width r) (steps r) p n)
    hp ?_
  intro p n
  rw [← mul_add,← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => ?_) zero_le
  by_cases he : intermittent dep la c kn r (δ r) (cut r) (z r) (y r) (k r) (width r) (steps r) p n = 0
  · rw [he]; exact zero_le
  have hr := intermittent_recurrent dep la c kn hk r p (hf r) (hy r) he
  refine le_trans (le_trans tsub_le_self (screenedResidual_le_one dep la c kn r _ _ _ _ _ _ p n)) ?_
  rcases recurrent_split dep la c kn hk r p (hh r) (j r) hr with hb|ho
  · rw [hb]; exact le_self_add
  rw [ite_eq_left ho]; exact le_add_self

/-- The explicit service charge and the unpriced part together cover
the failures left after the propagation, mark and drop tests. -/
def sustainedEstimate (pairs : ℕ) :=
  withPhysicalRate dep la c kn δ cut z β y α k width pairs
    (ENNReal.ofReal (speakerMean fun j =>
      sustainedShare cfg tp j (serviceSpan tp (δ j) (k j) (width j) (steps j))
        (routeOutageLoad Real.pi (min (δ j) (cut j)) pairs)) +
    intermittentRate dep la c kn δ cut z y k width steps)

include hk in
/-- No condition on the observed outage rate, request times or link
dependence. The remaining term can be nonzero only on histories
covered by `intermittent_witness` and `intermittent_recurrent`. -/
theorem physicalShare_le_sustained (hR : 0 < R) (pairs : ℕ) :
    physicalShare dep la c kn δ cut z β y α k width pairs ≤
    sustainedEstimate dep la c kn δ cut z β y α k width steps pairs := by
  have hp := Charge.mean hR fun j =>
    sustainedPaid_rate dep la c kn hk j (min (δ j) (cut j))
      (serviceSpan tp (δ j) (k j) (width j) (steps j)) pairs
  refine add_le_add le_rfl (add_le_add le_rfl (Charge.split_rate
    (g := fun ω n => (R : ℝ≥0∞)⁻¹ *
      ∑ j, intermittent dep la c kn j (δ j) (cut j) (z j) (y j) (k j) (width j) (steps j) ω n)
    (y := fun ω n => (R : ℝ≥0∞)⁻¹ *
      ∑ j, screenedResidual dep la c kn j (δ j) (cut j) (z j) (y j) (k j) (width j) ω n) hp ?_))
  intro ω n
  rw [← mul_add,← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) zero_le
  rw [intermittent_eq]
  exact le_add_tsub

end Rate
end Unisono.Solutions.Tight.Bellman.ProbeGrid
