-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.ClockBand
public import Unisono.Solutions.Adaptive.UnifiedTightSyncWin

/-!
# Bounding the sender's clock estimate by valid probe arrivals

One timely observation in every open probe interval suffices for
the sender's actual clock update. The interval fits inside the half
covered by the active minima. The finite replay uses cells half as long.
The probability bound charges a missing interval, so a single empty cell need not
count as a probe outage. Neither bound assumes independence from
window rotation or playback selection.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman.ProbeGrid
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming
open Unisono.Solutions.Adaptive (asked_step_eq block_le)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified (codedSolution_plays_capture_lt_out)

set_option linter.concreteInstances false

section Cells

theorem maxPongAge_eq (q : DerivedParams ℝ) : maxPongAge q = 1/4 * q.knobs.syncWin := by
  change q.knobs.syncWin / (1+1) / (1+1) = _
  ring

theorem probeWindow_eq (q : DerivedParams ℝ) :
    probeWindow q = max (1/4 * q.knobs.syncWin) (min (1/2 * q.knobs.syncWin) q.fenceAge) := by
  change max (maxPongAge q) (min (q.knobs.syncWin / (1+1)) q.fenceAge) = _
  rw [maxPongAge_eq, show q.knobs.syncWin / (1+1) = 1/2 * q.knobs.syncWin by ring]

theorem maxPongAge_le (q : DerivedParams ℝ) : maxPongAge q ≤ probeWindow q :=
  le_max_left _ _

theorem probeWindow_le_half (q : DerivedParams ℝ) (hw : 0 < q.knobs.syncWin) :
    probeWindow q ≤ 1/2 * q.knobs.syncWin := by
  rw [probeWindow_eq]
  exact max_le (by linarith only [hw]) (min_le_left ..)

theorem playbackWindow_le_half (q : DerivedParams ℝ) (hw : 0 < q.knobs.syncWin) (w : ℝ) :
    playbackWindow q w ≤ 1/2 * q.knobs.syncWin := by
  change max (probeWindow q) (min (q.knobs.syncWin / (1+1)) w) ≤ _
  rw [show q.knobs.syncWin / (1+1) = 1/2 * q.knobs.syncWin by ring]
  exact max_le (probeWindow_le_half q hw) (min_le_left ..)

/-- The rightmost probe interval in the selected half starts at
most this far before the latest valid update. -/
def replyLookback (q : DerivedParams ℝ) : ℝ :=
  1/2 * q.knobs.syncWin + probeWindow q

theorem replyLookback_pos (q : DerivedParams ℝ) (hw : 0 < q.knobs.syncWin) :
    0 < replyLookback q := by
  have hp := maxPongAge_le q
  rw [maxPongAge_eq] at hp
  unfold replyLookback
  linarith only [hw,hp]

theorem step_eq (q : DerivedParams ℝ) : step q = probeWindow q / 2 := by
  change probeWindow q / (1+1) = _
  rw [one_add_one_eq_two]

theorem span_eq (q : DerivedParams ℝ) : span q = 3/2 * q.knobs.syncWin + q.fenceAge := by
  change q.knobs.syncWin + q.knobs.syncWin / (1+1) + q.fenceAge = _
  ring

theorem headerLookback_le_span (q : DerivedParams ℝ) (hw : 0 < q.knobs.syncWin)
    (hf : probeWindow q ≤ q.fenceAge) : headerLookback q ≤ span q := by
  change q.knobs.syncWin + probeWindow q ≤ span q
  rw [span_eq]
  linarith only [hw,hf]

private theorem interior (q : DerivedParams ℝ) (hw : 0 < q.knobs.syncWin)
    {ref a b : ℝ} (ha : ref - span q ≤ a) (hab : a + probeWindow q ≤ b)
    (hb : b ≤ ref) :
    ∃ i < cells q, a < left q ref i ∧ left q ref i + step q ≤ b := by
  have hstep := step_eq q
  have hd : 0 < step q := by
    linarith only [maxPongAge_eq q,maxPongAge_le q,hstep,hw]
  let start := ref - span q
  let j := ⌊(a - start) / step q⌋₊
  have hlo : (j : ℝ) * step q ≤ a - start :=
    (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ha) hd.le))
  have hhi : a - start < ((j : ℝ) + 1) * step q :=
    (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have he : left q ref (j+1) = start + ((j : ℝ) + 1) * step q := by
    rw [← Nat.cast_add_one]
    rfl
  have hr : left q ref (j+1) + step q ≤ b := by
    rw [he]
    linarith only [hlo, hab, hstep]
  refine ⟨j + 1, ?_, lt_of_lt_of_eq (by linarith only [hhi] : a < start + ((j : ℝ)+1) * step q) he.symm, hr⟩
  change j + 1 + 1 ≤ ⌊span q / step q⌋₊
  apply Nat.le_floor
  rw [le_div_iff₀ hd, Nat.cast_add_one, Nat.cast_add_one]
  rw [he] at hr
  unfold start at hr
  linarith only [hr, hb]

private theorem winning {q : DerivedParams ℝ} {l : ℝ} {xs : List (ℝ × ℝ)}
    {d : ℝ} (ha : best q l xs ≤ d) (hd : d < q.syncBudget) :
    ∃ x ∈ xs, l ≤ x.1 ∧ x.1 < l + step q ∧
      x.2 / 2 + q.syncSlopeCap * q.fenceAge ≤ d := by
  have h (ys : List (ℝ × ℝ)) (z : ℝ) :
      ys.foldl (fun acc x => sMin acc (offer q l x)) z ≤ d →
        z ≤ d ∨ ∃ x ∈ ys, offer q l x ≤ d := by
    induction ys generalizing z with
    | nil => exact Or.inl
    | cons y ys ih =>
      rw [List.foldl_cons]
      intro ht
      rcases ih _ ht with ht | ⟨x,hx,he⟩
      · rcases min_le_iff.mp ht with h₁ | h₂
        · exact Or.inl h₁
        exact Or.inr ⟨y,List.mem_cons_self,h₂⟩
      exact Or.inr ⟨x,List.mem_cons_of_mem _ hx,he⟩
  obtain ⟨x,hx,he⟩ := (h xs q.syncBudget ha).resolve_left hd.not_ge
  unfold offer at he
  split at he
  · next yes =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp yes
    refine ⟨x,hx,of_decide_eq_true h₁,of_decide_eq_true h₂,?_⟩
    rw [← one_add_one_eq_two]
    exact he
  · exact (hd.not_ge he).elim

private theorem max_bounds (q : DerivedParams ℝ) (ref : ℝ) (xs : List (ℝ × ℝ)) :
    0 ≤ allowance q ref xs ∧
      ∀ i < cells q, best q (left q ref i) xs ≤ allowance q ref xs := by
  let f := fun i => best q (left q ref i) xs
  have h (is : List ℕ) (z : ℝ) :
      let m := is.foldl (fun acc i => sMax acc (f i)) z
      z ≤ m ∧ ∀ i ∈ is, f i ≤ m := by
    induction is generalizing z with
    | nil => exact ⟨le_rfl, fun i hi => (List.not_mem_nil hi).elim⟩
    | cons i is ih =>
      obtain ⟨hz,ht⟩ := ih (max z (f i))
      refine ⟨(le_max_left ..).trans hz, fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · exact (le_max_right ..).trans hz
      exact ht j hj
  have m := h (List.range (cells q)) 0
  exact ⟨m.1,fun i hi => m.2 i (List.mem_range.mpr hi)⟩

end Cells

section Participation
variable {H : Type} {R : ℕ}

/-- The same membership test that determines which pairs enter syncCost. -/
def listeners (w : World H R) (f : Fin R → ℕ → Option ℝ) (i : ℕ) : Finset (Fin R) :=
  univ.filter fun j => (w.playTime f j i).isSome

theorem mem_listeners (w : World H R) (f : Fin R → ℕ → Option ℝ) (i : ℕ) (j : Fin R) :
    j ∈ listeners w f i ↔ PlaysFrame (f j) i := by
  rw [listeners,mem_filter, and_iff_right (mem_univ _)]
  exact playTime_isSome_iff _ _ _

theorem syncShare_mem (A : Finset (Fin R)) : (syncShare R A.card : ℝ) ∈ Set.Icc (0:ℝ) 1 := by
  have h : A.card ≤ R := by simpa only [Fintype.card_fin] using card_le_univ A
  unfold syncShare
  split
  · exact ⟨le_rfl,zero_le_one⟩
  next hk =>
    rw [max_eq_right (show 1 ≤ R by omega)]
    change (A.card:ℝ) / R ∈ Set.Icc (0:ℝ) 1
    have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr (by omega)
    exact ⟨by positivity, (div_le_one hr).mpr (by exact_mod_cast h)⟩

private def both (A : Finset (Fin R)) (d : Fin R → ℝ) (i j : Fin R) : ℝ :=
  if i ∈ A then if j ∈ A then (d i - d j)^2 else 0 else 0

private theorem pairs_le (A : Finset (Fin R)) (d : Fin R → ℝ) :
    ∑ p ∈ univ.filter (fun p : Fin R × Fin R => p.1 < p.2), both A d p.1 p.2 ≤
      (A.card:ℝ) * ∑ i ∈ A, (d i)^2 := by
  have h := two_mul_sum_pairs (both A d) (by
    intro i j
    unfold both
    split_ifs <;> ring) (by
    intro i
    simp only [both,sub_self,zero_pow (by decide : 2 ≠ 0),ite_self])
  have hs : (∑ i, ∑ j, both A d i j) = ∑ i ∈ A, ∑ j ∈ A, (d i - d j)^2 := by
    simp only [both, ← ite_sum_zero, sum_ite_mem, univ_inter]
  have he : (∑ i ∈ A, ∑ j ∈ A, (d i - d j)^2) =
      2 * ((A.card:ℝ) * ∑ i ∈ A, (d i)^2) - 2 * (∑ i ∈ A, d i)^2 := by
    have hx (i j : Fin R) : (d i - d j)^2 = d i^2 + d j^2 - 2 * d i * d j := by ring
    simp_rw [hx,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_mul]
    rw [← mul_sum]
    ring
  rw [hs,he] at h
  linarith only [h,sq_nonneg (∑ i ∈ A, d i)]

/-- The error measured from the common center is scaled by √(k/R)
for k ≥ 2. Solo playback incurs no synchronization cost. -/
theorem sync_le_shared (w : World H R) (f : Fin R → ℕ → Option ℝ) (i : ℕ) (hR : 0 < R)
    (center : ℝ) (e : Fin R → ℝ)
    (hd : ∀ j t, w.playTime f j i = some t →
      Real.sqrt (syncShare R (listeners w f i).card) * |t-center| ≤ e j) :
    w.syncCost f i ≤ ENNReal.ofReal (ProbeBand.rms e ^ 2) := by
  let A := listeners w f i
  let d := fun j => (w.playTime f j i).getD center - center
  let pairs := univ.filter (fun v : Fin R × Fin R => v.1 < v.2)
  have he (j k : Fin R) : w.pairCost f j k i = ENNReal.ofReal (both A d j k) := by
    simp only [World.pairCost,both,A,listeners,mem_filter,mem_univ,true_and,d]
    cases w.playTime f j i <;> cases w.playTime f k i <;> simp
  unfold World.syncCost
  simp_rw [he]
  have hn (v : Fin R × Fin R) (_ : v ∈ pairs) : 0 ≤ both A d v.1 v.2 :=
    ite_nonneg (ite_nonneg (sq_nonneg _) le_rfl) le_rfl
  rw [← ENNReal.ofReal_sum_of_nonneg hn]
  by_cases hk : A.card < 2
  · have h₀ (v : Fin R × Fin R) (hv : v ∈ pairs) : both A d v.1 v.2 = 0 := by
      unfold both
      split_ifs with hi hj
      · exact False.elim ((ne_of_lt (mem_filter.mp hv).2)
          (card_le_one.mp (by omega : A.card ≤ 1) _ hi _ hj))
      all_goals rfl
    rw [sum_eq_zero h₀, ENNReal.ofReal_zero,mul_zero]
    exact zero_le
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
  have ha : (syncShare R A.card : ℝ) = (A.card:ℝ)/R := by
    rw [syncShare,ite_eq_right hk,max_eq_right hR]
    rfl
  have hs : (A.card:ℝ) / R * (∑ j ∈ A, d j^2) ≤ ∑ j, e j^2 := by
    rw [mul_sum]
    refine le_trans (sum_le_sum fun j hj => ?_)
      (sum_le_univ_sum_of_nonneg (s := A) (fun j => sq_nonneg (e j)))
    obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp (mem_filter.mp hj).2
    have hx := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (hd j t ht) 2
    rw [mul_pow,Real.sq_sqrt (syncShare_mem A).1,ha,sq_abs] at hx
    simpa only [d, ht, Option.getD_some] using hx
  have hu := (pairs_le A d).trans (le_trans
    (le_of_eq (show (A.card:ℝ) * _ = (R:ℝ) * ((A.card:ℝ)/R * ∑ j ∈ A, d j^2) by field_simp))
    (mul_le_mul_of_nonneg_left hs hr.le))
  refine le_trans (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hu) zero_le) ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hr.le,
    ← ENNReal.ofReal_inv_of_pos (pow_pos hr 2), ← ENNReal.ofReal_mul (by positivity),ProbeBand.rms_sq]
  exact le_of_eq (congrArg ENNReal.ofReal (by field_simp))

end Participation

variable {H : Type} {R : ℕ} [DecidableEq H]
  [pop : WorldPrior ℝ] [support : TimingSupport pop]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (p : UnifiedSpace H R) (r : Fin R)

local notation "W" => unifiedWorld dep p
local notation "S" => unifiedTightSolution dep la c kn
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "rs" => Clock.read (World.clock (W) dep.sender)
local notation "rh" => Clock.read (World.clock (W) (dep.host r))
local notation "B" => DerivedParams.syncBudget tp
local notation "F" => DerivedParams.fenceAge tp
local notation "s" => DerivedParams.syncSlopeCap tp
local notation "A" => tightSyncAgeCap dep la c r kn
local notation "Q" => clockTerms cfg tp r
local notation "Endpoint" => PlayedEndpoint (S) (W) la r

variable (kn) in
/-- The same four timestamps and validity tests as the sender update. -/
def observed (x : ℝ × ℝ) : Prop :=
  ∃ k t u v y z, ValidPongAt dep la c kn p la (dep.host r) k t u v y z ∧
    x.1 = rs t ∧ x.2 = (rh v - rs u) + (rs z - rh y)

variable (kn) in
def short (d lo : ℝ) : Prop :=
  ∃ x, observed dep la c kn p r x ∧ lo ≤ x.1 ∧ x.1 < lo + step tp ∧
    x.2 / 2 + s * F ≤ d

variable (kn) in
/-- An exchange strictly inside a probe interval, as required by the
edge updater even at a rotation or a handover. -/
def timely (d lo : ℝ) (width : ℝ := probeWindow tp) : Prop :=
  ∃ x, observed dep la c kn p r x ∧ lo < x.1 ∧ x.1 < lo + width ∧
    x.2 / 2 + s * F ≤ d

variable (kn) in
def timelyThroughout (ref d : ℝ) : Prop :=
  ∀ a, ref - span tp ≤ a → a + probeWindow tp ≤ ref → timely dep la c kn p r d a

include hk in
/-- A half-open replay cell fits strictly inside every open probe interval,
including when the left endpoint is exactly on the replay grid. -/
theorem timely_of_cells {ref d : ℝ}
    (hs : ∀ i < cells tp, short dep la c kn p r d (left tp ref i)) :
    timelyThroughout dep la c kn p r ref d := by
  intro a ha hb
  obtain ⟨i,hi,hl,hu⟩ := interior tp hk.syncWin_pos ha le_rfl hb
  obtain ⟨x,hx,h₁,h₂,h₃⟩ := hs i hi
  exact ⟨x,hx,hl.trans_le h₁,h₂.trans_le hu,h₃⟩

variable (kn) in
def supports (ref d : ℝ) : Prop :=
  0 ≤ d ∧ (B ≤ d ∨ timelyThroughout dep la c kn p r ref d ∨
    ((∃ x, observed dep la c kn p r x ∧ x.1 < ref - F - kn.syncWin) ∧
      ∃ w : ℝ, let width := playbackWindow tp w
        ∀ l, ref - F - (1/2 * kn.syncWin + width) ≤ l → l + width ≤ ref →
          timely dep la c kn p r d l width))

variable (kn) in
/-- The best price supported by the entire trace. Any subset of the
observed valid pongs gives an upper bound, including a finite replay. -/
def price (ref : ℝ) : ℝ := sInf {d | supports dep la c kn p r ref d}

private theorem price_nonneg (ref : ℝ) : 0 ≤ price dep la c kn p r ref :=
  Real.sInf_nonneg (fun _ h => h.1)

theorem price_le {ref d : ℝ} (h : supports dep la c kn p r ref d) :
    price dep la c kn p r ref ≤ d :=
  csInf_le ⟨0, fun _ hu => hu.1⟩ h

include hk in
private theorem price_cap (ref : ℝ) : price dep la c kn p r ref ≤ B :=
  price_le dep la c p r ⟨(tightParams_syncBudget_pos dep la c hk).le,Or.inl le_rfl⟩

include hk in
/-- No completeness requirement on the finite log. Reordering, lost
probes and cutting the replay short cannot invalidate this direction. -/
theorem price_le_allowance (ref : ℝ) (xs : List (ℝ × ℝ))
    (hv : ∀ x ∈ xs, observed dep la c kn p r x) :
    price dep la c kn p r ref ≤ allowance tp ref xs := by
  obtain ⟨hn,hm⟩ := max_bounds tp ref xs
  refine price_le dep la c p r ⟨hn, or_iff_not_imp_left.mpr fun h =>
    Or.inl (timely_of_cells dep la c hk p r (fun i hi => ?_))⟩
  obtain ⟨x,hx,hl,hr,hu⟩ := winning (hm i hi) (lt_of_not_ge h)
  exact ⟨x,hv x hx,hl,hr,hu⟩

/-- A strict price below the cap supplies a real valid exchange
in every cell, even if the replay log contains only some probes. -/
theorem short_of_allowance (ref : ℝ) (xs : List (ℝ × ℝ))
    (hv : ∀ x ∈ xs, observed dep la c kn p r x)
    (hd : allowance tp ref xs < B) :
    ∀ i < cells tp, short dep la c kn p r (allowance tp ref xs) (left tp ref i) := by
  intro i hi
  obtain ⟨x,hx,hl,hr,hu⟩ := winning ((max_bounds tp ref xs).2 i hi) hd
  exact ⟨x,hv x hx,hl,hr,hu⟩

theorem witness {ref start a b d : ℝ} (ha : start ≤ a)
    (hq : a + probeWindow tp ≤ b) (hb : b ≤ ref)
    (hd : ∀ l, start ≤ l → l + probeWindow tp ≤ ref → timely dep la c kn p r d l) :
    ∃ k t u v y z, ValidPongAt dep la c kn p la (dep.host r) k t u v y z ∧
      a < rs t ∧ rs t < b ∧ ((rh v - rs u) + (rs z - rh y)) / 2 + s * F ≤ d := by
  obtain ⟨x,⟨k,t,u,v,y,z,hv,hx,hr⟩,h₁,h₂,h₃⟩ := hd a ha (hq.trans hb)
  rw [hx] at h₁ h₂
  rw [hr] at h₃
  exact ⟨k,t,u,v,y,z,hv,h₁,h₂.trans_le hq,h₃⟩

include hk in
/-- Prior to admission, cover the minimum RTT actually used by the
sender. An offset bound alone would only control the sum of directional
minima, which can come from two different exchanges. -/
theorem edgeRadius_le_of_timely {ref start d : ℝ} {e : AlgEdgeEst ℝ}
    (he : EdgeWinCov dep la c kn p la (dep.host r) e) (ht : e.refTime ≤ ref)
    (ha : ref - e.refTime ≤ F) (hd : d ≤ B) (hf : floorPrice tp ≤ B)
    (hw : start ≤ e.refTime - replyLookback tp)
    (hold : ∃ x, observed dep la c kn p r x ∧ x.1 < e.refTime - kn.syncWin)
    (hs : ∀ l, start ≤ l → l + probeWindow tp ≤ ref → timely dep la c kn p r d l) :
    edgeRadius tp e ref ≤ B := by
  obtain ⟨_,_,_,_,_,_,h⟩ := he
  rcases h with ⟨a,hl,hu,h⟩ | h
  · let right := a + 1/2 * kn.syncWin
    have hq : a ≤ right - probeWindow tp :=
      le_sub_iff_add_le.mpr (add_le_add le_rfl (probeWindow_le_half tp hk.syncWin_pos))
    have hb : start ≤ right - probeWindow tp := by
      change start ≤ e.refTime - (1/2 * kn.syncWin + probeWindow tp) at hw
      unfold right
      linarith only [hw,hl]
    obtain ⟨k,t,u,v,y,z,hp,h₁,h₂,hprice⟩ :=
      witness dep la c p r hb (sub_add_cancel ..).le (hu.trans ht) hs
    have h₁' := hq.trans_lt h₁
    have hm := (h k k t u v y z t u v y z hp hp h₁' h₂ h₁' h₂).2
    have hcap := tightParams_syncSlopeCap_nonneg dep la c hk
    have hmove : |clampSymK s e.slope * (ref-e.refTime)| ≤ s * F := by
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht)]
      exact mul_le_mul (clampSymK_abs_le hcap _) ha (sub_nonneg.mpr ht) hcap
    change ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) * e.minRtt + |clampSymK s e.slope * (ref-e.refTime)| ≤ B
    change kn.rttFloor / (1+1) + s * F ≤ B at hf
    norm_num at hf hmove ⊢
    rcases le_max_iff.mp hm with hm | hm
    · linarith only [hm,hmove,hf]
    · linarith only [hm,hmove,hprice,hd]
  obtain ⟨x,⟨k,t,u,v,y,z,hv,hx,_⟩,hl⟩ := hold
  rw [hx] at hl
  exact (hl.not_ge (h k t u v y z hv)).elim

local notation "rate" => hostPairClockRate dep p (dep.host r)
local notation "extra" => rate * ((3 / 2) * kn.syncWin + F) + (3 / 2) * s * kn.syncWin

include hk in
/-- Every ready estimate covers both directional minima on a full
half-window. A timely exchange in it controls their sum. -/
theorem offset_le (info : AlgSyncInfo R ℝ) (h : SyncInfoWinCov dep la c kn p la (dep.host r) info)
    (hr : info.ready = true) {t : ℝ} (ht : rs t = info.refTime) :
    |(rh t - rs t) - info.off| ≤ price dep la c kn p r info.refTime -
      propagationCredit dep p (dep.host r) + (extra) := by
  obtain ⟨_,_,ti,te,hi,he,ha,x,hx,hoff,hcase⟩ := h hr
  have ht' : ti = t := ((W).clock dep.sender).strictMono.injective (hi.trans ht.symm)
  subst ti
  have aux : info.refTime - span tp ≤ rs te - 3/2 * kn.syncWin := by
    rw [span_eq,← ht]
    change rs t - (3/2 * kn.syncWin + F) ≤ _
    linarith only [ha]
  have he' := he.trans_eq ht
  rw [← sub_le_iff_le_add, le_sub_iff_add_le]
  refine le_csInf ⟨B,(tightParams_syncBudget_pos dep la c hk).le,Or.inl le_rfl⟩ ?_
  intro d hd
  suffices hmin : min B (x / 2 + s * F) ≤ d by
    linarith only [hoff,hmin]
  rcases hd.2 with hd | hd
  · exact (min_le_left ..).trans hd
  obtain ⟨a,hlo,hold,hhi,h⟩ := hcase
  let right := a + 1/2 * kn.syncWin
  have inside {w : ℝ} (hw : w ≤ 1/2 * kn.syncWin) : a ≤ right - w :=
    le_sub_iff_add_le.mpr (add_le_add le_rfl hw)
  have ends (w : ℝ) : right - w + w ≤ info.refTime :=
    (sub_add_cancel ..).le.trans (hhi.trans he')
  obtain ⟨w,hw,ht'⟩ : ∃ w, a ≤ right - w ∧ timely dep la c kn p r d (right - w) w := by
    rcases hd with hd | ⟨⟨x,⟨k,tm,u,v,y,z,hv,heq,_⟩,hx⟩,width,hd⟩
    · have hw := inside (probeWindow_le_half tp hk.syncWin_pos)
      exact ⟨_,hw,hd _ ((aux.trans hlo).trans hw) (ends _)⟩
    rw [heq,← ht] at hx
    have hl := hold ⟨k,tm,u,v,y,z,hv,by linarith only [hx,ha]⟩
    refine ⟨_,inside (playbackWindow_le_half tp hk.syncWin_pos width),hd _ ?_ (ends _)⟩
    dsimp only [right]
    linarith only [hl,ha,ht]
  obtain ⟨x',⟨k,tm,u,v,y,z,hp,heq,heq'⟩,hl,hu,hb⟩ := ht'
  rw [heq] at hl hu
  rw [sub_add_cancel] at hu
  rw [heq'] at hb
  have hq := h k k tm u v y z tm u v y z hp hp (hw.trans_lt hl) hu (hw.trans_lt hl) hu
  exact (min_le_right ..).trans (by linarith only [hq,hb])

local notation "stateAt" m:max => tightHostStateAt dep la c kn (W) la (dep.host r) m

include hk in
theorem ready {n : ℕ} (a : Endpoint n) (hr : dep.host r ≠ dep.sender) :
    SyncedOutEstimate dep la c kn p r a.b a.m a.k ∧
    ((W).speaker r).asked a.b < ((W).speaker r).out a.k := by
  obtain ⟨b,m,he,hb,hn,hfresh,_,_,_,_,hfen,_⟩ :=
    unifiedTightSolution_plays_guard dep la c kn (w := W) rfl r a.played
  have hbeq : b = a.b := le_antisymm (block_le hb a.inBlock le_rfl) (block_le a.inBlock hb le_rfl)
  subst hbeq
  have hmeq : m = a.m := asked_step_eq (S) (W) la hn he a.next a.requested
  subst hmeq
  have ht : ((W).speaker r).asked a.b < ((W).speaker r).out a.k :=
    ((S).toUncoded la).asked_lt_out_of_plays (W) la a.inBlock (by
      rw [CodedSolution.toUncoded_plays_eq]
      exact a.played)
  obtain ⟨t₁,t₃,t₄,info,hp,hs,ht₄,ha,_,hf⟩ := hfen hr
  exact ⟨unifiedTightSolution_fenced_syncedOut_err_det dep la c hk p r hr a.inBlock a.next ht
    hfresh ⟨t₁,t₃,t₄,info,hp,hs,ht₄,ha,hf⟩, ht⟩

omit pop support in
theorem remote_radius (hr : dep.host r ≠ dep.sender) (d : ℝ) :
    radius cfg tp r d = d / (1 - s) + (Q).slope := by
  unfold radius
  rw [ite_eq_right (show (cfg).host r ≠ (cfg).sender from hr)]
  rfl

omit pop support in
theorem radius_mono : Monotone (radius cfg tp r) := by
  intro x y h
  by_cases hr : dep.host r = dep.sender
  · simp only [radius, ite_eq_left (show (cfg).host r = (cfg).sender from hr)]
    exact le_rfl
  rw [remote_radius dep la c r hr, remote_radius dep la c r hr]
  exact add_le_add_left (div_le_div_of_nonneg_right h (clockSlope_den_pos dep la c kn).le) _

omit pop support in
include hk in
theorem radius_nonneg {d : ℝ} (hd : 0 ≤ d) : 0 ≤ radius cfg tp r d := by
  by_cases hr : dep.host r = dep.sender
  · unfold radius
    rw [ite_eq_left (show (cfg).host r = (cfg).sender from hr)]
    exact le_rfl
  rw [remote_radius dep la c r hr, clockTerms_remote dep la c r kn hr]
  have hden := clockSlope_den_pos dep la c kn
  have hcap := tightParams_syncSlopeCap_nonneg dep la c hk
  have hf := tightParams_fenceAge_pos dep la c hk
  have hrt := tightParams_pongRttCap_pos dep la c hk
  have hw := hk.syncWin_pos
  have hage : 0 ≤ A := by
    unfold tightSyncAgeCap
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le
      (add_nonneg (add_nonneg (add_nonneg (dep.speakerLead_pos r).le
        (div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le)) hf.le) hrt.le)) hf.le
  dsimp only
  exact add_nonneg (div_nonneg hd hden.le) (div_nonneg (mul_nonneg hcap
    (add_nonneg (by positivity) hage)) hden.le)

/-- Use the sender reference actually accepted by the receiver at this request. -/
def endpoint {n : ℕ} (a : Endpoint n) : ℝ :=
  radius cfg tp r ((stateAt a.m).sync.elim B fun info => price dep la c kn p r info.refTime)

include hk in
private theorem endpoint_mem {n : ℕ} (a : Endpoint n) :
    endpoint dep la c p r a ∈ Set.Icc 0 (radius cfg tp r B) := by
  unfold endpoint
  cases (stateAt a.m).sync with
  | none => exact ⟨radius_nonneg dep la c hk r (tightParams_syncBudget_pos dep la c hk).le,le_rfl⟩
  | some info =>
    exact ⟨radius_nonneg dep la c hk r (price_nonneg dep la c p r info.refTime),
      radius_mono dep la c r (price_cap dep la c hk p r info.refTime)⟩

include hk in
theorem endpoint_clock {n : ℕ} (a : Endpoint n) :
    endpointClockError dep la c kn r p n a ≤ endpoint dep la c p r a -
      propagationCredit dep p (dep.host r) + (Q).driftArm * rate + (Q).readFactor * speakerOutDevErrFrame dep la c kn r p n := by
  by_cases hr : dep.host r = dep.sender
  · refine (endpointClockError_le dep la c r hk p n a).2.trans
      (add_le_add (add_le_add ?_ le_rfl) le_rfl)
    apply sub_le_sub_right
    unfold endpoint radius clockTerms
    rw [ite_eq_left (show (cfg).host r = (cfg).sender from hr),
      ite_eq_left (show (cfg).host r = (cfg).sender from hr)]
    exact zero_add (0 : ℝ) |>.le
  obtain ⟨h,ht⟩ := ready dep la c hk p r a hr
  obtain ⟨v,dev,sl,off,_,hv,he,hd,_,hsl,_,_,_,_,⟨info,ti,hsy,hready,hti,_,hoff⟩,_⟩ := h
  have hc := (tightSyncWinInv_run dep la c hk p la a.m).remote_sync_cov _ info hr hsy
  have ho := offset_le dep la c hk p r info hc hready hti
  rw [← hoff] at ho
  have herr : |dev| ≤ speakerOutDevErrFrame dep la c kn r p n := by
    rw [hd,mul_one_div, stepAskedOrig1_eq_outOriginExact dep la c kn p r a.next]
    exact abs_outOrigin_sub_out_le_speakerOutDevErrFrame dep la c hk p r a.covers a.minimal
      a.pair a.inBlock ht
  have hden := clockSlope_den_pos dep la c kn
  have hconv := clockConversion_error hv hden he
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left herr (clockTerms_nonneg dep la c r hk).2.2))
  refine le_trans ?_ (le_trans hconv ?_)
  · unfold endpointClockError
    dsimp only
    rw [hd,mul_one_div]
    exact le_of_eq (congrArg abs (by ring))
  unfold endpoint
  rw [hsy, Option.elim_some, remote_radius dep la c r hr, clockTerms_remote dep la c r kn hr]
  dsimp only
  let C := propagationCredit dep p (dep.host r)
  have hc : C ≤ C / (1 - s) := (le_div_iff₀ hden).mpr
    (mul_le_of_le_one_right (propagationCredit_nonneg ..)
      (sub_le_self _ (tightParams_syncSlopeCap_nonneg dep la c hk)))
  refine le_trans ?_ (add_le_add (add_le_add (sub_le_sub_left hc _) le_rfl) le_rfl)
  simp only [div_mul_eq_mul_div, ← add_div, ← sub_div]
  apply div_le_div_of_nonneg_right _ hden.le
  unfold C
  linarith only [ho,hsl]


variable (kn) in
/-- The probe radius before removing common propagation. -/
def rawWidth (n : ℕ) : ℝ := sSup (Set.range (endpoint dep la c (kn := kn) p r (n := n)))

include hk in
theorem rawWidth_mem (n : ℕ) : rawWidth dep la c kn p r n ∈ Set.Icc 0 (radius cfg tp r B) := by
  refine ⟨Real.sSup_nonneg ?_, Real.sSup_le ?_
    (radius_nonneg dep la c hk r (tightParams_syncBudget_pos dep la c hk).le)⟩
  · rintro x ⟨a,rfl⟩
    exact (endpoint_mem dep la c hk p r a).1
  · rintro x ⟨a,rfl⟩
    exact (endpoint_mem dep la c hk p r a).2

variable (kn) in
/-- Choose the tighter clock bound on the same speaker and frame,
before taking either the mean over speakers or the time average. -/
def width (n : ℕ) : ℝ :=
  min (max 0 (rawWidth dep la c kn p r n - propagationCredit dep p (dep.host r)))
    (ProbeBand.directedWidth dep la c kn p r n)

include hk in
theorem width_le_raw (n : ℕ) :
    width dep la c kn p r n ≤ rawWidth dep la c kn p r n :=
  (min_le_left ..).trans (max_le (rawWidth_mem dep la c hk p r n).1
    (sub_le_self _ (propagationCredit_nonneg ..)))

include hk in
theorem width_mem (n : ℕ) : width dep la c kn p r n ∈ Set.Icc 0 (radius cfg tp r B) :=
  ⟨le_min (le_max_left ..) (ProbeBand.directedWidth_nonneg dep la c hk p r n),
    (width_le_raw dep la c hk p r n).trans (rawWidth_mem dep la c hk p r n).2⟩

include hk in
private theorem receiver_error {n : ℕ} (a : Endpoint n) :
    endpointClockError dep la c kn r p n a + endpointTimestampError dep la c kn r p n a ≤
      ProbeBand.directedWidth dep la c kn p r n + timingEnvelope dep la c kn r 1 (fun _ => 0) p n := by
  have ht : ((W).speaker r).asked a.b < ((W).speaker r).out a.k :=
    ((S).toUncoded la).asked_lt_out_of_plays (W) la a.inBlock (by
      rw [CodedSolution.toUncoded_plays_eq]
      exact a.played)
  have hd := (abs_nonneg _).trans (abs_outOrigin_sub_out_le_speakerOutDevErrFrame
    dep la c hk p r a.covers a.minimal a.pair a.inBlock ht)
  obtain ⟨_,ha,hf⟩ := clockTerms_nonneg dep la c r hk
  refine add_le_add (ProbeBand.error_le_directedWidth dep la c hk p r a)
    ((endpointTimestampError_le dep la c r hk p n a).2.trans ?_)
  unfold timingEnvelope
  dsimp only
  rw [zero_add, one_mul, add_mul, one_mul]
  exact le_add_of_nonneg_of_le (mul_nonneg ha (hostPairClockRate_nonneg ..))
    (add_le_add le_rfl (le_add_of_nonneg_left (mul_nonneg hf hd)))

include hk in
theorem error_le_width {n : ℕ} (a : Endpoint n) :
    endpointClockError dep la c kn r p n a + endpointTimestampError dep la c kn r p n a ≤
      width dep la c kn p r n + timingEnvelope dep la c kn r 1 (fun _ => 0) p n := by
  rw [width, ← min_add_add_right]
  refine le_min ?_ (receiver_error dep la c hk p r a)
  have hu : endpoint dep la c p r a ≤ rawWidth dep la c kn p r n := by
    apply le_csSup _ (Set.mem_range_self a)
    exact ⟨radius cfg tp r B, by rintro x ⟨e,rfl⟩; exact (endpoint_mem dep la c hk p r e).2⟩
  have he := endpoint_clock dep la c hk p r a
  have ht := (endpointTimestampError_le dep la c r hk p n a).2
  unfold timingEnvelope
  dsimp only
  have hw : rawWidth dep la c kn p r n - propagationCredit dep p (dep.host r) ≤
      max 0 (rawWidth dep la c kn p r n - propagationCredit dep p (dep.host r)) := le_max_right ..
  linarith only [hu,he,ht,hw]

section SharedFrames
variable (kn)

def active (n : ℕ) : Finset (Fin R) := listeners (W) ((S).plays (W) la) n

def factor (n : ℕ) : ℝ := Real.sqrt (syncShare R (active dep la c kn p n).card)

theorem factor_le_one (n : ℕ) : factor dep la c kn p n ≤ 1 :=
  Real.sqrt_le_one.mpr (syncShare_mem _).2

/-- Weight a clock radius only for the synchronization calculation.
The same frame retains its full latency and tracking charges. -/
def sharedWidth (n : ℕ) : ℝ := factor dep la c kn p n * width dep la c kn p r n

end SharedFrames

include hk in
theorem sharedWidth_mem (n : ℕ) :
    sharedWidth dep la c kn p r n ∈ Set.Icc 0 (width dep la c kn p r n) :=
  let hn := (width_mem dep la c hk p r n).1
  ⟨mul_nonneg (Real.sqrt_nonneg _) hn, mul_le_of_le_one_left hn (factor_le_one dep la c kn p n)⟩

variable (kn) in
def risk (n : ℕ) : ℝ :=
  ProbeBand.rms fun j => Real.exp maxClockLogRate * sharedWidth dep la c kn p j n

variable (kn) in
def moment : ℝ≥0∞ := ProbeBand.widthMoment dep (sharedWidth dep la c kn)

include hk in
theorem risk_bound : FrameBound dep (risk dep la c kn) (Real.sqrt (moment dep la c kn).toReal) :=
  ProbeBand.rms_bound dep (w := sharedWidth dep la c kn) (ceiling := fun j => radius cfg tp j B)
    (fun ω j n => ⟨(sharedWidth_mem dep la c hk ω j n).1,
      (sharedWidth_mem dep la c hk ω j n).2.trans (width_mem dep la c hk ω j n).2⟩)

section FrameWindow
local notation "E" => Real.exp maxClockLogRate
local notation "lag" => tightSpeakerHardLatencyCap dep r kn

include hk in
theorem span_of_cover {n : ℕ} (a : Endpoint n) :
    let t := ((W).speaker r).out a.k
    rs ((W).source.capture n) - E * (E / dep.rate) ≤ rs t ∧ rs t ≤ rs ((W).source.capture n) + E * lag := by
  intro t
  let k := a.first
  let f := ((W).speaker r).out
  obtain ⟨x,y,hx,hy,_,_,hxn,hny⟩ := a.covers
  have hmono : f k ≤ f (k+1) := ((W).speaker r).out_strictMono.monotone (Nat.le_succ k)
  have he : t = f k ∨ t = f (k+1) := a.pair.imp (congrArg f) (congrArg f)
  have hl : f k ≤ t := he.elim (fun h => h.ge) (fun h => hmono.trans h.ge)
  have hu : t ≤ f (k+1) := he.elim (fun h => h.le.trans hmono) (fun h => h.le)
  have hd : f (k+1) - f k ≤ E / dep.rate := by
    have hs := (unifiedWorld_out_sub_bounds dep p r (Nat.le_succ k)).2
    have h1 : (((k + 1 : ℕ) : ℝ) - (k : ℝ)) / dep.rate = 1 / dep.rate := by push_cast; ring
    rw [h1, mul_one_div] at hs
    exact hs
  constructor
  · obtain ⟨_,hy'⟩ := codedSolution_plays_capture_lt_out (S) (W) la r (k+1) hy
    have hn : n ≤ ⌊y⌋.toNat := by
      have hfl : (n : ℤ) ≤ ⌊y⌋ := Int.le_floor.mpr (by exact_mod_cast hny)
      omega
    have hc : (W).source.capture n ≤ f (k+1) := (((W).source.capture_strictMono.monotone hn).trans hy'.le)
    exact sub_le_comm.mp (unifiedWorld_clock_sub_le_of_time_le dep p dep.sender
      (div_nonneg (Real.exp_pos _).le dep.rate_pos.le) (by linarith only [hc,hl,hd]))
  · have hx' : f k - (W).source.capture n ≤ lag - E / dep.rate :=
      unifiedTightSolution_played_sample_lag_le dep la c hk p r hx hxn
    exact sub_le_iff_le_add'.mp (unifiedWorld_clock_sub_le_of_time_le dep p dep.sender
      (tightSpeakerHardLatencyCap_pos dep r hk).le (by linarith only [hx',hu,hd]))


/-- Each test selects a time interval on the sender clock. A playback
deadline limits the part after capture. A header deadline also limits
the part before capture through the sender's choice of active probes. -/
inductive ProbeHistory
  | admission
  | playback (limit width : ℝ)
  | handover (τ : ℝ)

inductive ProbeUse
  | timing
  | bounded (history : ProbeHistory)

/-- The longer observation interval is available only when pricing
playback. Admission still needs a fresh header inside the fence. -/
def ProbeUse.interval (q : DerivedParams ℝ) : ProbeUse → ℝ
  | .bounded (.playback _ width) => playbackWindow q width
  | _ => probeWindow q

omit pop support in
theorem ProbeUse.interval_ge (q : DerivedParams ℝ) (purpose : ProbeUse) :
    probeWindow q ≤ purpose.interval q := by
  cases purpose with
  | timing => exact le_rfl
  | bounded h =>
    cases h with
    | admission | handover => exact le_rfl
    | playback => exact le_max_left ..

abbrev ProbeUse.admission := ProbeUse.bounded .admission
abbrev ProbeUse.handover (τ : ℝ) := ProbeUse.bounded (.handover τ)

variable (kn) in
def searchLeft (purpose : ProbeUse) (now : ℝ) : ℝ :=
  let lo := now - E * (E / dep.rate) - A - span tp
  match purpose with
  | .timing => lo
  | .bounded (.handover _) => max (max lo (now - span tp)) (now - headerLookback tp)
  | .bounded _ => max lo (now - span tp)

variable (kn) in
def searchRight (purpose : ProbeUse) (now : ℝ) : ℝ :=
  let hi := now + E * lag + A
  match purpose with
  | .timing => hi
  | .bounded .admission => min hi (now + kn.syncWin)
  | .bounded (.playback limit _) => min hi (now + min kn.syncWin limit)
  | .bounded (.handover τ) => min hi (now + headerAhead cfg tp τ)

variable (kn) in
omit pop support in
/-- One capture-relative lattice covers all uses. -/
theorem search_contains (purpose : ProbeUse) (now : ℝ) :
    now - E * (E / dep.rate) - A - span tp ≤ searchLeft dep la c kn r purpose now ∧
    searchRight dep la c kn r purpose now ≤ now + E * lag + A := by
  cases purpose with
  | timing => exact ⟨le_rfl,le_rfl⟩
  | bounded history =>
    cases history with
    | admission | playback => exact ⟨le_max_left ..,min_le_left ..⟩
    | handover => exact ⟨le_max_of_le_left (le_max_left ..),min_le_left ..⟩

variable (kn) in
omit pop support in
theorem handover_subset (τ now : ℝ) :
    searchLeft dep la c kn r .admission now ≤ searchLeft dep la c kn r (.handover τ) now ∧
    searchRight dep la c kn r (.handover τ) now ≤ searchRight dep la c kn r .admission now :=
  ⟨le_max_left ..,min_le_min le_rfl (add_le_add le_rfl (min_le_left ..))⟩

variable (kn) in
/-- Some open probe interval in the possible time window of this source
frame has no timely response. The event uses the sender's exchanges and
the capture time. It does not test which request or frame was played. -/
def TooSlow (purpose : ProbeUse) (d : ℝ) (n : ℕ) : Prop :=
  let now := rs ((W).source.capture n)
  ∃ l, searchLeft dep la c kn r purpose now ≤ l ∧
    l + purpose.interval tp ≤ searchRight dep la c kn r purpose now ∧
    ¬ timely dep la c kn p r d l (purpose.interval tp)

include hk in
/-- Selection of a favorable or unfavorable request by the controller
cannot increase the price beyond this bound on the probe history. -/
theorem rawWidth_of_probes (n : ℕ) {d : ℝ} (hd : 0 ≤ d)
    (hf : ¬ TooSlow dep la c kn p r .timing d n) :
    rawWidth dep la c kn p r n ≤ radius cfg tp r d := by
  refine Real.sSup_le ?_ (radius_nonneg dep la c hk r hd)
  rintro x ⟨a,rfl⟩
  by_cases hr : dep.host r = dep.sender
  · simp only [endpoint,radius,ite_eq_left (show (cfg).host r = (cfg).sender from hr)]
    exact le_rfl
  obtain ⟨h,_⟩ := ready dep la c hk p r a hr
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨info,t,hsy,_,hti,hage,_⟩,_⟩ := h
  rw [hti] at hage
  unfold endpoint
  rw [hsy,Option.elim_some]
  refine radius_mono dep la c r (price_le dep la c p r ⟨hd,Or.inr (Or.inl fun l hl hu => ?_)⟩)
  obtain ⟨he,he'⟩ := span_of_cover dep la c hk p r a
  by_contra hn
  refine hf ⟨l,?_,?_,hn⟩
  · simp only [searchLeft]
    linarith only [hl,he,(abs_le.mp hage).2]
  · simp only [searchRight,ProbeUse.interval]
    linarith only [hu,he',(abs_le.mp hage).1]

include hk in
theorem width_of_probes (n : ℕ) {d : ℝ} (hd : 0 ≤ d)
    (hf : ¬ TooSlow dep la c kn p r .timing d n) :
    width dep la c kn p r n ≤ radius cfg tp r d :=
  (width_le_raw dep la c hk p r n).trans (rawWidth_of_probes dep la c hk p r n hd hf)

local notation "priceSq" j:max x:max => (E * radius cfg tp j x)^2

variable (kn) in
/-- Increment over the ordinary synchronization price, per unit
of captured audio. The increase is zero for a local speaker. -/
def excess (d : Fin R → ℝ) (n : ℕ) : ℝ :=
  (R : ℝ)⁻¹ * ∑ j, if TooSlow dep la c kn p j .timing (d j) n
    then max 0 (priceSq j B - priceSq j (d j)) else 0

variable (kn) in
def shortfall (d : Fin R → ℝ) : ℝ≥0∞ :=
  longRun fun T => ∫⁻ ω, (unifiedWorld dep ω).accruedFrames
    (fun n => ENNReal.ofReal (excess dep la c kn ω d n)) T ∂unifiedMeasure

variable (kn) in
def ordinary (d : Fin R → ℝ) : ℝ :=
  (ProbeBand.rms fun j => E * radius cfg tp j (d j))^2

/-- Even if every probe interval fails, the excess can charge at most the
squared admission radius, independent of the chosen threshold. -/
theorem excess_le (d : Fin R → ℝ) (n : ℕ) :
    excess dep la c kn p d n ≤ ordinary dep la c kn (fun _ => B) := by
  unfold excess ordinary
  rw [ProbeBand.rms_sq]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by positivity)
  split
  · exact max_le (sq_nonneg _) (sub_le_self _ (sq_nonneg _))
  · exact sq_nonneg _

include hk in
theorem energy_le (d : Fin R → ℝ) (hd : ∀ j, 0 ≤ d j) (n : ℕ) :
    ENNReal.ofReal (risk dep la c kn p n ^ 2) ≤ ENNReal.ofReal (ordinary dep la c kn d) +
      ENNReal.ofReal (excess dep la c kn p d n) := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_add_le ..)
  unfold risk ordinary excess
  rw [ProbeBand.rms_sq, ProbeBand.rms_sq, ← mul_add, ← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by positivity)
  refine le_trans (pow_le_pow_left₀
    (mul_nonneg (Real.exp_pos _).le (sharedWidth_mem dep la c hk p j n).1)
    (mul_le_mul_of_nonneg_left (sharedWidth_mem dep la c hk p j n).2 (Real.exp_pos _).le) 2) ?_
  obtain ⟨hn,hc⟩ := width_mem dep la c hk p j n
  have h (x : ℝ) (hx : width dep la c kn p j n ≤ radius cfg tp j x) :
      (E * width dep la c kn p j n)^2 ≤ priceSq j x :=
    pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le hn)
      (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le) 2
  split
  · exact (h B hc).trans (sub_le_iff_le_add'.mp (le_max_right ..))
  · next hf =>
    rw [add_zero]
    exact h _ (width_of_probes dep la c hk p j n (hd j) hf)

end FrameWindow

section Replay
variable [Fintype H]

/-- Evaluate one recorded list at the actual request for this sample. -/
def replay (k : ℕ) (xs : List (ℝ × ℝ)) : ℝ :=
  let b := ((W).speaker r).blockOf k
  let m := requestStep dep la c hk p r b
  radius cfg tp r ((stateAt m).sync.elim B fun info => allowance tp info.refTime xs)

private theorem endpoint_le_replay {n : ℕ} (a : Endpoint n) (xs : List (ℝ × ℝ))
    (hx : ∀ x ∈ xs, observed dep la c kn p r x) :
    endpoint dep la c p r a ≤ replay dep la c hk p r a.k xs := by
  obtain ⟨hs,he⟩ := Classical.choose_spec
    (unifiedTightSolution_exists_asked_step dep la c hk p la r a.b)
  have hm : requestStep dep la c hk p r a.b = a.m :=
    asked_step_eq (S) (W) la hs he a.next a.requested
  have hb : ((W).speaker r).blockOf a.k = a.b :=
    le_antisymm (block_le (((W).speaker r).mem_blockOf a.k) a.inBlock le_rfl)
      (block_le a.inBlock (((W).speaker r).mem_blockOf a.k) le_rfl)
  unfold replay endpoint
  dsimp only
  rw [hb,hm]
  apply radius_mono dep la c r
  cases (stateAt a.m).sync with
  | none => exact le_rfl
  | some info => exact price_le_allowance dep la c hk p r info.refTime xs hx

/-- A finite log can omit observations. At a block boundary the two
endpoints can have different histories. Repeated covers earn no charge. -/
theorem covered_energy_le {n k : ℕ} (hc : Covers ((S).plays (W) la r) k n)
    (hm : ∀ j < k, ¬ Covers ((S).plays (W) la r) j n) (xs ys : List (ℝ × ℝ))
    (hx : ∀ x ∈ xs, observed dep la c kn p r x) (hy : ∀ x ∈ ys, observed dep la c kn p r x) :
    (Real.exp maxClockLogRate * width dep la c kn p r n)^2 ≤
      ProbeBand.energy (replay dep la c hk p r k xs) (replay dep la c hk p r (k+1) ys) := by
  obtain ⟨a,_⟩ := playedEndpoint_exists dep la c kn r p hc hm (.inl rfl)
  rw [ProbeBand.energy, maxClockLogRateK_eq, sq]
  apply mul_self_le_mul_self (mul_nonneg (Real.exp_pos _).le (width_mem dep la c hk p r n).1)
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine (width_le_raw dep la c hk p r n).trans ?_
  refine csSup_le (Set.range_nonempty_iff_nonempty.mpr ⟨a⟩) ?_
  rintro x ⟨e,rfl⟩
  have he : e.first = k := le_antisymm (le_of_not_gt fun h => e.minimal _ h hc)
    (le_of_not_gt fun h => hm _ h e.covers)
  rcases e.pair with h|h
  · refine (endpoint_le_replay dep la c hk p r e xs hx).trans ?_
    rw [h,he]
    exact le_max_left ..
  · refine (endpoint_le_replay dep la c hk p r e ys hy).trans ?_
    rw [h,he]
    exact le_max_right ..

omit [Fintype H] in
theorem uncovered_width {n : ℕ} (hm : ¬ PlaysFrame ((S).plays (W) la r) n) :
    width dep la c kn p r n = 0 := by
  have h : Set.range (endpoint dep la c (kn := kn) p r (n := n)) = ∅ := by
    exact Set.eq_empty_of_forall_notMem (by rintro x ⟨a,_⟩; exact hm ⟨a.first,a.covers⟩)
  rw [width, rawWidth, h, Real.sSup_empty, max_eq_left (sub_nonpos.mpr (propagationCredit_nonneg ..)),
    ProbeBand.uncovered_directedWidth dep la c p r hm, min_self]

end Replay
end Unisono.Solutions.Tight.Bellman.ProbeGrid
