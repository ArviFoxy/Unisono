-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Timing
public import Unisono.Spec.CostLimits
public import Unisono.Spec.Topologies

/-!
# A joint timing charge for each pair of receivers

The delay charged for desynchronization is also the delay charged for
latency and tracking. Each pair can maximize their combined cost at a
corner of the reported intervals. For a larger room different pairs
may choose incompatible corners. The sum remains an upper bound.

Project the actual delays onto those intervals only in the proof.
The projection errors are one signed vector across the whole room,
so the modal variance identity pays their device cost just once.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman.Readout

open Finset Unisono.Spec
open scoped ENNReal NNReal Classical
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open ProbeBand (rms rms_sq)

namespace PairPrice

variable (q : PairPrice ℝ) (t : ℝ)

/-- An absent listener pays neither individual timing cost. -/
def delayCost : Option ℝ → ℝ
  | none => 0
  | some x => max 0 x

def targetCost (goal : ℝ) : Option ℝ → ℝ
  | none => 0
  | some x => (x - goal)^2

def apart : Option ℝ → Option ℝ → ℝ
  | some x, some y => (x - y)^2
  | _, _ => 0

def value (x y : Option ℝ) : ℝ :=
  q.sync * apart x y + q.latency * (delayCost x + delayCost y) +
    q.tracking * (targetCost t x + targetCost t y)

/-- Missing and present costs must use the same coverage as the observations. -/
def fits : Option (ℝ × ℝ) → Option ℝ → Prop
  | none, none => True
  | some (l,h), some x => x ∈ Set.Icc l h
  | _, _ => False

structure Nonneg : Prop where
  sync : 0 ≤ q.sync
  latency : 0 ≤ q.latency
  tracking : 0 ≤ q.tracking

private theorem single_eq (x : ℝ) :
    q.single t x = q.latency * max 0 x + q.tracking * (x - t)^2 := by
  rw [sq]
  rfl

private theorem joint_eq (x y : ℝ) :
    q.joint t x y = q.sync * (x-y)^2 + (q.single t x + q.single t y) := by
  rw [sq]
  rfl

/-- A supporting line in one delay. Its slope chooses which endpoint
is at least as expensive as the candidate, including at zero latency. -/
private theorem endpoints (hp : q.Nonneg) {s : ℝ} (hs : 0 ≤ s) (y : ℝ) {l h x : ℝ}
    (hx : x ∈ Set.Icc l h) :
    let f := fun z => s * (z-y)^2 + q.single t z
    f x ≤ max (f l) (f h) := by
  intro f
  let slope : ℝ := if 0 ≤ x then 1 else 0
  let g := 2*s*(x-y) + slope*q.latency + 2*q.tracking*(x-t)
  have lower (z : ℝ) : f x + g * (z-x) ≤ f z := by
    have h : max 0 x + slope * (z-x) ≤ max 0 z := by
      unfold slope
      split
      · next hx => rw [max_eq_right hx,one_mul,add_sub_cancel]; exact le_max_right ..
      next hx => rw [max_eq_left (not_le.mp hx).le,zero_mul,add_zero]; exact le_max_left ..
    simp only [f, single_eq, g]
    linarith only [mul_le_mul_of_nonneg_left h hp.latency, mul_nonneg hs (sq_nonneg (z-x)),
      mul_nonneg hp.tracking (sq_nonneg (z-x))]
  rcases le_total 0 g with hg | hg
  · exact le_max_of_le_right ((le_add_of_nonneg_right
      (mul_nonneg hg (sub_nonneg.mpr hx.2))).trans (lower h))
  exact le_max_of_le_left ((le_add_of_nonneg_right
    (mul_nonneg_of_nonpos_of_nonpos hg (sub_nonpos.mpr hx.1))).trans (lower l))

private theorem single_le (hp : q.Nonneg) {l h x : ℝ} (hx : x ∈ Set.Icc l h) :
    q.single t x ≤ max (q.single t l) (q.single t h) := by
  simpa only [zero_mul,zero_add] using q.endpoints t hp (le_refl 0) 0 hx

private theorem joint_le (hp : q.Nonneg) {l h x : ℝ} (hx : x ∈ Set.Icc l h) (y : ℝ) :
    q.joint t x y ≤ max (q.joint t l y) (q.joint t h y) := by
  simp only [joint_eq, ← add_assoc, max_add_add_right]
  exact add_le_add_left (q.endpoints t hp hp.sync y hx) _

private theorem joint_le_right (hp : q.Nonneg) {l h x : ℝ} (hx : x ∈ Set.Icc l h) (y : ℝ) :
    q.joint t y x ≤ max (q.joint t y l) (q.joint t y h) := by
  have he (a : ℝ) : q.joint t y a = q.joint t a y := by
    rw [joint_eq,joint_eq,sub_sq_comm,add_comm (q.single t y)]
  simp_rw [he]
  exact q.joint_le t hp hx y

private theorem value_joint (x y : ℝ) :
    q.value t (some x) (some y) = q.joint t x y := by
  rw [joint_eq,single_eq,single_eq,value,apart,delayCost,delayCost,targetCost,targetCost]
  ring

theorem value_le (hp : q.Nonneg) {a b : Option (ℝ × ℝ)} {x y : Option ℝ}
    (hx : fits a x) (hy : fits b y) :
    q.value t x y ≤ q.worst t a b := by
  rcases a with _|⟨l,h⟩ <;> rcases x with _|x <;>
    rcases b with _|⟨m,k⟩ <;> rcases y with _|y <;> simp only [fits] at hx hy
  · simp only [worst,value,apart,delayCost,targetCost,mul_zero,add_zero]
    exact le_rfl
  · simp only [worst,value,apart,delayCost,targetCost,mul_zero,zero_add]
    rw [← single_eq]
    exact q.single_le t hp hy
  · simp only [worst,value,apart,delayCost,targetCost,mul_zero,zero_add,add_zero]
    rw [← single_eq]
    exact q.single_le t hp hx
  rw [value_joint,worst]
  exact (q.joint_le t hp hx y).trans
    (max_le_max (q.joint_le_right t hp hy l) (q.joint_le_right t hp hy h))

/-- The bound is attained for the two intervals taken in isolation.
This does not require endpoint independence in the world model. -/
theorem worst_isGreatest (hp : q.Nonneg) {l h m k : ℝ} (hl : l ≤ h) (hm : m ≤ k) :
    IsGreatest {z | ∃ x ∈ Set.Icc l h, ∃ y ∈ Set.Icc m k, q.joint t x y = z}
      (q.worst t (some (l,h)) (some (m,k))) := by
  constructor
  · change max (max (q.joint t l m) (q.joint t l k))
      (max (q.joint t h m) (q.joint t h k)) ∈ _
    have select (x : ℝ) : ∃ y ∈ Set.Icc m k, q.joint t x y =
        max (q.joint t x m) (q.joint t x k) := by
      rcases max_choice (q.joint t x m) (q.joint t x k) with he|he
      · exact ⟨m,⟨le_rfl,hm⟩,he.symm⟩
      exact ⟨k,⟨hm,le_rfl⟩,he.symm⟩
    rcases max_choice (max (q.joint t l m) (q.joint t l k))
        (max (q.joint t h m) (q.joint t h k)) with he|he
    · rw [he]
      exact ⟨l,⟨le_rfl,hl⟩,select l⟩
    rw [he]
    exact ⟨h,⟨hl,le_rfl⟩,select h⟩
  rintro z ⟨x,hx,y,hy,rfl⟩
  rw [← value_joint]
  exact q.value_le t hp hx hy

/-- Expand the actual summand of `Room.bound` for two listeners. The
signed request shifts change the predicted difference by their difference.
Moving to the maximizing delays introduces one further interaction.
All three objectives use the same maximizing delays. -/
theorem worst_decomposition (hp : q.Nonneg) (raw₁ raw₂ shifted₁ shifted₂ : ℝ × ℝ) :
    let left := delayRange raw₁ shifted₁
    let right := delayRange raw₂ shifted₂
    let forecast := raw₁.1 - raw₂.1
    let corrected := shifted₁.1 - shifted₂.1
    ∃ x ∈ Set.Icc left.1 left.2, ∃ y ∈ Set.Icc right.1 right.2,
      let p := pairParts corrected forecast
      let e := x - y - corrected
      q.worst t (some left) (some right) =
        q.sync * (p.1 + p.2.1 + p.2.2 + 2 * corrected * e + e^2) +
          (q.single t x + q.single t y) := by
  intro left right forecast corrected
  have hl : left.1 ≤ left.2 := le_max_left ..
  have hm : right.1 ≤ right.2 := le_max_left ..
  obtain ⟨x,hx,y,hy,he⟩ := (q.worst_isGreatest t hp hl hm).1
  refine ⟨x,hx,y,hy,?_⟩
  dsimp only
  change q.worst t (some (left.1,left.2)) (some (right.1,right.2)) = _
  rw [← he, joint_eq]
  congr 2
  change (x - y)^2 = forecast * forecast +
    (corrected - forecast) * (corrected - forecast) +
    (forecast * (corrected - forecast) + forecast * (corrected - forecast)) +
    2 * corrected * (x - y - corrected) + (x - y - corrected)^2
  ring

end PairPrice

namespace Room

open PairPrice

variable {R : ℕ} (c : Weights) {a b : ℝ}

local notation "edges" => univ.filter (fun v : Fin R × Fin R => Prod.fst v < Prod.snd v)
local notation "ys" => Fin R → Option ℝ
local notation "ws" => EvalWeights.ofWeights c

def sync (x : ys) :=
  ((R : ℝ)^2)⁻¹ * ∑ v ∈ edges, apart (x v.1) (x v.2)

def delay (x : ys) := (R : ℝ)⁻¹ * ∑ j, delayCost (x j)
def track (t : ℝ) (x : ys) := (R : ℝ)⁻¹ * ∑ j, targetCost t (x j)

private theorem sync_nn (x : ys) : 0 ≤ sync x := by
  refine mul_nonneg (by positivity) (sum_nonneg fun v _ => ?_)
  cases x v.1 <;> cases x v.2 <;> simp only [apart] <;> positivity

private theorem delay_nn (x : ys) : 0 ≤ delay x := by
  refine mul_nonneg (by positivity) (sum_nonneg fun j _ => ?_)
  cases x j with
  | none => exact le_rfl
  | some z => exact le_max_left 0 z

private theorem track_nn (t : ℝ) (x : ys) : 0 ≤ track t x := by
  refine mul_nonneg (by positivity) (sum_nonneg fun j _ => ?_)
  cases x j <;> simp only [targetCost] <;> positivity

/-- The separate worst corners may disagree between pairs. -/
def bound (a b t : ℝ) (ranges : Fin R → Option (ℝ × ℝ)) :=
  ∑ v ∈ edges, (pairPrice ws a b R).worst t (ranges v.1) (ranges v.2)

def charge (a b t : ℝ) (x : ys) :=
  (c.sync : ℝ) * (1 + 1/a) * sync x + (c.latency : ℝ) * delay x +
    (c.tracking : ℝ) * (1 + 1/b) * track t x

private theorem price_eq (hR : 2 ≤ R) :
    pairPrice ws a b R =
      ⟨((c.sync : ℝ) * (1+1/a)) / (R * (R : ℝ)),
        (c.latency : ℝ) / (R * ((R : ℝ)-1)),
        ((c.tracking : ℝ) * (1+1/b)) / (R * ((R : ℝ)-1))⟩ := by
  rw [pairPrice,max_eq_right (show 1 ≤ R by omega),max_eq_right (show 1 ≤ R-1 by omega),
    show (R:ℝ) - 1 = ↑(R-1 : ℕ) by rw [Nat.cast_sub (show 1 ≤ R by omega),Nat.cast_one]]
  change PairPrice.mk ((c.sync : ℝ) * ((1 + 1/a)*1) / _) _
    ((c.tracking : ℝ) * ((1+1/b)*1) / _) = _
  rw [mul_one,mul_one]
  rfl

/-- Each speaker contributes to exactly R−1 pairs, including pairs
where the other speaker is absent. -/
private theorem distributed (u : Fin R → ℝ) :
    ∑ v ∈ edges, (u v.1 + u v.2) = ((R : ℝ) - 1) * ∑ j, u j := by
  let f := fun i j => if i = j then 0 else u i + u j
  have h := two_mul_sum_pairs f (fun i j => by simp [f,eq_comm,add_comm]) (by simp [f])
  have he (i j) : f i j = u i + u j - (if i = j then 2*u i else 0) := by
    unfold f
    split
    · subst j
      ring
    ring
  have hd : ∑ v ∈ edges, f v.1 v.2 = ∑ v ∈ edges, (u v.1 + u v.2) :=
    sum_congr rfl fun v hv => ite_eq_right (ne_of_lt (mem_filter.mp hv).2)
  rw [hd] at h
  simp_rw [he] at h
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq,mem_univ,ite_true,← mul_sum] at h
  rw [sum_add_distrib]
  linarith only [h]

theorem charge_eq (hR : 2 ≤ R) (t : ℝ) (x : ys) :
    charge c a b t x = ∑ v ∈ edges, (pairPrice ws a b R).value t (x v.1) (x v.2) := by
  have hr : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have h₁ : (0 : ℝ) < R-1 := sub_pos.mpr (by exact_mod_cast (show 1 < R by omega))
  simp only [price_eq c hR, PairPrice.value,sum_add_distrib,← mul_sum]
  rw [← sum_add_distrib,← sum_add_distrib,distributed (fun j => delayCost (x j)),distributed (fun j => targetCost t (x j))]
  unfold charge sync delay track
  field_simp

theorem charge_le (hR : 2 ≤ R) (ha : 0 < a) (hb : 0 < b) (t : ℝ)
    {x : ys} {r : Fin R → Option (ℝ × ℝ)} (hx : ∀ j, fits (r j) (x j)) :
    charge c a b t x ≤ bound c a b t r := by
  have hp : (pairPrice ws a b R).Nonneg := by
    have hr : (0 : ℝ) < R-1 := sub_pos.mpr (by exact_mod_cast (show 1 < R by omega))
    rw [price_eq c hR]
    constructor <;> dsimp <;> positivity
  rw [charge_eq c hR]
  exact sum_le_sum fun v _ => value_le _ _ hp (hx v.1) (hx v.2)

end Room

theorem mean_le_rms {R : ℕ} (hR : 0 < R) (x : Fin R → ℝ) :
    (R : ℝ)⁻¹ * ∑ j, x j ≤ rms x := by
  have hr : (0 : ℝ) < R := by exact_mod_cast hR
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin R => (1 : ℝ)) x
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [mul_pow,rms_sq]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  rw [sq, mul_assoc, ← mul_assoc (R : ℝ)⁻¹ (R : ℝ),inv_mul_cancel₀ hr.ne',one_mul]

def deviceBill (c : Weights) (a b x : ℝ) : ℝ≥0∞ :=
  c.sync * (ENNReal.ofReal (1 + a) * ENNReal.ofReal (x ^ 2)) +
    c.latency * ENNReal.ofReal x +
    c.tracking * (ENNReal.ofReal (1 + b) * ENNReal.ofReal (x ^ 2))

namespace Room

open PairPrice

variable {R : ℕ} {a b : ℝ}

local notation "edges" => univ.filter (fun v : Fin R × Fin R => Prod.fst v < Prod.snd v)
local notation "ys" => Fin R → Option ℝ

def corrected (x : ys) (e : Fin R → ℝ) : ys := fun j => (x j).map (· - e j)

private theorem young {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    (x+y)^2 ≤ (1+s)*x^2 + (1+1/s)*y^2 := by
  have h := ProbeBand.split_square hs x y
  change _ ≤ _ + ENNReal.ofReal ((1 + 1/s)*1) * _ at h
  rw [mul_one,← ENNReal.ofReal_mul (by positivity : 0 ≤ 1+s),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1+1/s),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

variable (x : Fin R → Option ℝ) (e d : Fin R → ℝ) (hd : ∀ j, |e j| ≤ d j)

include hd in
private theorem residual (hR : 0 < R) :
    ((R:ℝ)^2)⁻¹ * ∑ v ∈ edges, (e v.1-e v.2)^2 ≤ (rms d)^2 := by
  have hr : (0:ℝ) < R := Nat.cast_pos.mpr hR
  rw [sum_pairs_sq_eq_var hR,inv_mul_cancel_left₀ (by positivity),rms_sq,← div_eq_inv_mul]
  refine (le_add_of_nonneg_left (sq_nonneg (meanFin e))).trans ?_
  rw [← modal_sq_split hR]
  refine div_le_div_of_nonneg_right (sum_le_sum fun j _ => ?_) hr.le
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hd j) 2

include hd in
private theorem sync_split (hR : 0 < R) (ha : 0 < a) :
    sync x ≤ (1+a)*(rms d)^2 + (1+1/a)*sync (corrected x e) := by
  have hp (i j : Fin R) : apart (x i) (x j) ≤
      (1+a)*(e i-e j)^2 + (1+1/a)*apart (corrected x e i) (corrected x e j) := by
    unfold corrected
    cases x i <;> cases x j <;> simp only [apart,Option.map_none,Option.map_some] <;> try positivity
    next u v =>
      exact le_trans (le_of_eq (congrArg (· ^ 2)
        (show u-v = (e i-e j)+(u-e i-(v-e j)) by ring))) (young ha _ _)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := edges) fun v _ => hp v.1 v.2)
    (by positivity : 0 ≤ ((R:ℝ)^2)⁻¹)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, mul_add, mul_left_comm _ (1+a),
    mul_left_comm _ (1+1/a)]
  exact add_le_add (mul_le_mul_of_nonneg_left (residual e d hd hR) (by positivity)) le_rfl

include hd in
private theorem delay_split (hR : 0 < R) :
    delay x ≤ rms d + delay (corrected x e) := by
  have hp (j : Fin R) : delayCost (x j) ≤ d j + delayCost (corrected x e j) := by
    have hdj := (abs_nonneg _).trans (hd j)
    unfold corrected
    cases x j with
    | none => exact le_add_of_nonneg_left hdj
    | some u =>
      change max 0 u ≤ d j + max 0 (u-e j)
      refine max_le (add_nonneg hdj (le_max_left ..)) ?_
      exact le_trans (le_of_eq (show u = e j + (u-e j) by ring))
        (add_le_add ((le_abs_self _).trans (hd j)) (le_max_right ..))
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun j _ => hp j)
    (by positivity : 0 ≤ (R:ℝ)⁻¹)).trans ?_
  rw [sum_add_distrib,mul_add]
  exact add_le_add (mean_le_rms hR _) le_rfl

include hd in
private theorem track_split (hb : 0 < b) (t : ℝ) :
    track t x ≤ (1+b)*(rms d)^2 + (1+1/b)*track t (corrected x e) := by
  have hp (j : Fin R) : targetCost t (x j) ≤
      (1+b)*(d j)^2 + (1+1/b)*targetCost t (corrected x e j) := by
    unfold corrected
    cases x j with
    | none =>
      simp only [Option.map_none,targetCost]
      positivity
    | some u =>
      have h := young hb (e j) (u-e j-t)
      rw [show e j + (u-e j-t) = u-t by ring] at h
      refine h.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hd j) 2
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun j _ => hp j)
    (by positivity : 0 ≤ (R:ℝ)⁻¹)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,mul_add,mul_left_comm _ (1+b),mul_left_comm _ (1+1/b),rms_sq]
  exact le_rfl

variable (c : Weights)

private theorem actual {H : Type} (w : World H R) (f : Fin R → ℕ → Option ℝ) (n : ℕ)
    (hR : 0 < R) :
    let x := fun j => w.latency f j n
    w.syncCost f n ≤ ENNReal.ofReal (sync x) ∧
    w.latencyCost f n ≤ ENNReal.ofReal (delay x) ∧
    w.trackingCost f n ≤ ENNReal.ofReal (track (w.target n) x) := by
  intro x
  have hr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  constructor
  · have hn (v : Fin R × Fin R) (_ : v ∈ edges) : 0 ≤ apart (x v.1) (x v.2) := by
      cases x v.1 <;> cases x v.2 <;> simp only [apart] <;> positivity
    rw [sync,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow hr.le, ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg hn]
    refine mul_le_mul_right (sum_le_sum fun v _ => ?_) _
    simp only [x,World.latency,World.pairCost]
    cases w.playTime f v.1 n <;> cases w.playTime f v.2 n <;>
      simp [apart]
  constructor
  · have hn (j : Fin R) (_ : j ∈ univ) : 0 ≤ delayCost (x j) := by
      cases x j <;> simp [delayCost]
    rw [delay,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos hr,
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg hn]
    refine mul_le_mul_right (sum_le_sum fun j _ => ?_) _
    unfold World.latencyAt x
    cases w.latency f j n with
    | none => exact zero_le
    | some _ => exact ENNReal.ofReal_le_ofReal (le_max_right ..)
  have hn (j : Fin R) (_ : j ∈ univ) : 0 ≤ targetCost (w.target n) (x j) := by
    cases x j <;> simp only [targetCost] <;> positivity
  rw [track, ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos hr,
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg hn]
  refine mul_le_mul_right (sum_le_sum fun j _ => ?_) _
  unfold World.trackingAt x
  cases w.latency f j n with
  | none => exact zero_le
  | some _ => exact le_rfl

private theorem device_eq (ha : 0 < a) (hb : 0 < b) {d : ℝ} (hd : 0 ≤ d) :
    deviceBill c a b d = ENNReal.ofReal
      ((c.sync : ℝ)*((1+a)*d^2) + (c.latency : ℝ)*d + (c.tracking : ℝ)*((1+b)*d^2)) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add
    (by positivity) (by positivity),ENNReal.ofReal_mul c.sync.coe_nonneg,
    ENNReal.ofReal_mul c.latency.coe_nonneg,ENNReal.ofReal_mul c.tracking.coe_nonneg,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 1+a),ENNReal.ofReal_mul (by positivity : 0 ≤ 1+b)]
  simp only [deviceBill,ENNReal.ofReal_coe_nnreal]

/-- Use a single signed residual per speaker. The two ratios split
device error from the estimated costs. No independence is required. -/
theorem bill_le {H : Type} (w : World H R) (f : Fin R → ℕ → Option ℝ) (n : ℕ)
    (hR : 2 ≤ R) (ha : 0 < a) (hb : 0 < b)
    (ranges : Fin R → Option (ℝ × ℝ)) (d e : Fin R → ℝ) (hd : ∀ j, |e j| ≤ d j)
    (hx : ∀ j, fits (ranges j) ((w.latency f j n).map (· - e j))) :
    c.sync * w.syncCost f n + c.latency * w.latencyCost f n + c.tracking * w.trackingCost f n ≤
      deviceBill c a b (rms d) + ENNReal.ofReal (bound c a b (w.target n) ranges) := by
  let x := fun j => w.latency f j n
  have hr : 0 < R := by omega
  obtain ⟨hs,hl,ht⟩ := actual w f n hr
  have hc := charge_le c hR ha hb (w.target n) (x := corrected x e) hx
  refine le_trans (add_le_add (add_le_add (mul_le_mul_right hs (c.sync : ℝ≥0∞))
    (mul_le_mul_right hl (c.latency : ℝ≥0∞))) (mul_le_mul_right ht (c.tracking : ℝ≥0∞))) ?_
  rw [← @ENNReal.ofReal_coe_nnreal c.sync,← @ENNReal.ofReal_coe_nnreal c.latency,
    ← @ENNReal.ofReal_coe_nnreal c.tracking,← ENNReal.ofReal_mul c.sync.coe_nonneg,
    ← ENNReal.ofReal_mul c.latency.coe_nonneg,← ENNReal.ofReal_mul c.tracking.coe_nonneg,
    ← ENNReal.ofReal_add (mul_nonneg c.sync.coe_nonneg (sync_nn x))
      (mul_nonneg c.latency.coe_nonneg (delay_nn x)),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg c.sync.coe_nonneg (sync_nn x))
      (mul_nonneg c.latency.coe_nonneg (delay_nn x)))
      (mul_nonneg c.tracking.coe_nonneg (track_nn _ _)),device_eq c ha hb (show 0 ≤ rms d from Real.sqrt_nonneg _)]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  refine le_trans ?_ (add_le_add le_rfl hc)
  unfold charge
  have h := add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (sync_split x e d hd hr ha) c.sync.coe_nonneg)
    (mul_le_mul_of_nonneg_left (delay_split x e d hd hr) c.latency.coe_nonneg))
    (mul_le_mul_of_nonneg_left (track_split x e d hd hb (w.target n)) c.tracking.coe_nonneg)
  refine h.trans_eq ?_
  ring

end Room

/-- Both readings of the same physical delay can be satisfied, up to
one device allowance, by a single point of the reported interval.
If the raw intervals are disjoint, the point is their larger lower end. -/
theorem delayRange_residual {x d z u y v : ℝ} (hd : 0 ≤ d)
    (hz : |x-z| ≤ d+u) (hy : |x-y| ≤ d+v) :
    ∃ e, |e| ≤ d ∧ PairPrice.fits (some (delayRange (z,u) (y,v))) (some (x-e)) := by
  let l := max (z-u) (y-v)
  let h := min (z+u) (y+v)
  have hl : l ≤ x+d := max_le (by linarith only [(abs_le.mp hz).1])
    (by linarith only [(abs_le.mp hy).1])
  have hh : x-d ≤ h := le_min (by linarith only [(abs_le.mp hz).2])
    (by linarith only [(abs_le.mp hy).2])
  let m := max l (x-d)
  have hm : m ≤ x+d := max_le hl (by linarith only [hd])
  have hb : x-d ≤ m := le_max_right ..
  refine ⟨x-m,abs_le.mpr ⟨by linarith only [hm],by linarith only [hb]⟩,?_⟩
  rw [sub_sub_cancel]
  exact (show m ∈ Set.Icc l (max l h) from ⟨le_max_left ..,max_le_max le_rfl hh⟩)

end Unisono.Solutions.Tight.Bellman.Readout
