-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Timing
public import Unisono.Solutions.Adaptive.UnifiedTightProbCore
public import Unisono.Solutions.Adaptive.UnifiedRoughnessBound

/-!
# Speed changes through missing output

The receiver updates pace only on continuous commands. Late device requests
can delete any subset of those commands. Compare two successive *measured*
speeds using all the intervening pace updates and the distance traversed
on each physical clock. Both distances telescope even across restarts.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Pace
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.Unified
open Unisono.Solutions.Adaptive (playAt block_succ askedNext_monotone
  askedNext_succ_of_asked asked_step_eq asked_step_views)

set_option linter.concreteInstances false
variable {H : Type} {R : ℕ}
local notation "κ" => maxClockLogRate

section Clocks

/-- A measured speed is the commanded advance times the ratio of
the average periods on the two devices, normalized to one frame. -/
private def ratio (w : World H R) (r : Fin R) (k : ℕ) (x y : ℝ) :=
  (w.captured y - w.captured x) / (((w.speaker r).out (k+1) - (w.speaker r).out k) * (y-x))

private theorem ratio_bounds {a b v f g δ ε ρ : ℝ} (hr : 0 < ρ) (hv : 0 < v)
    (ha : Real.exp (-(f+δ)) / ρ * v ≤ a ∧ a ≤ Real.exp (-(f-δ)) / ρ * v)
    (hb : Real.exp (-(g+ε)) / ρ ≤ b ∧ b ≤ Real.exp (-(g-ε)) / ρ) :
    Real.exp (g-f-(δ+ε)) ≤ a / (b*v) ∧ a / (b*v) ≤ Real.exp (g-f+(δ+ε)) := by
  have hp : 0 < b*v := mul_pos ((div_pos (Real.exp_pos _) hr).trans_le hb.1) hv
  constructor
  · rw [le_div_iff₀ hp]
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb.2 hv.le)
      (Real.exp_pos _).le) ?_
    rw [← mul_assoc, ← mul_div_assoc, ← Real.exp_add, show g-f-(δ+ε) + -(g-ε) = -(f+δ) by ring]
    exact ha.1
  · rw [div_le_iff₀ hp]
    refine le_trans ha.2 (le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hb.1 hv.le) (Real.exp_pos _).le))
    rw [← mul_assoc, ← mul_div_assoc, ← Real.exp_add, show g-f+(δ+ε) + -(g+ε) = -(f-δ) by ring]

variable [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R)
  (p : UnifiedSpace H R) (r : Fin R)
local notation "W" => unifiedWorld dep p
local notation "θ" => extractHyper (Prod.fst p)
local notation "ω" => extractDyn (Prod.snd p)
local notation "dev" => some (Deployment.device dep r)
local notation "logAt" => PathSample.devLogRateAt θ ω dep
local notation "lip" => devWanderLip θ dep

/-- One log-rate band covers all periods between the two readings.
The path may switch network regimes anywhere in this interval. -/
private theorem period (d : Option (Fin R)) (start : ℝ) {i j k : ℕ}
    (hi : i ≤ k) (hj : k < j) :
    let t (n : ℕ) := PathSample.devTimeOf θ ω dep d start (n / dep.rate)
    let f := logAt d (t i)
    let δ := lip d * (t j - t i)
    Real.exp (-(f+δ)) / dep.rate ≤ t (k+1) - t k ∧
      t (k+1) - t k ≤ Real.exp (-(f-δ)) / dep.rate := by
  intro t f δ
  have ht : Monotone t := by
    intro a b hab
    have h := devTimeOf_sub_local_bounds dep p d start
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) dep.rate_pos.le)
      (f₀ := 0) (δ := κ) (fun s _ => by
        rw [sub_zero]
        exact PathSample.abs_devLogRateAt_le θ ω dep d s)
    exact sub_nonneg.mp ((mul_nonneg (Real.exp_pos _).le
      (sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) dep.rate_pos.le))).trans h.1)
  have h := devTimeOf_sub_local_bounds dep p d start
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) dep.rate_pos.le)
    (f₀ := f) (δ := δ) (fun s hs => by
      have hlo : t i ≤ s := (ht hi).trans hs.1
      have hhi : s ≤ t j := hs.2.trans (ht hj)
      refine (unifiedWorld_devLogRate_lipschitz θ ω (extractRegular p.1 p.2) dep d (t i) s).trans ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
      exact mul_le_mul_of_nonneg_left (sub_le_sub hhi le_rfl) (devWanderLip_nonneg θ dep d))
  rw [show (↑(k+1) : ℝ) / dep.rate - k / dep.rate = 1 / dep.rate by push_cast; ring,
    mul_one_div,mul_one_div] at h
  exact h

variable [DecidableEq H]
private theorem absolute_ratio {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (k : ℕ) :
    Real.exp (-2*κ) ≤ ratio (W) r k x y ∧ ratio (W) r k x y ≤ Real.exp (2*κ) := by
  have hc := unifiedWorld_captured_sub_bounds dep p hx hxy.le
  have ho := unifiedWorld_out_sub_bounds dep p r (Nat.le_succ k)
  have h := ratio_bounds (f := 0) (g := 0) (δ := κ) (ε := κ) dep.rate_pos (sub_pos.mpr hxy)
    (a := (W).captured y - (W).captured x)
    (b := ((W).speaker r).out (k+1) - ((W).speaker r).out k)
  simp only [zero_add,zero_sub,sub_zero,neg_neg] at h
  rw [show (↑(k+1) : ℝ) - k = 1 by push_cast; ring, mul_one_div,mul_one_div] at ho
  rw [← mul_div_assoc,← mul_div_assoc] at hc
  rw [show -2 * κ = -(κ+κ) by ring, two_mul]
  exact h (by convert hc using 2 <;> ring) ho

private theorem local_ratio {i j m n : ℕ} (hi : i ≤ j)
    (hj : j < m) {x y : ℝ} (hlo : (n : ℝ) ≤ x) (hxy : x < y) {l : ℕ} (hhi : y ≤ l) :
    let f := logAt none ((W).source.capture n)
    let g := logAt dev (((W).speaker r).out i)
    let δ := lip none * ((W).source.capture l - (W).source.capture n)
    let ε := lip dev * (((W).speaker r).out m - ((W).speaker r).out i)
    Real.exp (g-f-(δ+ε)) ≤ ratio (W) r j x y ∧
      ratio (W) r j x y ≤ Real.exp (g-f+(δ+ε)) := by
  intro f g δ ε
  refine ratio_bounds (f := f) (g := g) (δ := δ) (ε := ε) dep.rate_pos (sub_pos.mpr hxy) ?_
    (period dep p dev (PathSample.devStartTime ω (dep.device r)) hi hj)
  exact captured_sub_local_bounds (w := W) (fun _ h₁ h₂ => period dep p none 0 h₁ h₂)
    hlo hxy.le hhi

omit [TimingSupport pop] pop in
private theorem ratio_change {a b m δ : ℝ}
    (ha : Real.exp (m-δ) ≤ a ∧ a ≤ Real.exp (m+δ))
    (hb : Real.exp (m-δ) ≤ b ∧ b ≤ Real.exp (m+δ))
    (ha' : a ≤ Real.exp (2*κ)) (hb' : b ≤ Real.exp (2*κ)) :
    |b-a| ≤ 2 * Real.exp (2*κ) * δ := by
  have he : Real.exp (2*δ) * Real.exp (m-δ) = Real.exp (m+δ) := by
    rw [← Real.exp_add,show 2*δ + (m-δ) = m+δ by ring]
  exact abs_sub_le_of_exp_ratio ((Real.exp_pos _).trans_le ha.1)
    ((Real.exp_pos _).trans_le hb.1) ha' hb'
    (hb.2.trans (he.ge.trans (mul_le_mul_of_nonneg_left ha.1 (Real.exp_pos _).le)))
    (ha.2.trans (he.ge.trans (mul_le_mul_of_nonneg_left hb.1 (Real.exp_pos _).le)))

/-- A jump can span many capture frames. Its actual distance bounds
the interval of the capture clock over which the rate can vary. -/
private theorem drift {i j : ℕ} {x y z t : ℝ} (hij : i < j)
    (hx : 0 ≤ x) (hxy : x < y) (hyz : y ≤ z) (hzt : z < t) (ht : t < z+2) :
    |ratio (W) r j z t - ratio (W) r i x y| ≤
      2 * Real.exp (2*κ) * ((lip none + lip dev) *
        (Real.exp κ * ((z-x+4*((j : ℝ)-i)) / dep.rate))) := by
  let m := ⌊x⌋₊
  let n := ⌊t⌋₊ + 1
  have hm : (m : ℝ) ≤ x := Nat.floor_le hx
  have hn : t ≤ (n : ℝ) := by
    simpa only [n,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one t).le
  have hl := hm.trans (hxy.le.trans hyz)
  have hk := local_ratio dep p r (le_refl i) (Nat.lt_succ_of_lt hij) hm hxy
    (hyz.trans (hzt.le.trans hn))
  have hj := local_ratio dep p r hij.le (Nat.lt_succ_self j) hl hzt hn
  have hz := hx.trans (hxy.le.trans hyz)
  refine (ratio_change hk hj (absolute_ratio dep p r hx hxy i).2
    (absolute_ratio dep p r hz hzt j).2).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [add_mul]
  have h1 : (i : ℝ)+1 ≤ j := by exact_mod_cast hij
  have h2 : (n : ℝ) - m ≤ z-x+4*((j : ℝ)-i) := by
    have hlo : x < (m : ℝ)+1 := Nat.lt_floor_add_one x
    have hhi : (n : ℝ) ≤ t+1 := by
      simp only [n,Nat.cast_add,Nat.cast_one]
      exact add_le_add (Nat.floor_le (hz.trans hzt.le)) le_rfl
    linarith only [hlo,hhi,h1,ht]
  have h3 : (↑(j+1) : ℝ) - i ≤ z-x+4*((j : ℝ)-i) := by
    push_cast
    linarith only [h1,hxy,hyz]
  have hmn := Nat.cast_le (α := ℝ) |>.mp (hl.trans (hzt.le.trans hn))
  have cap := (unifiedWorld_capture_sub_bounds dep p hmn).2
  have out := (unifiedWorld_out_sub_bounds dep p r (Nat.le_succ_of_le hij.le)).2
  have hr := dep.rate_pos
  exact add_le_add
    (mul_le_mul_of_nonneg_left (cap.trans (by gcongr)) (devWanderLip_nonneg θ dep none))
    (mul_le_mul_of_nonneg_left (out.trans (by gcongr)) (devWanderLip_nonneg θ dep dev))

private theorem measured {x y : ℝ} (k : ℕ) (hxy : x < y) :
    ((W).captured y - (W).captured x) / (((W).speaker r).out (k+1) - ((W).speaker r).out k) =
      ratio (W) r k x y * (y-x) := by
  unfold ratio
  have ho := sub_pos.mpr (((W).speaker r).out_strictMono (Nat.lt_succ_self k))
  field_simp [(sub_pos.mpr hxy).ne']

private theorem time_span {i j : ℕ} (hij : i < j) :
    Real.exp (-κ) * (((j : ℝ)-i)/dep.rate) ≤
      (((W).speaker r).out j + ((W).speaker r).out (j+1) -
        ((W).speaker r).out i - ((W).speaker r).out (i+1)) / 2 := by
  have ha := (unifiedWorld_out_sub_bounds dep p r hij.le).1
  have hb := (unifiedWorld_out_sub_bounds dep p r (Nat.succ_le_succ hij.le)).1
  rw [show (↑(j+1) : ℝ) - ↑(i+1) = (j : ℝ) - i by push_cast; ring] at hb
  linarith only [ha,hb]

end Clocks

/-- Difference of squares. Only clock variation is multiplied by
the full speed span. The commanded speed change retains its square. -/
private theorem energy {x a d b : ℝ} (hx : x ≤ d) (hn : 0 ≤ x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : x ≤ a+b) : x^2 ≤ a^2 + 2*d*b := by
  have hd := hn.trans hx
  rcases le_total x a with hxa | hax
  · exact (pow_le_pow_left₀ hn hxa 2).trans (le_add_of_nonneg_right (by positivity))
  have hprod := mul_le_mul (show x-a ≤ b by linarith only [h])
    (show x+a ≤ 2*d by linarith only [hax,hx]) (add_nonneg hn ha) hb
  linarith only [hprod]

section Memory

variable [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H] [Fintype H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)
  (p : UnifiedSpace H R) (r : Fin R)
local notation "W" => unifiedWorld dep p
local notation "S" => unifiedTightSolution dep la c kn
local notation "F" => CodedSolution.plays (S) (W) la r
local notation "cmd" => commandPosition dep la c hk p r
local notation "controllerPace" => DerivedParams.playout (tightParamsOfDeployment dep la c kn)
local notation "δ" => tightPaceCap dep la c kn
local notation "u" => TightKnobs.speedBound kn

/-- Every command goes through the same state sequence, even commands
erased by the device. This is stronger than adjacency of rendered plays. -/
theorem command_run :
    ∃ mem : ℕ → Option (PlayMemory ℝ), ∀ k, ∃ guard target,
      playSampleStep u controllerPace guard target (mem k) k = (mem (k+1), cmd k) := by
  let d := (W).speaker r
  let N := requestStep dep la c hk p r
  let last := tLastAt dep la c kn (W) la r
  have asked (b : ℕ) := Classical.choose_spec
    (unifiedTightSolution_exists_asked_step dep la c hk p la r b)
  have callback (b : ℕ) :=
    tLastAt_asked dep la c kn (W) la (r := r) (n := N b) (b := b) (asked b).2
  dsimp only at callback
  choose g t hlast hplay using callback
  let run (b : ℕ) := runPlayStep u controllerPace (g b) (t b) (d.first b) (last (N b))
  let mem (k : ℕ) := run (d.blockOf k) (k - d.first (d.blockOf k))
  refine ⟨mem,fun k => ?_⟩
  let b := d.blockOf k
  have hm := d.mem_blockOf k
  have hl : d.first b ≤ k ∧ k < d.first (b+1) :=
    (Unisono.Solutions.Adaptive.mem_block_iff ..).mp hm
  obtain ⟨hr,ys,hrev,_,hp⟩ := foldPlayStep_range' u controllerPace (g b) (t b) (d.first b)
    (d.first (b+1) - d.first b) (last (N b)) []
  have hk' : d.first b + (k - d.first b) = k := Nat.add_sub_of_le hl.1
  refine ⟨g b k (mem k), t b k, Prod.ext ?_ ?_⟩
  · have he : (playSampleStep u controllerPace (g b k (mem k)) (t b k) (mem k) k).1 =
        run b (k - d.first b + 1) := by
      dsimp only [run,runPlayStep]
      rw [hk']
    rw [he]
    unfold mem
    rcases block_succ hm (d.mem_blockOf (k+1)) with hb | ⟨hb,hf⟩
    · rw [hb,show k+1 - d.first b = k - d.first b + 1 by omega]
    · rw [hf,Nat.sub_self,hb]
      change run b _ = last (N (b+1))
      rw [show k - d.first b + 1 = d.first (b+1) - d.first b by
        rw [hb] at hf
        change d.first (b+1) = k+1 at hf
        omega]
      have h₁ := (asked b).1
      have h₂ := (asked (b+1)).1
      change ((S).states (W) la (N b)).askedNext r = b at h₁
      change ((S).states (W) la (N (b+1))).askedNext r = b+1 at h₂
      have hn : N b + 1 ≤ N (b+1) := by
        by_contra! hn
        have h := askedNext_monotone (S) (W) la r (show N (b+1) ≤ N b by omega)
        dsimp only at h
        rw [h₁,h₂] at h
        omega
      refine (Eq.trans (tLastAt_eq_of_no_asked dep la c kn (W) la r hn ?_)
        ((hlast b).trans hr)).symm
      intro n hlow hhigh he
      have hlo := askedNext_monotone (S) (W) la r hlow
      have hup := askedNext_monotone (S) (W) la r hhigh.le
      dsimp only at hlo hup
      rw [askedNext_succ_of_asked (S) (W) la (n := N b) (asked b).2] at hlo
      rw [h₂] at hup
      have heq := le_antisymm hup hlo
      rw [heq] at he
      exact hhigh.ne (asked_step_eq (S) (W) la heq he h₂ (asked (b+1)).2)
  · have hs := hp (k - d.first b) (by omega)
    rw [hk'] at hs
    change _ = ((S) ((W).host r) (((S).states (W) la (N b+1)).views ((W).host r))).plays k
    rw [asked_step_views (S) (W) la (n := N b) (b := b) (r := r) (asked b).2,
      Function.update_self, hplay b]
    change _ = playAt (foldPlayStep u controllerPace (g b) (t b) (last (N b), [])
      (List.range' (d.first b) (d.first (b+1) - d.first b))).2.reverse k
    rw [hrev,List.reverse_nil,List.nil_append,hs]

omit [Fintype H] [DecidableEq H] [TimingSupport pop] pop in
private theorem next_pace {z : ℝ} {q : Playout ℝ} (hz : 0 ≤ z) (hg : 0 ≤ q.gain)
    (g : ℝ → Bool) (t : ℝ) (k : ℕ) (a : PlayMemory ℝ) (ha : |a.2.2.1| ≤ z) :
    ∃ b : PlayMemory ℝ, (playSampleStep z q g t (some a) k).1 = some b ∧
      |b.2.2.1| ≤ z ∧ |b.2.2.1-a.2.2.1| ≤ min (2*z) (q.gain*(2*z)) := by
  rcases a with ⟨i,x,v,l⟩
  have hv : |v| ≤ z := ha
  have h0 : 0 ≤ min (2*z) (q.gain*(2*z)) := by positivity
  simp only [playSampleStep]
  split
  · split
    · refine ⟨_,rfl,?_⟩
      change |x+1+regulatedPace z q.gain v (t-(x+1))-(x+1)| ≤ z ∧
        |x+1+regulatedPace z q.gain v (t-(x+1))-(x+1)-v| ≤ _
      simp only [add_sub_cancel_left]
      exact ⟨abs_le.mpr ⟨le_max_left ..,max_le (neg_le_self hz) (min_le_left ..)⟩,
        regulatedPace_change hz hg hv _⟩
    · exact ⟨_,rfl,hv,by simpa only [sub_self,abs_zero] using h0⟩
  · split_ifs <;> exact ⟨_,rfl,hv,by simpa only [sub_self,abs_zero] using h0⟩

private theorem written {mem : ℕ → Option (PlayMemory ℝ)}
    (run : ∀ k, ∃ g t, playSampleStep u controllerPace g t (mem k) k = (mem (k+1), cmd k))
    {i : ℕ} {x y : ℝ} (hx : F i = some x) (hy : F (i+1) = some y) :
    ∃ b : PlayMemory ℝ, mem (i+2) = some b ∧ b.2.2.1 = y-x-1 := by
  have toCmd (k : ℕ) (z : ℝ) (h : F k = some z) : cmd k = some z := by
    rw [commandPosition_played dep la c hk p r k] at h
    split at h
    · contradiction
    · exact h
  obtain ⟨g,t,he⟩ := run i
  obtain ⟨g',t',he'⟩ := run (i+1)
  have hm := (playSampleStep_props (ctrl := controllerPace) hk.speedBound_nonneg g t (mem i) i).1
  rw [he,toCmd i x hx] at hm
  obtain ⟨v,hv⟩ := hm
  change mem (i+1) = some (i,x,v) at hv
  rw [hv,toCmd _ y hy] at he'
  simp only [playSampleStep,beq_self_eq_true,↓reduceIte] at he'
  split at he'
  · obtain ⟨h₁,h₂⟩ := Prod.mk.inj he'
    cases h₂
    refine ⟨_,h₁.symm,?_⟩
    exact sub_add_eq_sub_sub _ _ _
  · cases congrArg Prod.snd he'

include hk in
/-- A realized speed sample stores the commanded advance. Summing
the pace changes over the intervening slots accounts for every issued
command, including any hidden by a late device request. -/
theorem change {i j : ℕ} {x y z t : ℝ} (hij : i ≤ j)
    (hx : F i = some x) (hy : F (i+1) = some y)
    (hz : F j = some z) (ht : F (j+1) = some t) :
    |(t-z)-(y-x)| ≤ δ * ((j : ℝ)-i) := by
  obtain ⟨mem,run⟩ := command_run dep la c hk p r
  have h0 := unifiedTightSolution_adj_step dep la c kn hk.speedBound_nonneg (W) la r hx hy
  have aux (n : ℕ) (hn : i ≤ n) :
      ∃ b : PlayMemory ℝ, mem (n+2) = some b ∧ |b.2.2.1| ≤ u ∧
        |b.2.2.1-(y-x-1)| ≤ δ * ((n : ℝ)-i) := by
    induction n, hn using Nat.le_induction with
    | base =>
      obtain ⟨a,ha,hv⟩ := written dep la c hk p r run hx hy
      exact ⟨a,ha,by rwa [hv], by rw [hv,sub_self,sub_self,mul_zero,abs_zero]⟩
    | succ n _ ih =>
      obtain ⟨a,ha,hv,h⟩ := ih
      obtain ⟨g,d,he⟩ := run (n+2)
      rw [ha] at he
      obtain ⟨b,hb,hw,hchange⟩ := next_pace hk.speedBound_nonneg
        (tightParams_lqrGain_nonneg dep la c kn) g d (n+2) a hv
      rw [he] at hb
      refine ⟨b,hb,hw,(abs_sub_le _ a.2.2.1 _).trans ((add_le_add hchange h).trans_eq ?_)⟩
      change δ + δ * (↑n-↑i) = δ * (↑(n+1)-↑i)
      push_cast
      ring
  obtain ⟨a,ha,hv⟩ := written dep la c hk p r run hz ht
  obtain ⟨b,hb,_,h⟩ := aux j hij
  rw [ha] at hb
  cases hb
  rwa [hv,sub_sub_sub_cancel_right] at h

end Memory

section Step
open Unisono.Spec.TraceObjectives

private def width (u : ℝ) := Real.sqrt (speedChangeSq u)
private def driftFactor (u : ℝ) := 4 * width u * (1+u) * Real.exp (4*κ)
private def paceFactor (rate δ : ℝ) := rate * Real.exp (5*κ) * δ^2

private theorem drift_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ driftFactor u := by
  unfold driftFactor width
  positivity

private theorem width_eq (u : ℝ) :
    width u = |(1+u)*Real.exp (2*κ) - (1-u)*Real.exp (-2*κ)| := by
  let d : ℝ := ((2:ℤ) : ℝ) / ((1:ℕ) : ℝ) * maxClockLogRateK
  let x := (1+u)*Real.exp d - (1-u)*Real.exp (-d)
  change Real.sqrt (x*x) = _
  rw [← sq,Real.sqrt_sq_eq_abs]
  unfold x d
  rw [maxClockLogRateK_eq]
  norm_num [neg_mul]

private theorem energy_per_step {rate u δ n f d t : ℝ}
    (hr : 0 < rate) (hu : 0 ≤ u) (hd : 0 ≤ δ) (hn : 1 ≤ n) (hf : 0 ≤ f)
    (ht : Real.exp (-κ) * (n/rate) ≤ t)
    (hb : |d| ≤ width u)
    (he : |d| ≤ Real.exp (2*κ)*(δ*n) +
      2 * Real.exp (2*κ) * (Real.exp κ * (f/rate)) * (1+u)) :
    d^2/t ≤ paceFactor rate δ * n + driftFactor u * f := by
  have hp : 0 < n := by linarith only [hn]
  have hlim := energy hb (abs_nonneg _) (by positivity) (by positivity) he
  rw [sq_abs] at hlim
  have h0 : 0 < Real.exp (-κ) * (n/rate) := by positivity
  refine (div_le_div_of_nonneg_left (sq_nonneg _) h0 ht).trans ?_
  rw [div_le_iff₀ h0]
  refine hlim.trans ?_
  rw [add_mul]
  have he5 : Real.exp (5*κ) * Real.exp (-κ) = Real.exp (2*κ)^2 := by
    rw [← Real.exp_add,sq,← Real.exp_add]
    congr 1
    ring
  have he4 : Real.exp (4*κ) * Real.exp (-κ) = Real.exp (2*κ)*Real.exp κ := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  unfold paceFactor driftFactor
  apply add_le_add
  · rw [mul_pow,← he5]
    exact le_of_eq (by field_simp)
  · have hw : 0 ≤ width u := Real.sqrt_nonneg _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hn hr.le) (Real.exp_pos _).le) (by positivity))
    rw [show 2 * width u * (2 * Real.exp (2*κ) * (Real.exp κ * (f/rate)) * (1+u)) =
        4 * width u * (1+u) * f * (Real.exp (2*κ)*Real.exp κ) * (1/rate) by ring,← he4]
    exact le_of_eq (by ring)

variable [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H] [Fintype H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)
  (p : UnifiedSpace H R) (r : Fin R)
local notation "W" => unifiedWorld dep p
local notation "S" => unifiedTightSolution dep la c kn
local notation "F" => CodedSolution.plays (S) (W) la
local notation "δ" => tightPaceCap dep la c kn
local notation "u" => TightKnobs.speedBound kn
local notation "fc" => paceFactor dep.rate δ
local notation "fw" => driftFactor u
private def wander (a : HyperSpace H R) :=
  devWanderLip (extractHyper a) dep none + devWanderLip (extractHyper a) dep (some (dep.device r))

omit [TimingSupport pop] [DecidableEq H] [Fintype H] in
private theorem wander_nonneg (a : HyperSpace H R) : 0 ≤ wander dep r a :=
  add_nonneg (devWanderLip_nonneg ..) (devWanderLip_nonneg ..)

include hk in
omit pop [TimingSupport pop] [Fintype H] in
private theorem pace_nonneg : 0 ≤ δ := by
  have h := hk.speedBound_nonneg
  have g := tightParams_lqrGain_nonneg dep la c kn
  unfold tightPaceCap
  positivity

include hk in
omit [Fintype H] in
private theorem speed_span {i j : ℕ} {v v' : ℝ}
    (hi : (W).speed F r i = some v) (hj : (W).speed F r j = some v') :
    |v'-v| ≤ width u := by
  have h {k : ℕ} {a : ℝ} := unifiedWorld_speed_bounds dep p (plays := F)
    hk.speedBound_nonneg hk.speedBound_lt_one
    (fun q _ _ _ hx hy _ _ => unifiedTightSolution_adj_step dep la c kn
      hk.speedBound_nonneg (W) la q hx hy)
    (fun _ _ _ hx => (S).nonneg_of_plays (W) la hx) (r := r) (k := k) (v := a)
  rw [width_eq]
  refine le_trans (abs_le.mpr ⟨?_,?_⟩) (le_abs_self _)
  all_goals linarith only [(h hi).1,(h hi).2,(h hj).1,(h hj).2]

include hk in
private theorem speed_change {i j : ℕ} {x y z t : ℝ} (hij : i < j)
    (hx : F r i = some x) (hy : F r (i+1) = some y)
    (hz : F r j = some z) (ht : F r (j+1) = some t)
    (hxy : x < y) (hzt : z < t) (ht' : t < z+2) :
    |ratio (W) r j z t * (t-z) - ratio (W) r i x y * (y-x)| ≤
      Real.exp (2*κ)*(δ*((j:ℝ)-i)) +
      2 * Real.exp (2*κ) * (Real.exp κ *
        ((wander dep r p.1 * (z-x+4*((j:ℝ)-i))) / dep.rate)) * (1+u) := by
  have h0 := (S).nonneg_of_plays (W) la hx
  have h₁ : y ≤ z := by
    rcases eq_or_lt_of_le (show i+1 ≤ j from hij) with h|h
    · subst j
      rw [hy] at hz
      exact (Option.some.inj hz).le
    have h' := unifiedTightSolution_plays_advance dep la c kn hk.speedBound_nonneg
      hk.speedBound_lt_one (W) la r h hy hz
    linarith only [h',hk.speedBound_lt_one]
  have h₂ : |t-z| ≤ 1+u := by
    have hb := unifiedTightSolution_adj_step dep la c kn hk.speedBound_nonneg (W) la r hz ht
    rw [abs_of_pos (sub_pos.mpr hzt)]
    linarith only [(abs_le.mp hb).2]
  have hr := absolute_ratio dep p r h0 hxy i
  have h₃ := drift dep p r hij h0 hxy h₁ hzt ht'
  rw [show ∀ a b q s : ℝ, b*q-a*s = a*(q-s)+(b-a)*q by intros; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos ((Real.exp_pos _).trans_le hr.1)]
  refine add_le_add (mul_le_mul hr.2 (change dep la c hk p r hij.le hx hy hz ht)
    (abs_nonneg _) (Real.exp_pos _).le) ?_
  refine (mul_le_mul h₃ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₃)).trans_eq ?_
  unfold wander
  ring

private def potential (i : ℕ) : ℝ :=
  fc * i + fw * (wander dep r p.1 * ((F r i).getD 0 + 4 * i))

include hk in
private theorem pay_step {i j : ℕ} (hij : i < j)
    (hi : PlaysContinuously (F r) i) (hj : PlaysContinuously (F r) j)
    (h : nextContinuous (F r) i = some j) :
    ENNReal.ofReal (potential dep la c (kn := kn) p r i) + (W).roughnessCost F r i ≤
      ENNReal.ofReal (potential dep la c (kn := kn) p r j) := by
  obtain ⟨x,y,hx,hy,hxy,hxy'⟩ := hi
  obtain ⟨z,t,hz,ht,hzt,hzt'⟩ := hj
  have hv : (W).speed F r i = some (ratio (W) r i x y * (y-x)) := by
    rw [← measured dep p r i hxy]
    simp [World.speed,hx,hy,hxy,hxy']
  have hv' : (W).speed F r j = some (ratio (W) r j z t * (t-z)) := by
    rw [← measured dep p r j hzt]
    simp [World.speed,hz,ht,hzt,hzt']
  have hn : 1 ≤ (j:ℝ)-i := by
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast hij
  have hxz : 0 ≤ z-x := by
    have hb := unifiedTightSolution_plays_advance dep la c kn hk.speedBound_nonneg
      hk.speedBound_lt_one (W) la r hij hx hz
    linarith only [hb,hk.speedBound_lt_one]
  have hn' : 0 ≤ (j:ℝ)-i := zero_le_one.trans hn
  have hw := wander_nonneg dep r p.1
  have hd := drift_nonneg hk.speedBound_nonneg
  have hr := dep.rate_pos
  have h0 := (S).nonneg_of_plays (W) la hx
  have hp : 0 ≤ potential dep la c (kn := kn) p r i := by
    unfold potential paceFactor
    rw [hx,Option.getD_some]
    positivity
  have hl := energy_per_step hr hk.speedBound_nonneg (pace_nonneg dep la c hk) hn
    (mul_nonneg hw (add_nonneg hxz (mul_nonneg (by norm_num) hn')))
    (time_span dep p r hij) (speed_span dep la c hk p r hv hv')
    (speed_change dep la c hk p r hij hx hy hz ht hxy hzt hzt')
  rw [World.roughnessCost,hv,h]
  dsimp only
  rw [hv']
  dsimp only
  rw [← ENNReal.ofReal_add hp (div_nonneg (sq_nonneg _)
    (le_trans (by positivity) (time_span dep p r hij)))]
  refine ENNReal.ofReal_le_ofReal ((add_le_add le_rfl hl).trans_eq ?_)
  unfold potential
  rw [hx,hz,Option.getD_some,Option.getD_some]
  ring

omit pop [TimingSupport pop] in
/-- Only the last measured speed may have its successor outside the
prefix. Its entire speed-change cost is bounded by one fixed cap. -/
private theorem accumulate (f : ℕ → Option ℝ) (cost pot : ℕ → ℝ≥0∞) (K : ℕ)
    (cap total : ℝ≥0∞)
    (zero : ∀ i, ¬ PlaysContinuously f i → cost i = 0)
    (pay : ∀ {i j}, i < j → PlaysContinuously f i → PlaysContinuously f j →
      nextContinuous f i = some j → pot i + cost i ≤ pot j)
    (bound : ∀ i, i < K → PlaysContinuously f i → pot i ≤ total)
    (jump : ∀ i, cost i ≤ cap) :
    ∑ i ∈ range K, cost i ≤ total + cap := by
  suffices ∀ n ≤ K, (∑ i ∈ range n, cost i) ≤ total + cap ∧
      ∀ j, n ≤ j → j < K → PlaysContinuously f j →
        (∀ k, n ≤ k → k < j → ¬ PlaysContinuously f k) → (∑ i ∈ range n, cost i) ≤ pot j from
    (this K le_rfl).1
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hn
    obtain ⟨a,b⟩ := ih (by omega)
    rw [sum_range_succ]
    by_cases hc : PlaysContinuously f n
    · have x := b n le_rfl hn hc (by intros; omega)
      refine ⟨add_le_add (x.trans (bound n hn hc)) (jump n),fun j h₁ _ hj hg => ?_⟩
      refine (add_le_add x le_rfl).trans (pay h₁ hc hj ?_)
      have hex : ∃ m, n < m ∧ PlaysContinuously f m := ⟨j,h₁,hj⟩
      have he : Nat.find hex = j :=
        le_antisymm (Nat.find_min' hex ⟨h₁,hj⟩) (le_of_not_gt fun h =>
          hg _ (Nat.find_spec hex).1 h (Nat.find_spec hex).2)
      rw [nextContinuous,dite_eq_left hex,he]
    · rw [zero _ hc,add_zero]
      refine ⟨a,fun j h₁ h₂ hj hg => b j (by omega) h₂ hj ?_⟩
      intro k h₃ h₄
      rcases h₃.eq_or_lt with rfl|h
      · exact hc
      exact hg k h h₄

local notation "V" => dep.rate * Real.exp κ
local notation "K" t:max => speakerSampleCount dep p r t

private def envelope (t : Time) : ℝ :=
  V * (t + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1

omit [Fintype H] in
private theorem count_le {t : Time} (ht : 0 < t) : (K t : ℝ) ≤ envelope dep p r t := by
  unfold envelope
  rw [mul_comm dep.rate]
  exact (speakerSampleCount_bounds dep p r ht).2

omit [Fintype H] in
private theorem position_le {t : Time} {i : ℕ} (hi : i < K t)
    {x : ℝ} (hx : F r i = some x) : x ≤ envelope dep p r t := by
  have hc := (codedSolution_plays_capture_lt_out (S) (W) la r _ hx).2
  have ho := not_le.mp (Nat.find_min (exists_out_ge dep p r t) hi)
  rw [Int.floor_toNat] at hc
  have hn := unifiedWorld_capture_lt_bound dep p (hc.trans ho)
  refine (Nat.lt_floor_add_one x).le.trans (add_le_add (hn.le.trans ?_) le_rfl)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (le_max_left ..))
    (mul_pos dep.rate_pos (Real.exp_pos _)).le

include hk in
private theorem rough_prefix {t : Time} (ht : 0 < t) :
    ∑ k ∈ range (K t), (W).roughnessCost F r k ≤
      ENNReal.ofReal (fc + 5 * fw * wander dep r p.1) * ENNReal.ofReal (envelope dep p r t) +
        ENNReal.ofReal (unifiedJumpRoughCap dep u) := by
  refine accumulate (F r) _ (fun k => ENNReal.ofReal (potential dep la c (kn := kn) p r k))
    _ _ _ (fun _ h => (W).roughnessCost_eq_zero_of_break h)
    (fun {_ _} => pay_step dep la c hk p r) ?_ ?_
  · intro i hi hc
    obtain ⟨x,y,hx,_⟩ := hc
    have hz := position_le dep la c p r hi hx
    have hj := (Nat.cast_le.mpr hi.le).trans (count_le dep p r ht)
    have ha : 0 ≤ fc := mul_nonneg (mul_pos dep.rate_pos (Real.exp_pos _)).le (sq_nonneg _)
    have hb := drift_nonneg hk.speedBound_nonneg
    have hw := wander_nonneg dep r p.1
    rw [← ENNReal.ofReal_mul (by positivity),potential,hx,Option.getD_some]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_of_eq
      (show fc * envelope dep p r t + fw * (wander dep r p.1 *
        (envelope dep p r t + 4 * envelope dep p r t)) = _ by ring)))
    gcongr
  · exact unifiedWorld_roughnessCost_le_jumpCap dep p (plays := F)
      hk.speedBound_nonneg hk.speedBound_lt_one
      (fun i _ _ _ hx hy _ _ => unifiedTightSolution_adj_step dep la c kn
        hk.speedBound_nonneg (W) la i hx hy)
      (fun _ _ _ hx => (S).nonneg_of_plays (W) la hx) r

omit [Fintype H] in
include hk in
private theorem missed_prefix {t : Time} (ht : 0 < t) :
    ∑ k ∈ range (K t), (missedAt (F r) k : ℝ≥0∞) ≤
      ENNReal.ofReal 2 * ENNReal.ofReal (envelope dep p r t) + ENNReal.ofReal 1 := by
  have hn := count_le dep p r ht
  have he : 0 ≤ envelope dep p r t := (Nat.cast_nonneg _).trans hn
  have hm : Gap.mutes (K t) (F r) ≤ (K t : ℝ) := by
    refine le_trans (sum_le_sum (g := fun _ => (1 : ℝ)) fun k _ => ?_) (by simp)
    unfold Gap.mute
    split <;> norm_num
  have hl : (lastPlayed (F r) (K t)).getD 0 ≤ envelope dep p r t := by
    cases hx : lastPlayed (F r) (K t) with
    | none => exact he
    | some x =>
      obtain ⟨h,hx'⟩ := lastPlayed_some hx
      exact position_le dep la c p r (by omega) hx'
  have hs := (Restart.advance_le dep la c hk p r (K t)).trans hl
  have hcost : ∑ k ∈ range (K t), (missedAt (F r) k : ℝ) =
      Gap.mutes (K t) (F r) + Gap.skips (K t) (F r) := by
    rw [Gap.mutes,Gap.skips,← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    cases hf : F r k with
    | none => simp [Gap.mute,hf,Spec.missedAt_of_none hf]
    | some => simp [Gap.mute,hf]
  have h : ∑ k ∈ range (K t), (missedAt (F r) k : ℝ) ≤ 2 * envelope dep p r t + 1 := by
    rw [hcost]
    linarith only [hs,hn,hm,hk.speedBound_nonneg,
      mul_nonneg (sub_pos.mpr hk.speedBound_lt_one).le (sub_nonneg.mpr hm)]
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _),
    ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul (by norm_num)] at h'
  simpa only [ENNReal.ofReal_natCast] using h'

end Step

section Average

variable [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R)

omit [TimingSupport pop] in
private theorem mean_wander (r : Fin R) :
    ∫⁻ θ, ENNReal.ofReal (wander dep r θ) ∂hyperMeasure ≤
      ENNReal.ofReal (Real.sqrt (wanderPairSq : ℝ)) := by
  let σ := Real.sqrt (wanderPairSq : ℝ)
  have hσ : 0 < σ := by
    unfold σ
    rw [wanderPairSq_real]
    have h₁ := wanderBandRms_pos pop.shortBand
    have h₂ := wanderBandRms_pos pop.longBand
    positivity
  have hp : 0 < 2*σ := by positivity
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h : ∀ θ, ENNReal.ofReal (2*σ) * ENNReal.ofReal (wander dep r θ) ≤
      ENNReal.ofReal (σ^2) + ENNReal.ofReal (wander dep r θ ^ 2) := by
    intro θ
    rw [← ENNReal.ofReal_mul hp.le,← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [sq_nonneg (σ - wander dep r θ)])
  refine (lintegral_mono h).trans ?_
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  refine (add_le_add le_rfl (lintegral_devWanderLip_pair_sq_le dep r)).trans_eq ?_
  change ENNReal.ofReal (σ^2) + ENNReal.ofReal wanderPairSq =
    ENNReal.ofReal (2*σ) * ENNReal.ofReal σ
  rw [← ENNReal.ofReal_mul hp.le,← ENNReal.ofReal_add (sq_nonneg _) wanderPairSq_nonneg]
  have he : σ^2 = wanderPairSq := Real.sq_sqrt wanderPairSq_nonneg
  congr 1
  linarith only [he]

variable [DecidableEq H]
local notation "V" => dep.rate * Real.exp κ

omit [TimingSupport pop] [DecidableEq H] in
private theorem measurable_envelope (r : Fin R) (t : Time) :
    Measurable (fun p => ENNReal.ofReal (envelope dep p r t)) := by
  change Measurable (fun p : UnifiedSpace H R =>
    ENNReal.ofReal (V * (t + max 0 (-(pop.startupStd * p.2 (.devStartG (dep.device r))))) + 1))
  fun_prop

omit [DecidableEq H] in
private theorem envelope_mean (r : Fin R) (N : ℕ) {f : HyperSpace H R → ℝ} {a b : ℝ}
    (hf : Measurable f)
    (ha : ∫⁻ θ, ENNReal.ofReal (f θ) ∂hyperMeasure ≤ ENNReal.ofReal a) :
    ∫⁻ p : UnifiedSpace H R,
      ENNReal.ofReal (f p.1) * ENNReal.ofReal (envelope dep p r (N+1)) + ENNReal.ofReal b
        ∂unifiedMeasure ≤
    ENNReal.ofReal a * (ENNReal.ofReal V * (N : ℝ≥0∞) + ENNReal.ofReal (outputIntercept V)) +
      ENNReal.ofReal b := by
  have hm : Measurable (fun p : UnifiedSpace H R =>
      ENNReal.ofReal (f p.1) * ENNReal.ofReal (envelope dep p r (N+1))) := by
    refine (ENNReal.measurable_ofReal.comp (hf.comp measurable_fst)).mul ?_
    exact measurable_envelope dep r (N+1)
  have hv := (mul_pos dep.rate_pos (Real.exp_pos κ)).le
  rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
  refine add_le_add ?_ le_rfl
  rw [unifiedMeasure,lintegral_prod _ hm.aemeasurable]
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold envelope
  simp_rw [outputEnvelope_mean_nat _ hv N]
  rw [lintegral_mul_const _
    (show Measurable (fun x => ENNReal.ofReal (f x)) from ENNReal.measurable_ofReal.comp hf)]
  exact mul_le_mul_left ha _

private theorem rate
    (cost : UnifiedSpace H R → Fin R → ℕ → ℝ≥0∞)
    (f : Fin R → HyperSpace H R → ℝ) (a b : ℝ)
    (hf : ∀ r, Measurable (f r))
    (ha : ∀ r, ∫⁻ θ, ENNReal.ofReal (f r θ) ∂hyperMeasure ≤ ENNReal.ofReal a)
    (hb : ∀ p r {t : Time}, 0 < t →
      ∑ k ∈ range (speakerSampleCount dep p r t), cost p r k ≤
        ENNReal.ofReal (f r p.1) * ENNReal.ofReal (envelope dep p r t) + ENNReal.ofReal b) :
    longRun (fun T => ∫⁻ p, (unifiedWorld dep p).accruedOutputs (cost p) T ∂unifiedMeasure) ≤
      ENNReal.ofReal a * ENNReal.ofReal V := by
  by_cases hz : R = 0
  · subst R
    simp [World.accruedOutputs,longRun]
  have hR0 := (Nat.cast_ne_zero (R := ℝ≥0∞)).mpr hz
  refine longRun_le_of_nat_bound (fun _ _ h => lintegral_mono fun p =>
    (unifiedWorld dep p).accruedOutputs_monotone (cost p) h)
    (C := ENNReal.ofReal a * ENNReal.ofReal (outputIntercept V) + ENNReal.ofReal b)
    (by finiteness) fun N => ?_
  have hp (p : UnifiedSpace H R) := sum_le_sum (s := univ) fun r _ =>
    hb p r (by positivity : (0:ℝ) < N+1)
  refine (lintegral_mono (g := fun p => (R : ℝ≥0∞)⁻¹ * ∑ r,
    (ENNReal.ofReal (f r p.1) * ENNReal.ofReal (envelope dep p r (N+1)) + ENNReal.ofReal b))
    fun p => ?_).trans ?_
  · rw [World.accruedOutputs_eq_sum _ _ (fun r => exists_out_ge dep p r _)]
    exact mul_le_mul_right (hp p) _
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hR0)]
  have hm (r : Fin R) : Measurable (fun p : UnifiedSpace H R =>
      ENNReal.ofReal (f r p.1) * ENNReal.ofReal (envelope dep p r (N+1)) + ENNReal.ofReal b) := by
    refine Measurable.add (Measurable.mul
      (ENNReal.measurable_ofReal.comp ((hf r).comp measurable_fst)) ?_) measurable_const
    exact measurable_envelope dep r (N+1)
  rw [lintegral_finsetSum _ (fun r _ => hm r)]
  refine (mul_le_mul_right (sum_le_sum fun r _ =>
    envelope_mean dep r N (b := b) (hf r) (ha r)) _).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
    ENNReal.inv_mul_cancel hR0 (ENNReal.natCast_ne_top R),one_mul,mul_add,← mul_assoc,add_assoc]

open Unisono.Spec.TraceObjectives (square speedChangeSq)
variable (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)
local notation "S" => unifiedTightSolution dep la c kn
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "D" => tightPaceCap dep la c kn
local notation "u" => TightKnobs.speedBound kn
local notation "fc" => paceFactor dep.rate D
local notation "fw" => driftFactor u

omit [DecidableEq H] [TimingSupport pop] in
private theorem formula :
    carriedRoughRate cfg tp = (fc + 5*fw*Real.sqrt (wanderPairSq : ℝ)) * V := by
  let q := fun n : ℕ => (n : ℝ)
  change (dep.rate * Real.exp (q 5 * maxClockLogRateK) *
    square (min (u+u) ((tp).playout.gain * (u+u))) +
    q 5 * (q 4 * Real.sqrt (speedChangeSq u) * (1+u) * Real.exp (q 4 * maxClockLogRateK)) *
    Real.sqrt (wanderPairSq : ℝ)) * (dep.rate * Real.exp maxClockLogRateK) = _
  rw [← two_mul u,maxClockLogRateK_eq]
  have hsq (x : ℝ) : square x = x^2 := (sq _).symm
  norm_num only [hsq,q,Nat.cast_ofNat]
  rfl

variable (kn) in
/-- Physical speed-change energy per second, before applying the user's
roughness weight. This is the same scalar kernel as the evaluator. -/
def roughRate : ℝ := carriedRoughRate cfg tp

variable [Fintype H]

include hk in
/-- Speed change on the *entire* playback, including pairs of speeds
separated by arbitrarily many rejected commands or late callbacks.
Only one outstanding pair remains at the horizon. Its cost vanishes
after averaging. No delivery probability or reset frequency is assumed. -/
theorem longRun_roughness_le :
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
      let w := unifiedWorld dep p
      w.accruedOutputs (w.roughnessCost ((S).plays w la)) T ∂unifiedMeasure) ≤
      ENNReal.ofReal (roughRate dep la c kn) := by
  unfold roughRate
  have ha : 0 ≤ fc := mul_nonneg (mul_pos dep.rate_pos (Real.exp_pos _)).le (sq_nonneg _)
  have hb : 0 ≤ 5 * fw := mul_nonneg (by norm_num) (drift_nonneg hk.speedBound_nonneg)
  rw [formula dep la c, ENNReal.ofReal_mul (add_nonneg ha (mul_nonneg hb (Real.sqrt_nonneg _)))]
  refine rate dep _ (fun r θ => fc + 5 * fw * wander dep r θ) _
    (unifiedJumpRoughCap dep u) (fun r => ?_) (fun r => ?_)
    (fun p r => rough_prefix dep la c hk p r)
  · exact measurable_const.add (measurable_const.mul
      ((measurable_deviceLip dep none).add (measurable_deviceLip dep (some (dep.device r)))))
  · simp_rw [ENNReal.ofReal_add ha (mul_nonneg hb (wander_nonneg dep r _)),
      ENNReal.ofReal_mul hb]
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [ENNReal.ofReal_add ha (mul_nonneg hb (Real.sqrt_nonneg _)),ENNReal.ofReal_mul hb]
    exact add_le_add le_rfl (mul_le_mul_right (mean_wander dep r) _)

omit [Fintype H] in
include hk in
/-- A fallback ceiling for actual misses, counting silent outputs and
additional skipped source frames. This alone cannot exclude silence. -/
theorem longRun_missed_le :
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
      let w := unifiedWorld dep p
      w.accruedOutputs (fun r k => (missedAt ((S).plays w la r) k : ℝ≥0∞)) T ∂unifiedMeasure) ≤
      ENNReal.ofReal V + ENNReal.ofReal V := by
  refine (rate dep _ (fun _ _ => 2) 2 1 (fun _ => measurable_const)
    (fun _ => by simp) (fun p r => missed_prefix dep la c hk p r)).trans_eq ?_
  rw [ENNReal.ofReal_ofNat,two_mul]

local notation "W" p:max => unifiedWorld dep p
local notation "F" p:max => CodedSolution.plays (S) (unifiedWorld dep p) la
local notation "A" => roughRate dep la c kn

private theorem measurable_missed (t : Time) :
    Measurable (fun p => serviceCost c (W p) (F p) t) := by
  have h := (serviceExcess_measurable dep la c (kn := kn) t).add (measurable_callbackValue dep c t)
  have he : serviceExcess dep la c (kn := kn) t + callbackValue dep c t =
      fun p => serviceCost c (W p) (F p) t :=
    funext fun p => tsub_add_cancel_of_le (callbackValue_le dep la c (S) t p)
  exact he ▸ h

variable (kn) in
/-- Long-run weighted cost of the receiver's missed samples, including
the additional skips beyond already silent slots. -/
def missedRate : ℝ≥0∞ :=
  longRun fun t => ∫⁻ p, serviceCost c (W p) (F p) t ∂unifiedMeasure

include hk in
/-- Apply the all-step speed bound once, leaving the true miss bill
available for an independent coverage or prediction estimate. -/
theorem controller_le {a : ℝ≥0∞} (ht : TimingBound dep la c kn a) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    a + (c.roughness * ENNReal.ofReal A + missedRate dep la c kn) := by
  obtain ⟨f,hm,hf,hr⟩ := ht
  let rough := fun t p => (W p).accruedOutputs ((W p).roughnessCost (F p)) t
  have h : (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
      longRun (fun t => ∫⁻ p, f t p + (c.roughness * rough t p + serviceCost c (W p) (F p) t)
        ∂unifiedMeasure) := by
    refine limsup_le_limsup (Eventually.of_forall fun t =>
      ENNReal.div_le_div_right (lintegral_mono fun p => ?_) _)
    rw [World.accruedCost,add_assoc]
    exact add_le_add (hf p t) le_rfl
  simp only [lintegral_add_left (hm _),lintegral_add_right _ (measurable_missed dep la c (kn := kn) _),
    lintegral_const_mul' _ _ ENNReal.coe_ne_top] at h
  exact h.trans ((longRun_add_le _ _).trans (add_le_add hr ((longRun_add_le _ _).trans
    (add_le_add ((longRun_const_mul_le ENNReal.coe_ne_top _).trans
      (mul_le_mul_right (longRun_roughness_le dep la c hk) _)) le_rfl))))

omit [Fintype H] in
include hk in
theorem missedRate_le :
    missedRate dep la c kn ≤ c.missed * ENNReal.ofReal V + c.missed * ENNReal.ofReal V := by
  unfold missedRate serviceCost
  simp_rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  rw [← mul_add]
  exact (longRun_const_mul_le ENNReal.coe_ne_top _).trans
    (mul_le_mul_right (longRun_missed_le dep la c hk) _)

variable (kn) in
/-- A coarse finiteness bound using the full clock envelope for both
output slots and skipped frames. -/
def upper (pairs : ℕ) : ℝ≥0∞ :=
  admittedTimingRate dep la c kn pairs +
    (c.roughness * ENNReal.ofReal A +
      (c.missed * ENNReal.ofReal V + c.missed * ENNReal.ofReal V))

include hk in
theorem controller_le_upper (pairs : ℕ) (hR : 0 < R) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤ upper dep la c kn pairs :=
  (controller_le dep la c hk (probeTiming_bounds dep la c hk pairs hR)).trans
    (add_le_add (probeTimingRate_le dep la c kn pairs)
      (add_le_add le_rfl (missedRate_le dep la c hk)))

local notation "C" => EvalWeights.ofWeights c

variable (kn) in
/-- The evaluator takes the least of three analytic bounds on the
same controller. Even the new one still allows both a silent output
and a full source skip on every clock tick. -/
def evaluated (pairs : ℕ) (x : ℝ) : ℝ≥0∞ :=
  min (ENNReal.ofReal (min (coarseRate dep.rate u (frameDrain cfg tp) C x)
    (timingRate cfg tp C Real.pi pairs))) (upper dep la c kn pairs)

include hk in
theorem controller_le_evaluated (pairs : ℕ) (hR : 0 < R) {x : ℝ} (hx : 0 < x) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤ evaluated dep la c kn pairs x := by
  rw [evaluated,ENNReal.ofReal_min]
  exact le_min (le_min (controller_le_coarseRate dep la c hk hx)
    (controller_le_timingRate dep la c hk pairs hR)) (controller_le_upper dep la c hk pairs hR)

include hk in
theorem twice_silence_le_evaluated (pairs : ℕ) (hR : 0 < R) (x : ℝ) :
    2 * (CodedSolution.silence : CodedSolution H R Unit).avgExpectedCost unifiedMeasure
      (unifiedWorld dep) la c ≤ evaluated dep la c kn pairs x := by
  refine le_min (twice_silence_le_upper dep la c hk pairs hR x) (le_add_left (le_add_left ?_))
  have h := unified_silence_avgExpectedCost_le dep la c
  rw [mul_assoc,ENNReal.ofReal_mul c.missed.coe_nonneg,ENNReal.ofReal_coe_nnreal] at h
  rw [two_mul]
  exact add_le_add h h

include hk in
/-- Bound the full Bellman loss at every clipping level. The floor
comes from the network and the devices and is subtracted only once. -/
theorem allLosses_le (pairs : ℕ) (clip : ℝ≥0) (hR : 0 < R) {x z : ℝ} (hx : 0 < x)
    (hz : z ∈ Set.Icc (0 : ℝ) (captureCap u C)) :
    limsup (fun n => allLosses dep la c clip n hk (senderLoss dep la c clip n hk)) atTop ≤
      evaluated dep la c kn pairs x - deviceFloor dep la c u z pairs := by
  have h := (deviceFloor_add_allLosses_le dep la c hk clip hR hz pairs).trans
    (controller_le_evaluated dep la c hk pairs hR hx)
  exact ENNReal.le_sub_of_add_le_left
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (((le_add_right le_rfl).trans h).trans (min_le_left ..))) h

end Average

end Unisono.Solutions.Tight.Bellman.Pace
