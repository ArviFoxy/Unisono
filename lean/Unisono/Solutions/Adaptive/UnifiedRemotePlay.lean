/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedTailBound
public import Unisono.Solutions.Adaptive.UnifiedEstRun
public import Unisono.Solutions.Adaptive.UnifiedTransportBound
public import Unisono.Solutions.Adaptive.UnifiedRegimes
public import Unisono.Solutions.Adaptive.AlgorithmPlayoutBridge
public import Unisono.Solutions.Adaptive.AlgorithmCodedDelivery
public import Unisono.Solutions.Optimal.ExactLaplacian

/-!
# Closed-Loop Multi-Host Remote-Speaker Playout Liveness and Blind Graph-BLUE Energy Bounds

Proves closed-loop remote-speaker (`dep.host r ≠ dep.sender`) playout liveness and direct-RTT
blind Graph-BLUE bounds for `unifiedSolution` on `UnifiedWorld` over finite `Deployment H R`:
1. Grounded-Laplacian energy inequality, direct-RTT bounds, `unifiedOffsetFromSender_err_le`.
2. `ready` monotonicity, `excess` bounds, `gateSends` non-drop, ping-pong-sync, remote `held`.
3. Environment-free `RemotePlayContract` + witness and `unifiedSolution_remote_plays_of_good`.
4. Wired-LAN Graph-BLUE bound, `(6, 4)` MDS-FEC `< 1 / 10000`, and `< 1 / 16` remote failure bound.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Solutions.Adaptive
open Unisono.Solutions.Optimal.V2
open Unisono.Solutions.Optimal.ExactLaplacian

variable {H : Type} {R : ℕ}

/-! ## Section 1: Grounded-Laplacian energy inequality for `blindBlueSolve` -/

section BlindBlueEnergy

/-- An edge table has no opposite-direction duplicates on distinct endpoints. -/
def AntisymmEdges {K : Type} (edges : List (H × H × EdgeEst K)) : Prop :=
  ∀ x ∈ edges, ∀ y ∈ edges, x.1 ≠ x.2.1 → ¬ (x.1 = y.2.1 ∧ x.2.1 = y.1)

theorem antisymmEdges_nil {K : Type} : AntisymmEdges (H := H) (K := K) [] :=
  fun _ hx => nomatch hx

theorem antisymmEdges_filter {K : Type} {edges : List (H × H × EdgeEst K)}
    (h : AntisymmEdges edges) (q : H × H × EdgeEst K → Bool) :
    AntisymmEdges (edges.filter q) :=
  fun x hx y hy hne => h x (List.mem_of_mem_filter hx) y (List.mem_of_mem_filter hy) hne

theorem antisymmEdges_freshEdges {K : Type} [Sub K] [LinearOrder K]
    {edges : List (H × H × EdgeEst K)} (h : AntisymmEdges edges) (adaptTime now : K) :
    AntisymmEdges (freshEdges adaptTime now edges) :=
  antisymmEdges_filter h _

theorem antisymmEdges_setEdge [DecidableEq H] {K : Type} {edges : List (H × H × EdgeEst K)}
    (h : AntisymmEdges edges) (u v : H) (e : EdgeEst K) :
    AntisymmEdges (setEdge edges u v e) := by
  intro x hx y hy hne hrev; unfold setEdge at hx hy
  rcases List.mem_append.mp hx with hx1 | hx2 <;> rcases List.mem_append.mp hy with hy1 | hy2
  · exact h x (List.mem_of_mem_filter hx1) y (List.mem_of_mem_filter hy1) hne hrev
  · simp only [List.mem_singleton] at hy2; subst hy2
    have hnf := (List.mem_filter.mp hx1).2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_or] at hnf; exact hnf.2 hrev
  · simp only [List.mem_singleton] at hx2; subst hx2
    have hnf := (List.mem_filter.mp hy1).2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_or] at hnf
    exact hnf.2 ⟨hrev.2.symm, hrev.1.symm⟩
  · simp only [List.mem_singleton] at hx2 hy2; subst hx2; subst hy2; exact hne hrev.1

private theorem unifiedStepHost_fields_inv [DecidableEq H] (cfg : UnifiedConfig H R ℝ)
    (up : UnifiedParams ℝ) (h : H) (st : UnifiedState H R ℝ) (e : HostEvent H R ℝ) :
    let st' := (unifiedStepHost Nat.floor Int.floor cfg up h st e).1
    (AntisymmEdges st.edges → AntisymmEdges st'.edges)
      ∧ (st'.held = match e.obs with
          | .handed frames _ => addHeld up.base.cacheCap st.held (frames.map Prod.fst)
          | .received _ _ brought _ => addHeld up.base.cacheCap st.held brought
          | .asked _ _ _ => st.held | .timer => st.held)
      ∧ ((st'.ready = st.ready ∧ st'.sync = st.sync)
          ∨ ∃ info, st'.ready = (unifiedApplySync up.knobs.latGrid st info).ready
              ∧ st'.sync = (unifiedApplySync up.knobs.latGrid st info).sync) := by
  rcases e with ⟨now, obs⟩; unfold unifiedStepHost; dsimp only
  set st0 := if st.ticking then st else { st with epochStart := now }
  have h0 : st0.edges = st.edges ∧ st0.held = st.held
      ∧ st0.ready = st.ready ∧ st0.sync = st.sync := by
    dsimp only [st0]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hE0, hH0, hR0, hS0⟩ := h0
  have hAS : ∀ b info,
      let st' :=
        unifiedApplySync up.knobs.latGrid { st0 with held := addHeld up.base.cacheCap st0.held b }
          info
      (AntisymmEdges st.edges → AntisymmEdges st'.edges)
        ∧ st'.held = addHeld up.base.cacheCap st.held b
        ∧ (st'.ready = (unifiedApplySync up.knobs.latGrid st info).ready
            ∧ st'.sync = (unifiedApplySync up.knobs.latGrid st info).sync) := fun b info => by
    unfold unifiedApplySync; dsimp only; rw [hE0, hH0, hR0, hS0]
    split_ifs <;> exact ⟨id, rfl, rfl, rfl⟩
  cases obs with
  | handed _ _ => exact ⟨fun hA => by simpa [unifiedStepHanded, hE0] using hA,
      by simp [unifiedStepHanded, hH0], Or.inl ⟨by simp [unifiedStepHanded, hR0],
        by simp [unifiedStepHanded, hS0]⟩⟩
  | asked _ _ _ => exact ⟨fun hA => by simpa [unifiedStepAsked, hE0] using hA,
      by simp [unifiedStepAsked, hH0], Or.inl ⟨by simp [unifiedStepAsked, hR0],
        by simp [unifiedStepAsked, hS0]⟩⟩
  | timer =>
      unfold unifiedStepTimer; by_cases hh : h = cfg.sender <;> simp only [hh, ↓reduceIte]
      · exact ⟨fun hA => antisymmEdges_freshEdges (hE0 ▸ hA) _ _, hH0, Or.inl ⟨hR0, hS0⟩⟩
      · exact ⟨fun hA => hE0 ▸ hA, hH0, Or.inl ⟨hR0, hS0⟩⟩
  | received origin contents brought _ =>
      have hId : (AntisymmEdges st.edges → AntisymmEdges st0.edges)
          ∧ addHeld up.base.cacheCap st0.held brought = addHeld up.base.cacheCap st.held brought
          ∧ ((st0.ready = st.ready ∧ st0.sync = st.sync)
              ∨ ∃ info, st0.ready = (unifiedApplySync up.knobs.latGrid st info).ready
                  ∧ st0.sync = (unifiedApplySync up.knobs.latGrid st info).sync) :=
        ⟨fun hA => hE0 ▸ hA, by rw [hH0], Or.inl ⟨hR0, hS0⟩⟩
      unfold unifiedStepReceived; dsimp only; cases contents with
      | ping _ => dsimp only; split_ifs <;> exact hId
      | edgeReport _ _ =>
          dsimp only; split_ifs
          · exact ⟨fun hA => antisymmEdges_setEdge (hE0 ▸ hA) _ _ _, by rw [hH0], Or.inl ⟨hR0, hS0⟩⟩
          · exact hId
      | pong _ _ _ =>
          unfold unifiedReceivePong; dsimp only; by_cases hh : h = cfg.sender <;>
            simp only [hh, ↓reduceIte]
          · cases unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds up.knobs.slopePenFrac
              up.base now _ with
            | none => exact hId
            | some _ => exact ⟨fun hA => antisymmEdges_setEdge (hE0 ▸ hA) _ _ _,
                by rw [hH0], Or.inl ⟨hR0, hS0⟩⟩
          · split_ifs <;> exact hId
      | sync info =>
          dsimp only; split_ifs; · exact hId
          · obtain ⟨h1, h2, h3⟩ := hAS brought info; exact ⟨h1, h2, Or.inr ⟨info, h3⟩⟩
      | audio _ _ _ _ _ info =>
          dsimp only; split_ifs; · exact hId
          · unfold unifiedReceiveAudio; dsimp only
            obtain ⟨h1, h2, h3⟩ := hAS brought info; exact ⟨h1, h2, Or.inr ⟨info, h3⟩⟩
      | feedback _ _ _ =>
          dsimp only; split_ifs <;>
            exact ⟨fun hA => by simpa [unifiedReceiveFeedback, hE0] using hA,
              by simp [unifiedReceiveFeedback, hH0],
              Or.inl ⟨by simp [unifiedReceiveFeedback, hR0], by simp [unifiedReceiveFeedback, hS0]⟩⟩

/-- `unifiedStepHost` unconditionally preserves `AntisymmEdges st.edges`. -/
theorem unifiedStepHost_antisymmEdges [DecidableEq H] (cfg : UnifiedConfig H R ℝ)
    (up : UnifiedParams ℝ) (h : H) (st : UnifiedState H R ℝ) (e : HostEvent H R ℝ)
    (hA : AntisymmEdges st.edges) :
    AntisymmEdges (unifiedStepHost Nat.floor Int.floor cfg up h st e).1.edges :=
  (unifiedStepHost_fields_inv cfg up h st e).1 hA

private theorem runUnifiedHostStep_append [DecidableEq H] (cfg : UnifiedConfig H R ℝ)
    (up : UnifiedParams ℝ) (h : H) (vs : List (HostEvent H R ℝ)) (e : HostEvent H R ℝ) :
    runUnifiedHostStep Nat.floor Int.floor cfg up h (vs ++ [e])
      = unifiedStepHost Nat.floor Int.floor cfg up h
          (runUnifiedHostStep Nat.floor Int.floor cfg up h vs).1 e := by
  unfold runUnifiedHostStep; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem unifiedHostStateAt_succ_cases [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+)
    (h : H) (m : ℕ) :
    unifiedHostStateAt dep lookahead c u knobs w la h (m + 1)
      = unifiedHostStateAt dep lookahead c u knobs w la h m
    ∨ ∃ obs, unifiedHostStateAt dep lookahead c u knobs w la h (m + 1)
      = (unifiedStepHost Nat.floor Int.floor (UnifiedConfig.ofDeployment dep)
          (paramsOfDeployment dep lookahead c u knobs) h
          (unifiedHostStateAt dep lookahead c u knobs w la h m)
          (toHostEvent ⟨(w.clock h).read
            ((unifiedSolution dep lookahead c u knobs).eventTime w la m), obs⟩)).1
      := by
  obtain ⟨h₀, obs, hv, -, -⟩ :=
    states_succ_cases (unifiedSolution dep lookahead c u knobs) w la m
  by_cases hh : h = h₀
  · subst hh; refine Or.inr ⟨obs, ?_⟩; unfold unifiedHostStateAt
    rw [hv, Function.update_self, List.map_append, List.map_singleton, runUnifiedHostStep_append]
  · exact Or.inl (by unfold unifiedHostStateAt; rw [hv, Function.update_of_ne hh])

/-- `AntisymmEdges` holds at every step and every host of `unifiedSolution`. -/
theorem unifiedHostStateAt_antisymmEdges [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+) (h : H) (n : ℕ) :
    AntisymmEdges
      (unifiedHostStateAt dep lookahead c u knobs w la h n).edges := by
  induction n with
  | zero => exact antisymmEdges_nil
  | succ m ih =>
      rcases unifiedHostStateAt_succ_cases _ _ _ _ _ w la h m with heq | ⟨_, heq⟩
      · exact heq ▸ ih
      · rw [heq]; exact unifiedStepHost_antisymmEdges _ _ _ _ _ ih

/-- Every `Deployment H R` has `CoversNonSender (UnifiedConfig.ofDeployment dep).remotes
(UnifiedConfig.ofDeployment dep).sender`. -/
theorem coversNonSender_of_deployment [DecidableEq H] (dep : Deployment H R) :
    CoversNonSender (UnifiedConfig.ofDeployment dep).remotes
      (UnifiedConfig.ofDeployment dep).sender where
  nodup := (List.nodup_dedup _).filter _
  sender_not_mem hm := by simpa using (List.mem_filter.mp hm).2
  mem_of_ne h hne := List.mem_filter.mpr ⟨by
    unfold UnifiedConfig.hosts; rw [List.mem_dedup]
    rcases dep.hosts_covered h with rfl | ⟨r, rfl⟩
    · exact absurd rfl hne
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩),
    by simp [hne]⟩

private theorem edgeLookup_mem [DecidableEq H] {K : Type} [Neg K]
    {edges : List (H × H × EdgeEst K)} {u v : H} {e : EdgeEst K}
    (hl : edgeLookup edges u v = some e) :
    (u, v, e) ∈ edges ∨ ∃ e', (v, u, e') ∈ edges ∧ e = e'.reverse := by
  unfold edgeLookup at hl
  cases h1 : edges.find? (fun x => decide (x.1 = u ∧ x.2.1 = v)) with
  | some x =>
      rw [h1] at hl; simp only [Option.some.injEq] at hl
      rcases x with ⟨x1, x2, xe⟩
      obtain ⟨rfl, rfl⟩ : x1 = u ∧ x2 = v := by simpa using List.find?_some h1
      subst hl; exact Or.inl (List.mem_of_find?_eq_some h1)
  | none =>
      rw [h1] at hl; cases h2 : edges.find? (fun x => decide (x.1 = v ∧ x.2.1 = u)) with
      | none => rw [h2] at hl; simp at hl
      | some x =>
          rw [h2] at hl; simp only [Option.map_some, Option.some.injEq] at hl
          rcases x with ⟨x1, x2, xe⟩
          obtain ⟨rfl, rfl⟩ : x1 = v ∧ x2 = u := by simpa using List.find?_some h2
          exact Or.inr ⟨xe, List.mem_of_find?_eq_some h2, hl.symm⟩

private theorem edgeLookup_swap_of_antisymm [DecidableEq H] {K : Type} [InvolutiveNeg K]
    {edges : List (H × H × EdgeEst K)} (hA : AntisymmEdges edges) {u v : H} (huv : u ≠ v) :
    edgeLookup edges v u = (edgeLookup edges u v).map EdgeEst.reverse := by
  unfold edgeLookup
  cases h1 : edges.find? (fun x => decide (x.1 = u ∧ x.2.1 = v)) with
  | some x =>
      have hp : x.1 = u ∧ x.2.1 = v := by simpa using List.find?_some h1
      rw [List.find?_eq_none.mpr fun y hy => by
        simp only [decide_eq_true_eq]; intro hyP
        exact hA x (List.mem_of_find?_eq_some h1) y hy (by rw [hp.1, hp.2]; exact huv)
          ⟨by rw [hp.1, hyP.2], by rw [hp.2, hyP.1]⟩]; rfl
  | none =>
      cases edges.find? (fun y => decide (y.1 = v ∧ y.2.1 = u)) with
      | none => simp
      | some y => cases y.2.2; simp [EdgeEst.reverse]

private theorem edgeEst_reverse_offsetAt (e : EdgeEst ℝ) (now : ℝ) :
    e.reverse.offsetAt now = -e.offsetAt now := by
  unfold EdgeEst.reverse EdgeEst.offsetAt; dsimp only; ring

theorem edgeLookup_setEdge_self [DecidableEq H] {K : Type} [Neg K]
    (edges : List (H × H × EdgeEst K)) (u v : H) (e : EdgeEst K) :
    edgeLookup (setEdge edges u v e) u v = some e := by
  unfold edgeLookup setEdge
  have hnone : (edges.filter fun x =>
      !decide ((x.1 = u ∧ x.2.1 = v) ∨ (x.1 = v ∧ x.2.1 = u))).find?
      (fun x => decide (x.1 = u ∧ x.2.1 = v)) = none :=
    List.find?_eq_none.mpr fun x hx => by
      have hnf := (List.mem_filter.mp hx).2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_or] at hnf; simp [hnf.1]
  rw [List.find?_append, hnone]; simp

private theorem sum_mul_lapRhs_commRing {E K : Type*} [Fintype H] [DecidableEq H] [Fintype E]
    [CommRing K] (src tgt : E → H) (w y : E → K) (ψ : H → K) :
    ∑ v : H, ψ v * lapRhs src tgt w y v = ∑ e : E, w e * y e * (ψ (tgt e) - ψ (src e)) := by
  unfold lapRhs; simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun v e => ψ v * if tgt e = v then w e * y e else 0),
    Finset.sum_comm (f := fun v e => ψ v * if src e = v then w e * y e else 0)]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **Grounded-Laplacian energy inequality (`exactGraphBlue_energy_le`):**
for ANY finite connected nonnegative-weight host graph, `err := exactGraphBlue ... - φ` satisfies
`∑ (u, v), w u v * (err v - err u)² ≤ ∑ (u, v), w u v * (a u v - (φ v - φ u))²`. -/
theorem exactGraphBlue_energy_le [Fintype H] [DecidableEq H] {nonSender : List H} {sender : H}
    (hc : CoversNonSender nonSender sender) {w : H → H → ℝ} (hw0 : ∀ u v, 0 ≤ w u v)
    (hconn : ∀ v : H, Relation.ReflTransGen (fun u v => 0 < w u v ∨ 0 < w v u) sender v)
    (a : H → H → ℝ) {φ : H → ℝ} (hφ0 : φ sender = 0) :
    let x := exactGraphBlue nonSender sender w a
    let err : H → ℝ := fun v => x v - φ v
    (∑ e : H × H, w e.1 e.2 * (err e.2 - err e.1) ^ 2)
      ≤ ∑ e : H × H, w e.1 e.2 * (a e.1 e.2 - (φ e.2 - φ e.1)) ^ 2 := by
  intro x err
  obtain ⟨hx0, hx_eq⟩ := exactGraphBlue_spec hc (fun u v _ => hw0 u v) hconn a
  have herr0 : err sender = 0 := by dsimp only [err, x]; rw [hx0, hφ0, sub_self]
  let W : H × H → ℝ := fun e => w e.1 e.2
  let δ : H × H → ℝ := fun e => a e.1 e.2 - (φ e.2 - φ e.1)
  have hsub : ∀ (P : H × H → Prop) [DecidablePred P] (f g : H × H → ℝ),
      (∑ e : H × H, if P e then W e * (f e - g e) else 0)
        = (∑ e : H × H, if P e then W e * f e else 0)
          - ∑ e : H × H, if P e then W e * g e else 0 := fun P _ f g => by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
  have hnorm : ∀ v : H, err v * lapApply Prod.fst Prod.snd W err v
      = err v * lapRhs Prod.fst Prod.snd W δ v := fun v => by
    by_cases hv : v = sender
    · subst hv; rw [herr0, zero_mul, zero_mul]
    · congr 1
      have hlin : lapApply Prod.fst Prod.snd W err v
          = lapApply Prod.fst Prod.snd W x v - lapApply Prod.fst Prod.snd W φ v := by
        unfold lapApply; dsimp only [err]
        simp_rw [show ∀ e : H × H, (x e.2 - φ e.2) - (x e.1 - φ e.1)
          = (x e.2 - x e.1) - (φ e.2 - φ e.1) from fun _ => by ring]
        rw [hsub (fun e => e.2 = v), hsub (fun e => e.1 = v)]; ring
      have hrhs : lapRhs Prod.fst Prod.snd W δ v
          = lapRhs Prod.fst Prod.snd W (fun e => a e.1 e.2) v
            - lapApply Prod.fst Prod.snd W φ v := by
        unfold lapRhs lapApply; dsimp only [δ]
        rw [hsub (fun e => e.2 = v), hsub (fun e => e.1 = v)]; ring
      rw [hlin, hrhs, hx_eq v hv]
  have henergy : (∑ e : H × H, W e * (err e.2 - err e.1) ^ 2)
      = ∑ e : H × H, W e * δ e * (err e.2 - err e.1) := by
    rw [show (∑ e : H × H, W e * (err e.2 - err e.1) ^ 2)
          = ∑ v : H, err v * lapApply Prod.fst Prod.snd W err v by
        rw [sum_mul_lapApply_commRing]; exact Finset.sum_congr rfl fun _ _ => by ring,
      ← sum_mul_lapRhs_commRing Prod.fst Prod.snd W δ err]
    exact Finset.sum_congr rfl fun v _ => hnorm v
  have hamgm : (∑ e : H × H, W e * δ e * (err e.2 - err e.1))
      ≤ (1 / 2) * (∑ e : H × H, W e * (err e.2 - err e.1) ^ 2)
        + (1 / 2) * (∑ e : H × H, W e * (δ e) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun e _ => by
      have hw : 0 ≤ W e := hw0 e.1 e.2; nlinarith [sq_nonneg ((err e.2 - err e.1) - δ e)]
  linarith

private theorem blindBlue_pairRtt_core [Fintype H] [DecidableEq H]
    (cfg : UnifiedConfig H R ℝ) (p : ProtocolParams ℝ) (edges : List (H × H × EdgeEst ℝ))
    (now : ℝ) (hc : CoversNonSender cfg.remotes cfg.sender) (hrtt : 0 < p.rttFloor)
    (hA : AntisymmEdges (freshEdges p.adaptTime now edges))
    (hconn : ∀ v : H, Relation.ReflTransGen
      (fun u v => u ≠ v ∧ (edgeLookup (freshEdges p.adaptTime now edges) u v).isSome)
      cfg.sender v)
    (valOf : EdgeEst ℝ → ℝ) (hval_rev : ∀ e : EdgeEst ℝ, valOf e.reverse = -valOf e)
    {φ : H → ℝ} (hφ0 : φ cfg.sender = 0) {α : ℝ} (hα : 0 ≤ α)
    (hedge : ∀ u v e, (u, v, e) ∈ freshEdges p.adaptTime now edges → u ≠ v →
      |valOf e - (φ v - φ u)| ≤ α * max p.rttFloor e.minRtt)
    {h₁ h₂ : H} {R_12 : ℝ}
    (hpair : h₁ = h₂ ∨ ∃ e_12,
      edgeLookup (freshEdges p.adaptTime now edges) h₁ h₂ = some e_12 ∧ e_12.minRtt ≤ R_12) :
    let active := freshEdges p.adaptTime now edges
    let w : H → H → ℝ := fun u v =>
      if u = v then 0 else ((edgeLookup active u v).map fun e =>
        measuredEdgeWeight p.rttFloor e.minRtt).getD 0
    let a : H → H → ℝ := fun u v => ((edgeLookup active u v).map valOf).getD 0
    |(exactGraphBlue cfg.remotes cfg.sender w a h₂ - exactGraphBlue cfg.remotes cfg.sender w a h₁)
        - (φ h₂ - φ h₁)|
      ≤ α * Real.sqrt (active.length : ℝ) * max p.rttFloor R_12 := by
  intro active w a
  have hw0 : ∀ u v, 0 ≤ w u v := blindBlueSolve_weight_nonneg p edges now hrtt
  have hw_conn : ∀ v : H, Relation.ReflTransGen (fun u v => 0 < w u v ∨ 0 < w v u) cfg.sender v :=
    fun v => (hconn v).head_induction_on Relation.ReflTransGen.refl fun hstep _ ih => by
      obtain ⟨hne, hsome⟩ := hstep; obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hsome
      refine Relation.ReflTransGen.head (Or.inl ?_) ih
      simp only [w, active, hne, ↓reduceIte, he, Option.map_some, Option.getD_some]
      exact measuredEdgeWeight_pos hrtt e.minRtt
  have hmax_pos : 0 < max p.rttFloor R_12 := lt_of_lt_of_le hrtt (le_max_left _ _)
  by_cases hh : h₁ = h₂
  · subst hh; simp only [sub_self, abs_zero]; positivity
  · obtain ⟨e_12, h12, hR_12⟩ := hpair.resolve_left hh
    set x := exactGraphBlue cfg.remotes cfg.sender w a
    have henergy := exactGraphBlue_energy_le hc hw0 hw_conn a hφ0
    let S : Finset (H × H) := Finset.univ.filter fun e =>
      e.1 ≠ e.2 ∧ (edgeLookup active e.1 e.2).isSome
    have hS_card : S.card ≤ 2 * active.length := by
      let E_dir : Finset (H × H) := (active.map fun e => (e.1, e.2.1)).toFinset
      have hsub : S ⊆ E_dir ∪ E_dir.image Prod.swap := fun e he => by
        obtain ⟨_, hsome⟩ := (Finset.mem_filter.mp he).2
        obtain ⟨est, hest⟩ := Option.isSome_iff_exists.mp hsome
        rcases edgeLookup_mem hest with hm | ⟨est', hm, _⟩
        · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hm, rfl⟩))
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨(e.2, e.1), List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hm, rfl⟩), rfl⟩)
      have hE : E_dir.card ≤ active.length := (List.toFinset_card_le _).trans (by simp)
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have : (E_dir.image Prod.swap).card ≤ E_dir.card := Finset.card_image_le
      omega
    have hrhs_le : (∑ e : H × H, w e.1 e.2 * (a e.1 e.2 - (φ e.2 - φ e.1)) ^ 2)
        ≤ 2 * (active.length : ℝ) * α ^ 2 := by
      have hsum_eq : (∑ e : H × H, w e.1 e.2 * (a e.1 e.2 - (φ e.2 - φ e.1)) ^ 2)
          = ∑ e ∈ S, w e.1 e.2 * (a e.1 e.2 - (φ e.2 - φ e.1)) ^ 2 := by
        symm; refine Finset.sum_subset (Finset.subset_univ S) fun e _ hneS => ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hneS
        by_cases hdiag : e.1 = e.2
        · simp [w, hdiag]
        · simp [w, hdiag, Option.not_isSome_iff_eq_none.mp (hneS hdiag)]
      rw [hsum_eq]; refine (Finset.sum_le_sum (g := fun _ => α ^ 2) fun e he => ?_).trans ?_
      · obtain ⟨hne, hsome⟩ := (Finset.mem_filter.mp he).2
        obtain ⟨est, hest⟩ := Option.isSome_iff_exists.mp hsome
        have hbound : |valOf est - (φ e.2 - φ e.1)| ≤ α * max p.rttFloor est.minRtt := by
          rcases edgeLookup_mem hest with hm | ⟨est', hm, rfl⟩
          · exact hedge e.1 e.2 est hm hne
          · rw [show valOf est'.reverse - (φ e.2 - φ e.1) = -(valOf est' - (φ e.1 - φ e.2)) by
              rw [hval_rev]; ring, abs_neg]; exact hedge e.2 e.1 est' hm hne.symm
        have hmp : 0 < max p.rttFloor est.minRtt := lt_of_lt_of_le hrtt (le_max_left _ _)
        have hsq : (valOf est - (φ e.2 - φ e.1)) ^ 2 ≤ α ^ 2 * (max p.rttFloor est.minRtt) ^ 2 := by
          rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbound 2
        simp only [w, a, hne, ↓reduceIte, hest, Option.map_some, Option.getD_some,
          measuredEdgeWeight]
        exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by field_simp [hmp.ne'])
      · rw [Finset.sum_const, nsmul_eq_mul]
        have : (S.card : ℝ) ≤ 2 * (active.length : ℝ) := by exact_mod_cast hS_card
        nlinarith [sq_nonneg α]
    have hw_12 : w h₁ h₂ = measuredEdgeWeight p.rttFloor e_12.minRtt := by
      simp [w, active, hh, h12]
    have hw_21 : w h₂ h₁ = measuredEdgeWeight p.rttFloor e_12.minRtt := by
      have hswap := edgeLookup_swap_of_antisymm hA hh; rw [h12] at hswap
      simp [w, active, Ne.symm hh, hswap, EdgeEst.reverse]
    have hlhs_ge : 2 * measuredEdgeWeight p.rttFloor R_12
          * ((x h₂ - x h₁) - (φ h₂ - φ h₁)) ^ 2
        ≤ ∑ e : H × H, w e.1 e.2 * ((x e.2 - φ e.2) - (x e.1 - φ e.1)) ^ 2 := by
      have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun e : H × H => w e.1 e.2 * ((x e.2 - φ e.2) - (x e.1 - φ e.1)) ^ 2)
        (Finset.subset_univ ({(h₁, h₂), (h₂, h₁)} : Finset (H × H)))
        fun e _ _ => mul_nonneg (hw0 e.1 e.2) (sq_nonneg _)
      rw [Finset.sum_pair (fun heq => hh (congrArg Prod.fst heq)),
        show w h₁ h₂ * ((x h₂ - φ h₂) - (x h₁ - φ h₁)) ^ 2
            + w h₂ h₁ * ((x h₁ - φ h₁) - (x h₂ - φ h₂)) ^ 2
          = 2 * measuredEdgeWeight p.rttFloor e_12.minRtt
              * ((x h₂ - x h₁) - (φ h₂ - φ h₁)) ^ 2 by
          rw [hw_12, hw_21]; ring] at hsum_ge
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (measuredEdgeWeight_antitone hrtt hR_12) zero_le_two) (sq_nonneg _)).trans hsum_ge
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have hcomb := hlhs_ge.trans (henergy.trans hrhs_le)
    unfold measuredEdgeWeight at hcomb
    have h2 := mul_le_mul_of_nonneg_left (show (1 / (max p.rttFloor R_12 * max p.rttFloor R_12))
      * ((x h₂ - x h₁) - (φ h₂ - φ h₁)) ^ 2 ≤ (active.length : ℝ) * α ^ 2 by linarith)
      (mul_pos hmax_pos hmax_pos).le
    rwa [show (max p.rttFloor R_12 * max p.rttFloor R_12)
          * ((1 / (max p.rttFloor R_12 * max p.rttFloor R_12))
              * ((x h₂ - x h₁) - (φ h₂ - φ h₁)) ^ 2)
        = ((x h₂ - x h₁) - (φ h₂ - φ h₁)) ^ 2 by field_simp [hmax_pos.ne'],
      show (max p.rttFloor R_12 * max p.rttFloor R_12) * ((active.length : ℝ) * α ^ 2)
        = (α * Real.sqrt (active.length : ℝ) * max p.rttFloor R_12) ^ 2 by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring] at h2

private theorem blindBlue_directRtt_core [Fintype H] [DecidableEq H]
    (cfg : UnifiedConfig H R ℝ) (p : ProtocolParams ℝ) (edges : List (H × H × EdgeEst ℝ))
    (now : ℝ) (hc : CoversNonSender cfg.remotes cfg.sender) (hrtt : 0 < p.rttFloor)
    (hA : AntisymmEdges (freshEdges p.adaptTime now edges))
    (hconn : ∀ v : H, Relation.ReflTransGen
      (fun u v => u ≠ v ∧ (edgeLookup (freshEdges p.adaptTime now edges) u v).isSome)
      cfg.sender v)
    (valOf : EdgeEst ℝ → ℝ) (hval_rev : ∀ e : EdgeEst ℝ, valOf e.reverse = -valOf e)
    {φ : H → ℝ} (hφ0 : φ cfg.sender = 0) {α : ℝ} (hα : 0 ≤ α)
    (hedge : ∀ u v e, (u, v, e) ∈ freshEdges p.adaptTime now edges → u ≠ v →
      |valOf e - (φ v - φ u)| ≤ α * max p.rttFloor e.minRtt)
    {h : H} {R_sh : ℝ}
    (hdirect : h = cfg.sender ∨ ∃ e_sh,
      edgeLookup (freshEdges p.adaptTime now edges) cfg.sender h = some e_sh
        ∧ e_sh.minRtt ≤ R_sh) :
    let active := freshEdges p.adaptTime now edges
    let w : H → H → ℝ := fun u v =>
      if u = v then 0 else ((edgeLookup active u v).map fun e =>
        measuredEdgeWeight p.rttFloor e.minRtt).getD 0
    let a : H → H → ℝ := fun u v => ((edgeLookup active u v).map valOf).getD 0
    |exactGraphBlue cfg.remotes cfg.sender w a h - φ h|
      ≤ α * Real.sqrt (active.length : ℝ) * max p.rttFloor R_sh := by
  intro active w a
  have hw0 : ∀ u v, 0 ≤ w u v := blindBlueSolve_weight_nonneg p edges now hrtt
  have hw_conn : ∀ v : H, Relation.ReflTransGen (fun u v => 0 < w u v ∨ 0 < w v u) cfg.sender v :=
    fun v => (hconn v).head_induction_on Relation.ReflTransGen.refl fun hstep _ ih => by
      obtain ⟨hne, hsome⟩ := hstep; obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hsome
      refine Relation.ReflTransGen.head (Or.inl ?_) ih
      simp only [w, active, hne, ↓reduceIte, he, Option.map_some, Option.getD_some]
      exact measuredEdgeWeight_pos hrtt e.minRtt
  have hx0 : exactGraphBlue cfg.remotes cfg.sender w a cfg.sender = 0 :=
    (exactGraphBlue_spec hc (fun u v _ => hw0 u v) hw_conn a).1
  have hpair := blindBlue_pairRtt_core cfg p edges now hc hrtt hA hconn valOf hval_rev hφ0 hα hedge
    (h₁ := cfg.sender) (h₂ := h) (R_12 := R_sh) (hdirect.imp Eq.symm id)
  change |(exactGraphBlue cfg.remotes cfg.sender w a h
      - exactGraphBlue cfg.remotes cfg.sender w a cfg.sender) - (φ h - φ cfg.sender)|
    ≤ α * Real.sqrt (active.length : ℝ) * max p.rttFloor R_sh at hpair
  rwa [hx0, hφ0, sub_zero, sub_zero] at hpair

/-- **Grounded-Laplacian peer-RTT relative offset error bound
(`blindBlueSolve_rel_offset_err_le_peerRtt`):** bounds the relative clock-offset error between
ANY two peer hosts `h₁, h₂` directly by `α * √|E| * max p.rttFloor R_12`, depending strictly on
their peer-link RTT `R_12` (zero dependence on wireless sender-to-speaker RTT!). -/
theorem blindBlueSolve_rel_offset_err_le_peerRtt [Fintype H] [DecidableEq H]
    (cfg : UnifiedConfig H R ℝ) (p : ProtocolParams ℝ) (edges : List (H × H × EdgeEst ℝ))
    (now : ℝ) (hc : CoversNonSender cfg.remotes cfg.sender) (hrtt : 0 < p.rttFloor)
    (hA : AntisymmEdges (freshEdges p.adaptTime now edges))
    (hconn : ∀ v : H, Relation.ReflTransGen
      (fun u v => u ≠ v ∧ (edgeLookup (freshEdges p.adaptTime now edges) u v).isSome)
      cfg.sender v)
    {φ : H → ℝ} (hφ0 : φ cfg.sender = 0) {α : ℝ} (hα : 0 ≤ α)
    (hedge : ∀ u v e, (u, v, e) ∈ freshEdges p.adaptTime now edges → u ≠ v →
      |e.offsetAt now - (φ v - φ u)| ≤ α * max p.rttFloor e.minRtt)
    {h₁ h₂ : H} {R_12 : ℝ}
    (hpair : h₁ = h₂ ∨ ∃ e_12,
      edgeLookup (freshEdges p.adaptTime now edges) h₁ h₂ = some e_12 ∧ e_12.minRtt ≤ R_12) :
    |((blindBlueSolve cfg p edges now h₂).1 - (blindBlueSolve cfg p edges now h₁).1)
        - (φ h₂ - φ h₁)|
      ≤ α * Real.sqrt ((freshEdges p.adaptTime now edges).length : ℝ)
          * max p.rttFloor R_12 := by
  rw [blindBlueSolve_fst_eq, blindBlueSolve_fst_eq]
  exact blindBlue_pairRtt_core cfg p edges now hc hrtt hA hconn
    (fun e => e.offsetAt now) (fun e => edgeEst_reverse_offsetAt e now) hφ0 hα hedge hpair

/-- **Grounded-Laplacian peer-RTT relative slope error bound
(`blindBlueSolve_rel_slope_err_le_peerRtt`):** matching bound for relative clock slope between
any two peer hosts `h₁, h₂`. -/
theorem blindBlueSolve_rel_slope_err_le_peerRtt [Fintype H] [DecidableEq H]
    (cfg : UnifiedConfig H R ℝ) (p : ProtocolParams ℝ) (edges : List (H × H × EdgeEst ℝ))
    (now : ℝ) (hc : CoversNonSender cfg.remotes cfg.sender) (hrtt : 0 < p.rttFloor)
    (hA : AntisymmEdges (freshEdges p.adaptTime now edges))
    (hconn : ∀ v : H, Relation.ReflTransGen
      (fun u v => u ≠ v ∧ (edgeLookup (freshEdges p.adaptTime now edges) u v).isSome)
      cfg.sender v)
    {δ : H → ℝ} (hδ0 : δ cfg.sender = 0) {β : ℝ} (hβ : 0 ≤ β)
    (hedge : ∀ u v e, (u, v, e) ∈ freshEdges p.adaptTime now edges → u ≠ v →
      |e.slope - (δ v - δ u)| ≤ β * max p.rttFloor e.minRtt)
    {h₁ h₂ : H} {R_12 : ℝ}
    (hpair : h₁ = h₂ ∨ ∃ e_12,
      edgeLookup (freshEdges p.adaptTime now edges) h₁ h₂ = some e_12 ∧ e_12.minRtt ≤ R_12) :
    |((blindBlueSolve cfg p edges now h₂).2 - (blindBlueSolve cfg p edges now h₁).2)
        - (δ h₂ - δ h₁)|
      ≤ β * Real.sqrt ((freshEdges p.adaptTime now edges).length : ℝ)
          * max p.rttFloor R_12 := by
  rw [blindBlueSolve_snd_eq, blindBlueSolve_snd_eq]
  exact blindBlue_pairRtt_core cfg p edges now hc hrtt hA hconn
    EdgeEst.slope (fun _ => rfl) hδ0 hβ hedge hpair

/-- **Grounded-Laplacian direct-RTT offset error bound (`blindBlueSolve_offset_err_le_directRtt`):**
bounds host `h`'s clock-offset error by `α * √|E| * max p.rttFloor R_sh`, depending strictly on
`(cfg.sender, h)`'s direct RTT `R_sh` and edge count `|E|` (zero dependence on other hosts). -/
theorem blindBlueSolve_offset_err_le_directRtt [Fintype H] [DecidableEq H]
    (cfg : UnifiedConfig H R ℝ) (p : ProtocolParams ℝ) (edges : List (H × H × EdgeEst ℝ))
    (now : ℝ) (hc : CoversNonSender cfg.remotes cfg.sender) (hrtt : 0 < p.rttFloor)
    (hA : AntisymmEdges (freshEdges p.adaptTime now edges))
    (hconn : ∀ v : H, Relation.ReflTransGen
      (fun u v => u ≠ v ∧ (edgeLookup (freshEdges p.adaptTime now edges) u v).isSome)
      cfg.sender v)
    {φ : H → ℝ} (hφ0 : φ cfg.sender = 0) {α : ℝ} (hα : 0 ≤ α)
    (hedge : ∀ u v e, (u, v, e) ∈ freshEdges p.adaptTime now edges → u ≠ v →
      |e.offsetAt now - (φ v - φ u)| ≤ α * max p.rttFloor e.minRtt)
    {h : H} {R_sh : ℝ}
    (hdirect : h = cfg.sender ∨ ∃ e_sh,
      edgeLookup (freshEdges p.adaptTime now edges) cfg.sender h = some e_sh
        ∧ e_sh.minRtt ≤ R_sh) :
    |(blindBlueSolve cfg p edges now h).1 - φ h|
      ≤ α * Real.sqrt ((freshEdges p.adaptTime now edges).length : ℝ)
          * max p.rttFloor R_sh := by
  rw [blindBlueSolve_fst_eq]
  exact blindBlue_directRtt_core cfg p edges now hc hrtt hA hconn
    (fun e => e.offsetAt now) (fun e => edgeEst_reverse_offsetAt e now) hφ0 hα hedge hdirect

/-- **Direct-RTT slope error bound (`blindBlueSolve_slope_err_le_directRtt`):** matching bound for
`(blindBlueSolve cfg p edges now h).2`. -/
theorem blindBlueSolve_slope_err_le_directRtt [Fintype H] [DecidableEq H]
    (cfg : UnifiedConfig H R ℝ) (p : ProtocolParams ℝ) (edges : List (H × H × EdgeEst ℝ))
    (now : ℝ) (hc : CoversNonSender cfg.remotes cfg.sender) (hrtt : 0 < p.rttFloor)
    (hA : AntisymmEdges (freshEdges p.adaptTime now edges))
    (hconn : ∀ v : H, Relation.ReflTransGen
      (fun u v => u ≠ v ∧ (edgeLookup (freshEdges p.adaptTime now edges) u v).isSome)
      cfg.sender v)
    {δ : H → ℝ} (hδ0 : δ cfg.sender = 0) {β : ℝ} (hβ : 0 ≤ β)
    (hedge : ∀ u v e, (u, v, e) ∈ freshEdges p.adaptTime now edges → u ≠ v →
      |e.slope - (δ v - δ u)| ≤ β * max p.rttFloor e.minRtt)
    {h : H} {R_sh : ℝ}
    (hdirect : h = cfg.sender ∨ ∃ e_sh,
      edgeLookup (freshEdges p.adaptTime now edges) cfg.sender h = some e_sh
        ∧ e_sh.minRtt ≤ R_sh) :
    |(blindBlueSolve cfg p edges now h).2 - δ h|
      ≤ β * Real.sqrt ((freshEdges p.adaptTime now edges).length : ℝ)
          * max p.rttFloor R_sh := by
  rw [blindBlueSolve_snd_eq]
  exact blindBlue_directRtt_core cfg p edges now hc hrtt hA hconn
    EdgeEst.slope (fun _ => rfl) hδ0 hβ hedge hdirect

/-- Exact clock-offset evaluation error for `unifiedOffsetFromSender` at `outRead`. -/
theorem unifiedOffsetFromSender_err_le [DecidableEq H] (dep : Deployment H R)
    (p : UnifiedSpace H R) {h : H} (hh : h ≠ dep.sender)
    (st : UnifiedState H R ℝ) (info : SyncInfo R ℝ) (hsync : st.sync = some info)
    (t_ref t_out outRead : ℝ)
    (href : info.refTime = ((unifiedWorld dep p).clock dep.sender).read t_ref)
    {ε_off ε_slp ε_spk : ℝ}
    (hoff : |info.off - (((unifiedWorld dep p).clock h).read t_ref
      - ((unifiedWorld dep p).clock dep.sender).read t_ref)| ≤ ε_off)
    (hslp : |info.slope - (PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) h t_ref
      - PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) dep.sender t_ref)| ≤ ε_slp)
    (_hslp_bd : |info.slope| ≤ 1 / 2)
    (hspk : |outRead - ((unifiedWorld dep p).clock h).read t_out| ≤ ε_spk) :
    let w := unifiedWorld dep p; let θ := extractHyper p.1; let dt := |t_out - t_ref|
    |unifiedOffsetFromSender (UnifiedConfig.ofDeployment dep) h st outRead
        - ((w.clock h).read t_out - (w.clock dep.sender).read t_out)|
      ≤ 2 * (ε_off + (1 / 2) * ε_spk + ε_slp * (Real.exp maxClockLogRate * dt)
          + Real.exp maxClockLogRate * (2 * maxRelSkew ^ 2 * dt
              + (hostWanderLip θ dep.sender + hostWanderLip θ h) * dt ^ 2)) := by
  intro w θ dt
  set ω := extractDyn p.2; set cs := (w.clock dep.sender).read; set ch := (w.clock h).read
  set s := max (-(2 * maxRelSkew)) (min (2 * maxRelSkew) info.slope)
  set δ := PathSample.hostLogRateAt θ ω h t_ref - PathSample.hostLogRateAt θ ω dep.sender t_ref
  have hs_abs : |s| ≤ 2 * maxRelSkew := by
    rw [abs_le]; constructor
    · exact le_max_left _ _
    · exact max_le (by unfold maxRelSkew; norm_num) (min_le_left _ _)
  have hs_half : |s| ≤ 1 / 2 := hs_abs.trans (by unfold maxRelSkew; norm_num)
  have hδ_abs : |δ| ≤ 2 * maxRelSkew := by
    have h1 := PathSample.abs_hostLogRateAt_le θ ω h t_ref
    have h2 := PathSample.abs_hostLogRateAt_le θ ω dep.sender t_ref
    have h3 : |δ| ≤ maxClockLogRate + maxClockLogRate := (abs_sub _ _).trans (add_le_add h1 h2)
    unfold maxClockLogRate at h3; unfold maxRelSkew; linarith
  have hs_sub : |s - δ| ≤ ε_slp := by
    have hδb := abs_le.mp hδ_abs
    have hcl : |s - δ| ≤ |info.slope - δ| := by
      dsimp only [s]
      by_cases hhi : 2 * maxRelSkew ≤ info.slope
      · rw [min_eq_left hhi, max_eq_right (by unfold maxRelSkew; norm_num)]
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right (le_of_not_ge hhi)]
        by_cases hlo : info.slope ≤ -(2 * maxRelSkew)
        · rw [max_eq_left hlo, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        · rw [max_eq_right (le_of_not_ge hlo)]
    exact hcl.trans hslp
  have hden_ge : (1 / 2 : ℝ) ≤ 1 + s := by linarith [(abs_le.mp hs_half).1]
  have hden_pos : 0 < 1 + s := by linarith
  have hEval : unifiedOffsetFromSender (UnifiedConfig.ofDeployment dep) h st outRead
      = info.off + s * (outRead - info.off - cs t_ref) / (1 + s) := by
    unfold unifiedOffsetFromSender
    simp only [show h ≠ (UnifiedConfig.ofDeployment dep).sender from hh, ↓reduceIte, hsync, href,
      cs, s]
  rw [hEval, show info.off + s * (outRead - info.off - cs t_ref) / (1 + s) - (ch t_out - cs t_out)
      = ((info.off - (ch t_ref - cs t_ref)) + s * (outRead - ch t_out)
          + (s - δ) * (cs t_out - cs t_ref)
          - ((ch t_out - ch t_ref) - (1 + δ) * (cs t_out - cs t_ref))) / (1 + s) by
        field_simp [hden_pos.ne']; ring, abs_div, abs_of_pos hden_pos]
  have hrew_r : ∀ h' : H, (w.clock h').read t_out - (w.clock h').read t_ref
      = clockAdvance (PathSample.hostLogRateAt θ ω h') t_out
        - clockAdvance (PathSample.hostLogRateAt θ ω h') t_ref := fun h' => by
    change PathSample.hostReading θ ω h' t_out - PathSample.hostReading θ ω h' t_ref = _
    unfold PathSample.hostReading; ring
  have hreg := extractRegular p.1 p.2
  have hcs_bd : |cs t_out - cs t_ref| ≤ Real.exp maxClockLogRate * dt := by
    rw [hrew_r dep.sender]
    have hord : ∀ a b, a ≤ b → |clockAdvance (PathSample.hostLogRateAt θ ω dep.sender) b
        - clockAdvance (PathSample.hostLogRateAt θ ω dep.sender) a|
        ≤ Real.exp maxClockLogRate * (b - a) := fun a b hle => by
      have hb := StreamingWorld.clockAdvance_sub_bounds
        (PathSample.continuous_hostLogRateAt θ ω hreg dep.sender)
        (PathSample.abs_hostLogRateAt_le θ ω dep.sender) hle
      rw [abs_of_nonneg (le_trans (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hle)) hb.1)]
      exact hb.2
    rcases le_total t_ref t_out with hle | hle
    · simpa [dt, abs_of_nonneg (sub_nonneg.mpr hle)] using hord t_ref t_out hle
    · rw [abs_sub_comm]; simpa [dt, abs_sub_comm t_out t_ref,
        abs_of_nonneg (sub_nonneg.mpr hle)] using hord t_out t_ref hle
  have hlin : |(ch t_out - ch t_ref) - (1 + δ) * (cs t_out - cs t_ref)|
      ≤ Real.exp maxClockLogRate * (2 * maxRelSkew ^ 2 * dt
          + (hostWanderLip θ dep.sender + hostWanderLip θ h) * dt ^ 2) := by
    rw [hrew_r dep.sender, hrew_r h]
    have h1 := clockAdvance_rel_linearization (by unfold maxClockLogRate; norm_num)
      (hostWanderLip_nonneg θ dep.sender) (hostWanderLip_nonneg θ h)
      (PathSample.continuous_hostLogRateAt θ ω hreg dep.sender)
      (PathSample.continuous_hostLogRateAt θ ω hreg h)
      (PathSample.abs_hostLogRateAt_le θ ω dep.sender) (PathSample.abs_hostLogRateAt_le θ ω h)
      (unifiedWorld_hostLogRate_lipschitz θ ω hreg dep.sender t_ref)
      (unifiedWorld_hostLogRate_lipschitz θ ω hreg h t_ref) t_out
    rwa [show 2 * maxClockLogRate = maxRelSkew by unfold maxClockLogRate maxRelSkew; norm_num,
      show (t_out - t_ref) ^ 2 = dt ^ 2 by dsimp only [dt]; rw [sq_abs]] at h1
  set num := (info.off - (ch t_ref - cs t_ref)) + s * (outRead - ch t_out)
    + (s - δ) * (cs t_out - cs t_ref) - ((ch t_out - ch t_ref) - (1 + δ) * (cs t_out - cs t_ref))
  have h4 : |s * (outRead - ch t_out)| ≤ (1 / 2) * ε_spk :=
    (abs_mul ..).trans_le (mul_le_mul hs_half hspk (abs_nonneg _) (by norm_num))
  have h5 : |(s - δ) * (cs t_out - cs t_ref)| ≤ ε_slp * (Real.exp maxClockLogRate * dt) :=
    (abs_mul ..).trans_le (mul_le_mul hs_sub hcs_bd (abs_nonneg _) (le_trans (abs_nonneg _) hs_sub))
  have hnum : |num| ≤ ε_off + (1 / 2) * ε_spk + ε_slp * (Real.exp maxClockLogRate * dt)
      + Real.exp maxClockLogRate * (2 * maxRelSkew ^ 2 * dt
          + (hostWanderLip θ dep.sender + hostWanderLip θ h) * dt ^ 2) := by
    linarith [abs_sub ((info.off - (ch t_ref - cs t_ref)) + s * (outRead - ch t_out)
        + (s - δ) * (cs t_out - cs t_ref))
        ((ch t_out - ch t_ref) - (1 + δ) * (cs t_out - cs t_ref)),
      abs_add_le ((info.off - (ch t_ref - cs t_ref)) + s * (outRead - ch t_out))
        ((s - δ) * (cs t_out - cs t_ref)),
      abs_add_le (info.off - (ch t_ref - cs t_ref)) (s * (outRead - ch t_out))]
  linarith [div_le_div_of_nonneg_left (abs_nonneg num) (by norm_num) hden_ge]

end BlindBlueEnergy

/-! ## Section 2: Remote host monotonicity, `gateSends` non-drop, bootstrap & held delivery -/

section RemoteMonotonicityAndBootstrap

/-! ### 2.1 Monotonicity of `ready`, `SyncReadyInv`, and `excess` bounds -/

/-- Invariant: if `st.sync = some prev` has `prev.ready = true`, then `st.ready = true`. -/
def SyncReadyInv (st : UnifiedState H R ℝ) : Prop :=
  ∀ prev, st.sync = some prev → prev.ready = true → st.ready = true

private theorem unifiedApplySync_ready_sync (latGrid : ℕ+) (st : UnifiedState H R ℝ)
    (info : SyncInfo R ℝ) :
    (st.ready = true → (unifiedApplySync latGrid st info).ready = true)
      ∧ (SyncReadyInv st → SyncReadyInv (unifiedApplySync latGrid st info))
      ∧ (SyncReadyInv st → info.ready = true →
          (unifiedApplySync latGrid st info).ready = true) := by
  unfold unifiedApplySync
  cases hsync : st.sync with
  | none =>
      refine ⟨fun hr => by simp [hr], fun _ p hp hpr => ?_, fun _ hir => by simp [hir]⟩
      simp only [↓reduceIte, Option.some.injEq] at hp; subst hp; simp [hpr]
  | some prev =>
      cases hacc : (!prev.ready
          || info.ready && decide (prev.epochId < info.epochId)
              && decide (prev.refTime ≤ info.refTime)) with
      | true =>
          simp only [hacc, ↓reduceIte]
          refine ⟨fun hr => by simp [hr], fun _ p hp hpr => ?_, fun _ hir => by simp [hir]⟩
          simp only [Option.some.injEq] at hp; subst hp; simp [hpr]
      | false =>
          simp only [hacc, Bool.false_eq_true, ↓reduceIte]
          have hpr : prev.ready = true := by cases h : prev.ready <;> simp [h] at hacc; rfl
          exact ⟨id, fun hinv p hp h2 => hinv p (hsync.trans hp) h2,
            fun hinv _ => hinv prev hsync hpr⟩

/-- If `SyncReadyInv st` holds and `info.ready = true`, then `unifiedApplySync st info`
unconditionally has `ready = true` (even on out-of-order `info.refTime`). -/
theorem unifiedApplySync_ready_of_info (latGrid : ℕ+) (st : UnifiedState H R ℝ)
    (info : SyncInfo R ℝ) (hinv : SyncReadyInv st) (hir : info.ready = true) :
    (unifiedApplySync latGrid st info).ready = true :=
  (unifiedApplySync_ready_sync latGrid st info).2.2 hinv hir

private theorem unifiedStepHost_ready_and_syncReady [DecidableEq H]
    (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ) (h : H) (st : UnifiedState H R ℝ)
    (e : HostEvent H R ℝ) :
    (st.ready = true → (unifiedStepHost Nat.floor Int.floor cfg up h st e).1.ready = true)
      ∧ (SyncReadyInv st →
          SyncReadyInv (unifiedStepHost Nat.floor Int.floor cfg up h st e).1) := by
  rcases (unifiedStepHost_fields_inv cfg up h st e).2.2 with ⟨hr, hs⟩ | ⟨info, hr, hs⟩
  · exact ⟨fun h0 => hr.trans h0, fun hi p hp hpr => hr.trans (hi p (hs ▸ hp) hpr)⟩
  · have h1 := unifiedApplySync_ready_sync up.knobs.latGrid st info
    exact ⟨fun h0 => hr.trans (h1.1 h0), fun hi p hp hpr => hr.trans (h1.2.1 hi p (hs ▸ hp) hpr)⟩

/-- **Monotonicity of `ready` (`unifiedHostStateAt_ready_mono`):** once a host reaches
`ready = true` at step `n`, it remains `ready = true` for every `n' ≥ n`. -/
theorem unifiedHostStateAt_ready_mono [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+) (h : H)
    {n n' : ℕ} (hle : n ≤ n')
    (hr : (unifiedHostStateAt dep lookahead c u knobs w la h n).ready = true) :
    (unifiedHostStateAt dep lookahead c u knobs w la h n').ready = true := by
  induction n', hle using Nat.le_induction with
  | base => exact hr
  | succ m _ ih =>
      rcases unifiedHostStateAt_succ_cases _ _ _ _ _ w la h m with heq | ⟨_, heq⟩
      · exact heq ▸ ih
      · rw [heq]; exact (unifiedStepHost_ready_and_syncReady _ _ _ _ _).1 ih

/-- Every host maintains `SyncReadyInv` at every step of `unifiedSolution`. -/
theorem unifiedHostStateAt_syncReady_inv [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+) (h : H) (n : ℕ) :
    SyncReadyInv (unifiedHostStateAt dep lookahead c u knobs w la h n) := by
  induction n with
  | zero =>
      intro prev hp; simp [unifiedHostStateAt, runUnifiedHostStep, UnifiedState.init,
        CodedSolution.states, CodedState.start, State.start] at hp
  | succ m ih =>
      rcases unifiedHostStateAt_succ_cases _ _ _ _ _ w la h m with heq | ⟨_, heq⟩
      · exact heq ▸ ih
      · rw [heq]; exact (unifiedStepHost_ready_and_syncReady _ _ _ _ _).2 ih

private theorem codedState_step_ind [DecidableEq H] {Msg : Type} (σ : CodedSolution H R Msg)
    (w : World H R) (la : ℕ+)
    (P : (H → List (Event H R (Msg × CodedSend))) → (H → Finset ℕ) →
      List (InFlight H (Msg × CodedSend)) → Prop)
    (h0 : let s0 : CodedState H R Msg := CodedState.start; P s0.views s0.held s0.inFlight)
    (hstep : ∀ cs : CodedState H R Msg, P cs.views cs.held cs.inFlight →
      ∀ (cs0 : CodedState H R Msg) (h₀ : H) (t : Time)
        (obs : Observation H R (Msg × CodedSend)),
        cs0.views = cs.views → cs0.held = cs.held → (∀ m ∈ cs0.inFlight, m ∈ cs.inFlight) →
        (∀ orig msg br stp, obs = .received orig msg br stp →
          ∃ m ∈ cs.inFlight, m.contents = msg) →
        let cs' := cs0.handle σ w la h₀ t obs; P cs'.views cs'.held cs'.inFlight) :
    ∀ n, P (σ.states w la n).views (σ.states w la n).held (σ.states w la n).inFlight := by
  intro n; induction n with
  | zero => exact h0
  | succ k ih =>
      set cs := σ.states w la k
      change P (cs.step σ w la).views (cs.step σ w la).held (cs.step σ w la).inFlight
      unfold CodedState.step; cases earliest (cs.toState.key w) cs.toState.due with
      | none => exact ih
      | some due => dsimp only; cases due with
        | handed b =>
            exact hstep cs ih cs w.sender (w.source.handed b) _ rfl rfl (fun _ h => h)
              (fun _ _ _ _ h => nomatch h)
        | asked r b =>
            exact hstep cs ih cs (w.host r) ((w.speaker r).asked b) _ rfl rfl (fun _ h => h)
              (fun _ _ _ _ h => nomatch h)
        | timer q =>
            dsimp only; cases cs.timers[q]? with
            | none => exact ih
            | some u0 =>
                dsimp only; exact hstep cs ih _ u0.host u0.time .timer rfl rfl (fun _ h => h)
                  (fun _ _ _ _ h => nomatch h)
        | arrival q =>
            dsimp only; cases hq : cs.inFlight[q]? with
            | none => exact ih
            | some mp =>
                dsimp only; exact hstep cs ih _ mp.destination mp.arrival _ rfl rfl
                  (fun _ hm => List.mem_of_mem_eraseIdx hm) fun _ _ _ _ h => by
                    cases h; exact ⟨mp, List.mem_of_getElem? hq, rfl⟩

private theorem codedState_sendAll_inFlight_mem [DecidableEq H] {Msg : Type} (w : World H R)
    (src : H) (t : Time) (held : Finset ℕ) (sends : List (H × Msg × CodedSend))
    (st : CodedState H R Msg) {m : InFlight H (Msg × CodedSend)}
    (hm : m ∈ (st.sendAll w src t held sends).inFlight) :
    m ∈ st.inFlight ∨ ∃ s ∈ sends, m.contents.1 = s.2.1 := by
  induction sends generalizing st with
  | nil => exact Or.inl hm
  | cons a _ ih =>
      rcases ih (st.send w src t a.1 a.2.1 (a.2.2.authorize held)) hm with h1 | ⟨s, hs, hEq⟩
      · unfold CodedState.send at h1; dsimp only at h1
        cases hdel : w.network.deliver src a.1 t (st.sentCount src a.1) with
        | none => rw [hdel] at h1; exact Or.inl h1
        | some _ =>
            rw [hdel] at h1; rcases List.mem_append.mp h1 with hst | hnew
            · exact Or.inl hst
            · rw [List.mem_singleton] at hnew; subst hnew
              exact Or.inr ⟨a, List.mem_cons_self .., rfl⟩
      · exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, hEq⟩

private theorem unifiedSyncFor_msgExcess [DecidableEq H] (cfg : UnifiedConfig H R ℝ)
    (p : ProtocolParams ℝ) (st : UnifiedState H R ℝ) (dst : H)
    (hst : ∀ r, 0 ≤ st.excess r ∧ st.excess r ≤ p.maxLat) :
    ∀ x ∈ (unifiedSyncFor cfg p st dst).levels, 0 ≤ x.2 ∧ x.2 ≤ p.maxLat := fun _ hx => by
  simp only [unifiedSyncFor, List.mem_map] at hx; obtain ⟨r, -, rfl⟩ := hx; exact hst r

private theorem unifiedReceiveFeedback_msgExcess [DecidableEq H] (cfg : UnifiedConfig H R ℝ)
    (knobs : UnifiedKnobs ℝ) (p : ProtocolParams ℝ) (origin : H) (st : UnifiedState H R ℝ)
    (now : ℝ) (fbEpoch : ℕ) (missing : List ℕ) (stats : List (Fin R × SpeakerStats))
    (hst : ∀ r, 0 ≤ st.excess r ∧ st.excess r ≤ p.maxLat) {a : H × Msg H R ℝ × ℕ × ℕ}
    (ha : a ∈ (unifiedReceiveFeedback cfg knobs p origin st now fbEpoch missing stats).2) :
    MsgExcessInRange p.maxLat a.2.1 := by
  have hfold : ∀ {α β : Type} (P : α → Prop) (f : List α × β → ℕ → List α × β),
      (∀ acc s, (∀ x ∈ acc.1, P x) → ∀ x ∈ (f acc s).1, P x) →
      ∀ (l : List ℕ) (acc : List α × β), (∀ x ∈ acc.1, P x) → ∀ x ∈ (l.foldl f acc).1, P x := by
    intro _ _ P f hf l; induction l with
    | nil => exact fun _ h => h | cons s _ ih => exact fun acc hacc => ih _ (hf acc s hacc)
  unfold unifiedReceiveFeedback at ha; dsimp only at ha
  by_cases hp : ((st.log .audioRetx origin).all fun x => decide (knobs.retxPace ≤ now - x.1)) = true
  · simp only [hp, ↓reduceIte] at ha
    refine hfold (fun x => MsgExcessInRange p.maxLat x.2.1) _ (fun acc s hacc => ?_)
      _ _ (fun _ h => (List.not_mem_nil h).elim) a ha
    by_cases hc : acc.1.length < p.arqBatchCap ∧ (!onRetxCooldown p.retxCooldown acc.2 now s) = true
    · simp only [hc]; cases st.cache.find? _ with
      | none => exact hacc
      | some _ => intro x hx; rcases List.mem_append.mp hx with h1 | h2
                  · exact hacc x h1
                  · rw [List.mem_singleton] at h2; subst h2
                    exact unifiedSyncFor_msgExcess cfg p _ origin hst
    · simp only [hc]; exact hacc
  · simp only [hp] at ha; cases ha

private theorem unifiedStepHost_emits_msgExcess [DecidableEq H] (cfg : UnifiedConfig H R ℝ)
    (up : UnifiedParams ℝ) (hM : 0 ≤ up.base.maxLat) (h : H) (st : UnifiedState H R ℝ)
    (e : HostEvent H R ℝ) (hst : ∀ r, 0 ≤ st.excess r ∧ st.excess r ≤ up.base.maxLat)
    {c : H × Msg H R ℝ × Option (ℕ × ℕ)}
    (hc : c ∈ (unifiedStepHost Nat.floor Int.floor cfg up h st e).2.sends) :
    MsgExcessInRange up.base.maxLat c.2.1 := by
  rcases e with ⟨now, obs⟩; unfold unifiedStepHost at hc; dsimp only at hc
  have hmem := gateSends_mem hc
  set st0 := if st.ticking then st else { st with epochStart := now }
  have hst0 : ∀ r, 0 ≤ st0.excess r ∧ st0.excess r ≤ up.base.maxLat := by
    dsimp only [st0]; split_ifs <;> exact hst
  cases obs with
  | asked _ _ _ => simp [unifiedStepAsked] at hmem
      | handed frames _ =>
          simp only [unifiedStepHanded, List.map_nil, List.append_nil] at hmem
          by_cases hh : h = cfg.sender
          · simp only [hh, ↓reduceIte, List.mem_map, List.mem_flatMap] at hmem
            obtain ⟨_, ⟨dst, -, hdst⟩, rfl⟩ := hmem
            cases frames with | nil => simp at hdst | cons _ _ =>
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hdst
              rcases hdst with rfl | hp; · exact unifiedSyncFor_msgExcess cfg up.base st0 dst hst0
              · cases hpi : pacedParityIdx (up.base.fecK : ℕ)
                    (min up.base.fecParities (st0.fecPar dst)) st0.capCount with
                | none => rw [hpi] at hp; cases hp
                | some j =>
                    rw [hpi] at hp; dsimp only at hp; split_ifs at hp
                    · rw [List.mem_singleton] at hp; subst hp
                      exact unifiedSyncFor_msgExcess cfg up.base st0 dst hst0
                    · cases hp
          · simp [hh] at hmem
      | timer =>
          have hao : (unifiedStepTimer cfg up h st0 now).audio = [] := by
            unfold unifiedStepTimer; dsimp only; by_cases hh : h = cfg.sender <;> simp [hh]
          simp only [hao, ite_self, List.map_nil, List.nil_append, List.mem_map] at hmem
          obtain ⟨_, hct, rfl⟩ := hmem; unfold unifiedStepTimer at hct; dsimp only at hct
          by_cases hh : h = cfg.sender <;>
            simp only [hh, ↓reduceIte, List.mem_append, List.mem_map, List.mem_filterMap] at hct
          · rcases hct with (⟨_, -, rfl⟩ | ⟨d, -, rfl⟩) | ⟨_, -, hd⟩
            · trivial
            · exact unifiedSyncFor_msgExcess cfg up.base _ d fun r => by
                split_ifs; · exact chooseWindowExcess_bounds up.knobs.latGrid up.base hM _ _ r
                · exact hst0 r
            · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hd; trivial
          · rcases hct with ((⟨_, -, rfl⟩ | hr) | hfb) | ⟨_, -, hd⟩
            · trivial
            · split_ifs at hr
              · obtain ⟨_, -, hd⟩ := List.mem_filterMap.mp hr; split_ifs at hd
                obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hd; trivial
              · cases hr
            · split_ifs at hfb; · cases hfb
              · rw [List.mem_singleton] at hfb; subst hfb; trivial
            · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hd; trivial
      | received origin contents _ _ =>
          cases contents with
          | ping _ | sync _ | edgeReport _ _ =>
              simp only [unifiedStepReceived] at hmem; split_ifs at hmem <;> simp at hmem
          | audio _ _ _ _ _ _ =>
              simp only [unifiedStepReceived, unifiedReceiveAudio] at hmem
              split_ifs at hmem <;> simp at hmem
              all_goals (rcases hmem with ⟨_, ⟨rfl, rfl⟩, rfl⟩; trivial)
          | pong _ _ _ =>
              simp only [unifiedStepReceived, unifiedReceivePong] at hmem
              by_cases hh : h = cfg.sender
              · simp only [hh, ↓reduceIte] at hmem; split at hmem
                · simp only [List.map_nil, List.nil_append, List.mem_map] at hmem
                  obtain ⟨_, hct, rfl⟩ := hmem; split_ifs at hct
                  · rw [List.mem_singleton] at hct; subst hct
                    exact unifiedSyncFor_msgExcess cfg up.base _ origin hst0
                  · simp at hct
                · simp at hmem
              · simp [hh] at hmem
          | feedback fbEpoch missing stats =>
              simp only [unifiedStepReceived] at hmem; by_cases hh : h = cfg.sender
              · simp only [hh, ↓reduceIte, List.map_nil, List.append_nil, List.mem_map] at hmem
                obtain ⟨_, ha, rfl⟩ := hmem
                exact unifiedReceiveFeedback_msgExcess cfg up.knobs up.base origin _ now fbEpoch
                  missing
                  stats hst0 ha
              · simp [hh] at hmem

/-- **Run-level excess bounds (`unifiedHostStateAt_excess_bounds`):** at every step `n`, host `h`,
and speaker `r` of `unifiedSolution`, `0 ≤ st.excess r ∧ st.excess r ≤ up.base.maxLat`. -/
theorem unifiedHostStateAt_excess_bounds [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs)
    (w : World H R) (la : ℕ+) (h : H) (n : ℕ) (r : Fin R) :
    let st := unifiedHostStateAt dep lookahead c u knobs w la h n
    let p := (paramsOfDeployment dep lookahead c u knobs).base
    0 ≤ st.excess r ∧ st.excess r ≤ p.maxLat := by
  set σ := unifiedSolution dep lookahead c u knobs
  set cfg := UnifiedConfig.ofDeployment dep
  set up := paramsOfDeployment dep lookahead c u knobs
  have hM : 0 ≤ up.base.maxLat := hk.maxLat_nonneg
  exact (codedState_step_ind σ w la (fun views _ inFl =>
      (∀ h' r', let st := (runUnifiedHostStep Nat.floor Int.floor cfg up h'
          ((views h').map toHostEvent)).1
        0 ≤ st.excess r' ∧ st.excess r' ≤ up.base.maxLat)
      ∧ (∀ m ∈ inFl, MsgExcessInRange up.base.maxLat m.contents.1))
    ⟨fun _ _ => ⟨le_rfl, hM⟩, fun _ hm => nomatch hm⟩ (fun cs ⟨ihSt, ihFl⟩ cs0 h₀ t obs hvs _
      hsub hrec => ⟨fun h' r' => by
        dsimp only; rw [handle_views_eq, hvs]; by_cases hh : h' = h₀
        · subst hh; rw [Function.update_self, List.map_append, List.map_singleton,
            runUnifiedHostStep_append]
          refine unifiedStepHost_excess_bounds cfg up hM h' _ _ (ihSt h')
            (fun _ _ _ _ hobs => ?_) r'
          cases obs with
          | handed _ _ | asked _ _ _ | timer => cases hobs
          | received orig msg br stp =>
              simp only [toHostEvent, toObs, Obs.received.injEq] at hobs
              obtain ⟨m, hm, hmEq⟩ := hrec orig msg br stp rfl
              rw [← hobs.2.1, ← hmEq]; exact ihFl m hm
        · rw [Function.update_of_ne hh]; exact ihSt h' r',
      fun m hm => by
        rcases codedState_sendAll_inFlight_mem w h₀ t _ _ _ hm with h1 | ⟨s, hs, hEq⟩
        · exact ihFl m (hsub m h1)
        · rw [hvs] at hs
          have hs' : s ∈ ((runUnifiedHostStep Nat.floor Int.floor cfg up h₀
              ((cs.views h₀ ++ [Event.mk ((w.clock h₀).read t) obs]).map
                toHostEvent)).2.toCodedAction up.base.fecK cfg.capBlock).sends := hs
          rw [List.map_append, List.map_singleton, runUnifiedHostStep_append] at hs'
          obtain ⟨s', hs'', hsEq⟩ := List.mem_map.mp hs'
          rw [hEq.trans (congrArg (fun x => x.2.1) hsEq.symm)]
          exact unifiedStepHost_emits_msgExcess cfg up hM h₀ _ _ (ihSt h₀) hs''⟩) n).1 h r

/-! ### 2.2 `gateSends` non-drop and lane-specific emission lemmas -/

private theorem filter_map_sum_le {α : Type*} (l : List α) (q : α → Bool) (f : α → ℕ) :
    ((l.filter q).map f).sum ≤ (l.map f).sum := by
  induction l with | nil => simp | cons _ _ ih =>
    rw [List.filter_cons]; split_ifs <;> simp only [List.map_cons, List.sum_cons] <;> omega

private theorem gateStep_foldl_bound [DecidableEq H]
    (budget : Lane → ℕ × ℕ) (cost : Option (ℕ × ℕ) → ℕ) (window now : ℝ)
    (l : Lane) (dst : H) (xs : List (H × Msg H R ℝ × Option (ℕ × ℕ)))
    (acc : (Lane → H → List (ℝ × ℕ)) × List (H × Msg H R ℝ × Option (ℕ × ℕ))) :
    let q : ℝ × ℕ → Bool := fun e => decide (now - e.1 ≤ window)
    let same := xs.filter fun a => decide (a.2.1.lane = l ∧ a.1 = dst)
    ((xs.foldl (gateStep budget cost window now) acc).1 l dst |>.filter q).length
        ≤ ((acc.1 l dst).filter q).length + same.length
      ∧ (((xs.foldl (gateStep budget cost window now) acc).1 l dst |>.filter q).map Prod.snd).sum
        ≤ (((acc.1 l dst).filter q).map Prod.snd).sum + (same.map fun a => cost a.2.2).sum := by
  intro q; induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
      dsimp only [List.foldl_cons]; have hih := ih (gateStep budget cost window now acc a)
      set lg' := (gateStep budget cost window now acc a).1
      have hstep : ((lg' l dst).filter q).length
            ≤ ((acc.1 l dst).filter q).length + (if a.2.1.lane = l ∧ a.1 = dst then 1 else 0)
          ∧ (((lg' l dst).filter q).map Prod.snd).sum
            ≤ (((acc.1 l dst).filter q).map Prod.snd).sum
              + (if a.2.1.lane = l ∧ a.1 = dst then cost a.2.2 else 0) := by
        dsimp only [lg', gateStep]; by_cases hld : a.2.1.lane = l ∧ a.1 = dst
        · obtain ⟨hl, hd⟩ := hld; simp only [hl, hd, and_self, ↓reduceIte]; split_ifs
          · simp only [Function.update_self]
            refine ⟨(List.length_filter_le _ _).trans ?_, (filter_map_sum_le _ _ _).trans ?_⟩ <;>
              (simp only [List.length_append, List.length_singleton, List.map_append,
                List.map_singleton, List.sum_append, List.sum_singleton]; dsimp only [q]; omega)
          · simp only [Function.update_self]
            exact ⟨(List.length_filter_le _ _).trans (by dsimp only [q]; omega),
              (filter_map_sum_le _ _ _).trans (by dsimp only [q]; omega)⟩
        · simp only [hld, ↓reduceIte, Nat.add_zero]
          have hne : ∀ lst, (Function.update acc.1 a.2.1.lane
              (Function.update (acc.1 a.2.1.lane) a.1 lst)) l dst = acc.1 l dst := fun _ => by
            by_cases hl : l = a.2.1.lane
            · subst hl; rw [Function.update_self]
              exact Function.update_of_ne (fun hd => hld ⟨rfl, hd.symm⟩) _ _
            · exact congrFun (Function.update_of_ne hl _ _) dst
          split_ifs <;> simp only [hne, le_rfl, and_self]
      dsimp only at hih ⊢; rw [List.filter_cons]; by_cases hld : a.2.1.lane = l ∧ a.1 = dst <;>
        (simp only [hld, and_self, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.length_cons, List.map_cons, List.sum_cons, Nat.add_zero] at hstep ⊢; omega)

private theorem gateStep_foldl_mem_out [DecidableEq H]
    (budget : Lane → ℕ × ℕ) (cost : Option (ℕ × ℕ) → ℕ) (window now : ℝ)
    (xs : List (H × Msg H R ℝ × Option (ℕ × ℕ)))
    (acc : (Lane → H → List (ℝ × ℕ)) × List (H × Msg H R ℝ × Option (ℕ × ℕ)))
    {y : H × Msg H R ℝ × Option (ℕ × ℕ)} (hy : y ∈ acc.2) :
    y ∈ (xs.foldl (gateStep budget cost window now) acc).2 := by
  induction xs generalizing acc with | nil => exact hy | cons _ _ ih =>
    apply ih; unfold gateStep; dsimp only; split_ifs
    · exact List.mem_append_left _ hy
    · exact hy

/-- **Deterministic `gateSends` non-drop theorem (`gateSends_preserves_of_budget`):**
any candidate `c ∈ cands` passes `gateSends` whenever recent log entries plus all candidates in
`cands` on `(c.lane, c.dest)` fit within `budget c.lane`. -/
theorem gateSends_preserves_of_budget [DecidableEq H]
    (budget : Lane → ℕ × ℕ) (cost : Option (ℕ × ℕ) → ℕ) (window now : ℝ)
    (log : Lane → H → List (ℝ × ℕ)) (cands : List (H × Msg H R ℝ × Option (ℕ × ℕ)))
    {c : H × Msg H R ℝ × Option (ℕ × ℕ)} (hc : c ∈ cands)
    (hmsg : ((log c.2.1.lane c.1).filter fun e => decide (now - e.1 ≤ window)).length
      + (cands.filter fun a => decide (a.2.1.lane = c.2.1.lane ∧ a.1 = c.1)).length
        ≤ (budget c.2.1.lane).1)
    (hfr : (((log c.2.1.lane c.1).filter fun e => decide (now - e.1 ≤ window)).map Prod.snd).sum
      + ((cands.filter fun a => decide (a.2.1.lane = c.2.1.lane ∧ a.1 = c.1)).map
          fun a => cost a.2.2).sum
        ≤ (budget c.2.1.lane).2) :
    c ∈ (gateSends budget cost window now log cands).2 := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hc
  unfold gateSends; rw [List.foldl_append, List.foldl_cons]
  have hpre := gateStep_foldl_bound budget cost window now c.2.1.lane c.1 pre (log, [])
  have hfilt : (pre ++ c :: suf).filter (fun a => decide (a.2.1.lane = c.2.1.lane ∧ a.1 = c.1))
      = pre.filter (fun a => decide (a.2.1.lane = c.2.1.lane ∧ a.1 = c.1))
        ++ c :: suf.filter (fun a => decide (a.2.1.lane = c.2.1.lane ∧ a.1 = c.1)) := by
    rw [List.filter_append, List.filter_cons]; simp
  rw [hfilt, List.length_append, List.length_cons] at hmsg
  rw [hfilt, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hfr
  dsimp only at hpre; apply gateStep_foldl_mem_out; unfold gateStep; dsimp only
  split_ifs with hcond
  · exact List.mem_append_right _ (List.mem_singleton_self c)
  · exfalso; exact hcond ⟨Nat.le_trans (Nat.add_le_add_right hpre.1 1) (by omega),
      Nat.le_trans (Nat.add_le_add_right hpre.2 (cost c.2.2)) (by omega)⟩

/-- Number of recent sends on `(l, dst)` within `[now - physRateBound, now]`. -/
def laneRecentLen (log : Lane → H → List (ℝ × ℕ)) (l : Lane) (dst : H) (now : ℝ) : ℕ :=
  ((log l dst).filter fun e => decide (now - e.1 ≤ physRateBound)).length

/-- Sum of recent frame costs on `(l, dst)` within `[now - physRateBound, now]`. -/
def laneRecentFrames (log : Lane → H → List (ℝ × ℕ)) (l : Lane) (dst : H) (now : ℝ) : ℕ :=
  (((log l dst).filter fun e => decide (now - e.1 ≤ physRateBound)).map Prod.snd).sum

private def ctrlCnt [DecidableEq H] (l : Lane) (dst : H) (xs : List (H × Msg H R ℝ)) : ℕ :=
  (((xs.map fun c => (c.1, c.2, (none : Option (ℕ × ℕ)))).filter
    fun a => decide (a.2.1.lane = l ∧ a.1 = dst)).length)

private theorem ctrlCnt_append [DecidableEq H] (l : Lane) (dst : H) (xs ys : List (H × Msg H R ℝ)) :
    ctrlCnt l dst (xs ++ ys) = ctrlCnt l dst xs + ctrlCnt l dst ys := by
  simp [ctrlCnt, List.map_append, List.filter_append]

private theorem filter_eq_length_le_one_of_nodup {α : Type*} [DecidableEq α] {l : List α}
    (hn : l.Nodup) (x : α) : (l.filter fun y => decide (y = x)).length ≤ 1 := by
  induction l with | nil => simp | cons a tl ih =>
    obtain ⟨ha, htl⟩ := List.nodup_cons.mp hn; rw [List.filter_cons]; by_cases h : a = x
    · subst h; rw [List.filter_eq_nil_iff.mpr fun y hy => by
        simp [show y ≠ a from fun hEq => ha (hEq ▸ hy)]]; simp
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; exact ih htl

private theorem filter_ctrl_zero_sum [DecidableEq H] (cfg : UnifiedConfig H R ℝ) (l : Lane)
    (dst : H) (xs : List (H × Msg H R ℝ)) :
    (((xs.map fun c => (c.1, c.2, (none : Option (ℕ × ℕ)))).filter
      fun a => decide (a.2.1.lane = l ∧ a.1 = dst)).map
        fun a => if a.2.2.isSome then cfg.capBlock else 0).sum = 0 :=
  List.sum_eq_zero fun _ hy => by
    rw [List.mem_map] at hy; obtain ⟨_, hx, rfl⟩ := hy
    have hm := List.mem_of_mem_filter hx; rw [List.mem_map] at hm; obtain ⟨_, -, rfl⟩ := hm; rfl

private theorem ctrlCnt_eq_zero [DecidableEq H] {l : Lane} {dst : H} {xs : List (H × Msg H R ℝ)}
    (h : ∀ x ∈ xs, x.2.lane ≠ l) : ctrlCnt l dst xs = 0 := by
  unfold ctrlCnt; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro a ha; rw [List.mem_map] at ha; obtain ⟨x, hx, rfl⟩ := ha; simp [h x hx]

private theorem ctrlCnt_filterMap_le_one [DecidableEq H] {l : Lane} {dst : H} {ps : List H}
    (hnd : ps.Nodup) (f : H → Option (H × Msg H R ℝ)) (hf : ∀ d x, f d = some x → x.1 = d) :
    ctrlCnt l dst (ps.filterMap f) ≤ 1 := by
  have haux : ∀ qs : List H, ctrlCnt l dst (qs.filterMap f)
      ≤ (qs.filter fun d => decide (d = dst)).length := fun qs => by
    induction qs with
    | nil => simp [ctrlCnt]
    | cons a tl ih =>
        unfold ctrlCnt at ih ⊢; rw [List.filterMap_cons, List.filter_cons]
        cases hfa : f a with
        | none => split_ifs <;> simp_all; omega
        | some x =>
            have hx1 : x.1 = a := hf a x hfa
            simp only [List.map_cons, List.filter_cons]
            by_cases ha : a = dst
            · subst ha; split_ifs <;> simp_all; omega
            · simp only [hx1, ha, and_false, decide_false, Bool.false_eq_true, ↓reduceIte]; exact ih
  exact (haux ps).trans (filter_eq_length_le_one_of_nodup hnd dst)

private theorem ctrlCnt_map_le_one [DecidableEq H] {l : Lane} {dst : H} {ps : List H}
    (hnd : ps.Nodup) (f : H → Msg H R ℝ) : ctrlCnt l dst (ps.map fun d => (d, f d)) ≤ 1 := by
  rw [show (ps.map fun d => (d, f d)) = ps.filterMap fun d => some (d, f d) by
    induction ps <;> simp [*]]
  exact ctrlCnt_filterMap_le_one hnd _ fun _ _ h => (congrArg Prod.fst (Option.some.inj h)).symm

private theorem unifiedStepTimer_emits_ctrl [DecidableEq H] (cfg : UnifiedConfig H R ℝ)
    (up : UnifiedParams ℝ) (h : H) (st : UnifiedState H R ℝ) (now : ℝ) {dst : H} {msg : Msg H R ℝ}
    (hmem : (dst, msg) ∈ (unifiedStepTimer cfg up h
      (if st.ticking then st else { st with epochStart := now }) now).ctrl)
    (hcnt : ctrlCnt msg.lane dst (unifiedStepTimer cfg up h
      (if st.ticking then st else { st with epochStart := now }) now).ctrl ≤ 1)
    (hmsg : laneRecentLen st.log msg.lane dst now + 1 ≤ (unifiedLaneBudget up.base msg.lane).1)
    (hfr0 : laneRecentFrames st.log msg.lane dst now = 0) :
    (dst, msg, none)
      ∈ (unifiedStepHost Nat.floor Int.floor cfg up h st ⟨now, .timer⟩).2.sends := by
  unfold unifiedStepHost; dsimp only
  set st0 := if st.ticking then st else { st with epochStart := now }
  have hlog : st0.log = st.log := by dsimp only [st0]; split_ifs <;> rfl
  have hao : (unifiedStepTimer cfg up h st0 now).audio = [] := by
    unfold unifiedStepTimer; dsimp only; by_cases hh : h = cfg.sender <;> simp [hh]
  have hlog' : (unifiedStepTimer cfg up h st0 now).state.log = st.log := by
    unfold unifiedStepTimer; dsimp only; by_cases hh : h = cfg.sender <;> simp [hh, hlog]
  simp only [hao, ite_self, List.map_nil, List.nil_append, hlog']
  refine gateSends_preserves_of_budget _ _ _ _ _ _ (List.mem_map.mpr ⟨(dst, msg), hmem, rfl⟩) ?_ ?_
  · dsimp only; unfold laneRecentLen at hmsg; unfold ctrlCnt at hcnt; omega
  · dsimp only; unfold laneRecentFrames at hfr0
    rw [hfr0, filter_ctrl_zero_sum cfg msg.lane dst]; exact Nat.zero_le _

private theorem unifiedStepTimer_ctrl_cnt_le_one [DecidableEq H] (cfg : UnifiedConfig H R ℝ)
    (up : UnifiedParams ℝ) (h : H) (st0 : UnifiedState H R ℝ) (now : ℝ) (dst : H) (l : Lane)
    (hl : l = .ping ∨ l = .pong ∨ (h = cfg.sender ∧ l = .report)) :
    ctrlCnt l dst (unifiedStepTimer cfg up h st0 now).ctrl ≤ 1 := by
  have hndP : (cfg.peers h).Nodup := (List.nodup_dedup _).filter _
  have hmap_z : ∀ (ps : List H) (f : H → Msg H R ℝ), (∀ d, (f d).lane ≠ l) →
      ctrlCnt l dst (ps.map fun d => (d, f d)) = 0 := fun _ _ hf =>
    ctrlCnt_eq_zero fun _ hx => by obtain ⟨d, -, rfl⟩ := List.mem_map.mp hx; exact hf d
  have hping_z : l ≠ .ping → ctrlCnt l dst ((cfg.peers h).map fun d =>
      (d, Msg.ping (H := H) (R := R) now)) = 0 := fun hne => hmap_z _ _ fun _ => hne.symm
  have hpong_z : l ≠ .pong → ctrlCnt l dst ((cfg.peers h).filterMap fun d =>
      (st0.pend d).map fun x => (d, Msg.pong (H := H) (R := R) x.1 x.2 now)) = 0 := fun hne =>
    ctrlCnt_eq_zero fun _ hx => by
      obtain ⟨_, -, hd⟩ := List.mem_filterMap.mp hx
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hd; exact hne.symm
  have hping1 := ctrlCnt_map_le_one (l := l) (dst := dst) hndP fun _ => (Msg.ping now : Msg H R ℝ)
  have hpong1 := ctrlCnt_filterMap_le_one (l := l) (dst := dst) hndP
    (fun d => (st0.pend d).map fun x => (d, Msg.pong (H := H) (R := R) x.1 x.2 now))
    fun _ _ hx => by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hx; rfl
  unfold unifiedStepTimer
  by_cases hh : h = cfg.sender
  · subst hh; simp only [↓reduceIte, ctrlCnt_append]
    let sf : H → Msg H R ℝ := fun d => Msg.sync (H := H) (unifiedSyncFor cfg up.base
      (unifiedStepTimer cfg up cfg.sender st0 now).state d)
    have hsync1 := ctrlCnt_map_le_one (ps := cfg.remotes) (l := l) (dst := dst)
      ((List.nodup_dedup _).filter _) sf
    have hsync_z : l ≠ .report → ctrlCnt l dst (cfg.remotes.map fun d => (d, sf d)) = 0 :=
      fun hne => hmap_z cfg.remotes sf fun _ => hne.symm
    dsimp only [sf, unifiedStepTimer] at hsync1 hsync_z; simp only [↓reduceIte] at hsync1 hsync_z
    rcases hl with rfl | rfl | ⟨-, rfl⟩
    · have := hpong_z (by decide); have := hsync_z (by decide); omega
    · have := hping_z (by decide); have := hsync_z (by decide); omega
    · have := hping_z (by decide); have := hpong_z (by decide); omega
  · simp only [hh, ↓reduceIte, ctrlCnt_append]
    have hpp : l = .ping ∨ l = .pong :=
      hl.elim Or.inl fun h2 => h2.elim Or.inr fun h3 => (hh h3.1).elim
    have hrep0 : ctrlCnt l dst (if st0.ready then (cfg.peers h).filterMap fun d =>
        if d = cfg.sender then none else
          (unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds up.knobs.slopePenFrac
            up.base now (st0.probes d)).map
          fun e => (cfg.sender, Msg.edgeReport (H := H) (R := R) d e) else []) = 0 :=
      ctrlCnt_eq_zero fun _ hx => by
        split_ifs at hx
        · obtain ⟨_, -, hd⟩ := List.mem_filterMap.mp hx; split_ifs at hd
          obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hd
          rcases hpp with rfl | rfl <;> simp [Msg.lane]
        · cases hx
    have hfb0 : ctrlCnt l dst (if !((cfg.speakersOn h).any fun r =>
          0 < (st0.curRoundStats r).total) ∧ st0.missing.isEmpty then []
        else [(cfg.sender, Msg.feedback (H := H) st0.epochId st0.missing
          ((cfg.speakersOn h).map fun r => (r, st0.curRoundStats r)))]) = 0 :=
      ctrlCnt_eq_zero fun _ hx => by
        split_ifs at hx
        · cases hx
        · rw [List.mem_singleton] at hx; subst hx; rcases hpp with rfl | rfl <;> simp [Msg.lane]
    rcases hpp with rfl | rfl
    · have := hpong_z (by decide); omega
    · have := hping_z (by decide); omega

/-- Timer on `h` with `.ping` budget room emits `(dst, .ping now, none)` for `dst ∈ cfg.peers h`. -/
theorem unifiedStepTimer_emits_ping_of_budget [DecidableEq H] (cfg : UnifiedConfig H R ℝ)
    (up : UnifiedParams ℝ) (h : H) (st : UnifiedState H R ℝ) (now : ℝ) {dst : H}
    (hdst : dst ∈ cfg.peers h) (hmsg : laneRecentLen st.log .ping dst now + 1 ≤ up.base.pingMsgs)
    (hfr0 : laneRecentFrames st.log .ping dst now = 0) :
    (dst, Msg.ping now, none)
      ∈ (unifiedStepHost Nat.floor Int.floor cfg up h st ⟨now, .timer⟩).2.sends := by
  refine unifiedStepTimer_emits_ctrl cfg up h st now ?_
    (unifiedStepTimer_ctrl_cnt_le_one cfg up h _ now dst .ping (Or.inl rfl)) hmsg hfr0
  unfold unifiedStepTimer; dsimp only
  by_cases hh : h = cfg.sender
  · subst hh; simp [hdst]
  · simp [hh, hdst]

/-- Timer on `h` with `st.pend dst = some (t1, t2)` and `.pong` budget room emits `.pong`. -/
theorem unifiedStepTimer_emits_pong_of_budget [DecidableEq H] (cfg : UnifiedConfig H R ℝ)
    (up : UnifiedParams ℝ) (h : H) (st : UnifiedState H R ℝ) (now : ℝ) {dst : H} {t1 t2 : ℝ}
    (hdst : dst ∈ cfg.peers h) (hpend : st.pend dst = some (t1, t2))
    (hmsg : laneRecentLen st.log .pong dst now + 1 ≤ up.base.pongMsgs)
    (hfr0 : laneRecentFrames st.log .pong dst now = 0) :
    (dst, Msg.pong t1 t2 now, none)
      ∈ (unifiedStepHost Nat.floor Int.floor cfg up h st ⟨now, .timer⟩).2.sends := by
  refine unifiedStepTimer_emits_ctrl cfg up h st now ?_
    (unifiedStepTimer_ctrl_cnt_le_one cfg up h _ now dst .pong (Or.inr (Or.inl rfl))) hmsg hfr0
  set st0 := if st.ticking then st else { st with epochStart := now }
  have hpd : st0.pend dst = some (t1, t2) := by dsimp only [st0]; split_ifs <;> exact hpend
  have hp : (dst, Msg.pong (H := H) (R := R) t1 t2 now)
      ∈ (cfg.peers h).filterMap fun d => (st0.pend d).map fun x => (d, Msg.pong x.1 x.2 now) :=
    List.mem_filterMap.mpr ⟨dst, hdst, by simp [hpd]⟩
  unfold unifiedStepTimer; dsimp only; by_cases hh : h = cfg.sender
  · subst hh; simp only [↓reduceIte]; exact List.mem_append_right _ hp
  · simp only [hh, ↓reduceIte]; exact List.mem_append_right _ hp

/-- Timer on `cfg.sender` with `.report` budget room emits `.sync` to every `dst ∈ cfg.remotes`. -/
theorem unifiedStepTimer_emits_sync_of_budget [DecidableEq H] (cfg : UnifiedConfig H R ℝ)
    (up : UnifiedParams ℝ) (st : UnifiedState H R ℝ) (now : ℝ) {dst : H}
    (hdst : dst ∈ cfg.remotes)
    (hmsg : laneRecentLen st.log .report dst now + 1 ≤ up.base.reportMsgs)
    (hfr0 : laneRecentFrames st.log .report dst now = 0) :
    let st1 := (unifiedStepTimer cfg up cfg.sender
      (if st.ticking then st else { st with epochStart := now }) now).state
    (dst, Msg.sync (unifiedSyncFor cfg up.base st1 dst), none)
      ∈ (unifiedStepHost Nat.floor Int.floor cfg up cfg.sender st ⟨now, .timer⟩).2.sends := by
  refine unifiedStepTimer_emits_ctrl cfg up cfg.sender st now ?_
    (unifiedStepTimer_ctrl_cnt_le_one cfg up cfg.sender _ now dst .report
      (Or.inr (Or.inr ⟨rfl, rfl⟩))) hmsg hfr0
  unfold unifiedStepTimer; simp only [↓reduceIte]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨dst, hdst, rfl⟩))

private theorem unifiedStepHanded_audio_bounds [DecidableEq H] (cfg : UnifiedConfig H R ℝ)
    (up : UnifiedParams ℝ) (st0 : UnifiedState H R ℝ) (now : ℝ) (frames : List (ℕ × ℝ))
    (rep : ℝ) (dst : H) :
    (∀ a ∈ (unifiedStepHanded cfg up cfg.sender st0 now frames rep).audio,
        a.2.1.lane = .audioFresh)
      ∧ ((((unifiedStepHanded cfg up cfg.sender st0 now frames rep).audio.map
          fun a => (a.1, a.2.1, some a.2.2)).filter
            fun a => decide (a.2.1.lane = .audioFresh ∧ a.1 = dst)).length
          ≤ 1 + up.base.fecParities) := by
  cases frames with
  | nil =>
      have h0 : (unifiedStepHanded cfg up cfg.sender st0 now [] rep).audio = [] := by
        unfold unifiedStepHanded; simp [List.flatMap_eq_nil_iff]
      simp [h0]
  | cons _ _ =>
      have hflat : ∀ (perDst : H → List (H × Msg H R ℝ × ℕ × ℕ)) (m : ℕ),
          (∀ d, (perDst d).length ≤ m) → (∀ d x, x ∈ perDst d → x.1 = d) →
          ∀ rs : List H, (((rs.flatMap perDst).map fun a => (a.1, a.2.1, some a.2.2)).filter
              fun a => decide (a.2.1.lane = .audioFresh ∧ a.1 = dst)).length
            ≤ (rs.filter fun d => decide (d = dst)).length * m := fun perDst m hlen hdst rs => by
        induction rs with
        | nil => simp
        | cons d _ ih =>
            rw [List.flatMap_cons, List.map_append, List.filter_append, List.length_append,
              List.filter_cons]
            by_cases hd : d = dst
            · subst hd
              have h1 : (((perDst d).map fun a => (a.1, a.2.1, some a.2.2)).filter
                  fun a => decide (a.2.1.lane = .audioFresh ∧ a.1 = d)).length ≤ m :=
                (List.length_filter_le _ _).trans (by rw [List.length_map]; exact hlen d)
              simp only [decide_true, ↓reduceIte, List.length_cons, Nat.add_mul, one_mul]; omega
            · have h0 : (((perDst d).map fun a => (a.1, a.2.1, some a.2.2)).filter
                  fun a => decide (a.2.1.lane = .audioFresh ∧ a.1 = dst)) = [] :=
                List.filter_eq_nil_iff.mpr fun _ hx => by
                  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; simp [hdst d a ha, hd]
              simp only [h0, List.length_nil, Nat.zero_add, hd, decide_false, Bool.false_eq_true,
                ↓reduceIte]; exact ih
      unfold unifiedStepHanded; simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have h2 := filter_eq_length_le_one_of_nodup (l := cfg.remotes)
        ((List.nodup_dedup _).filter _) dst
      refine ⟨fun a ha => ?_, (hflat _ (1 + up.base.fecParities) (fun d => by
            cases hpi : pacedParityIdx (up.base.fecK : ℕ)
                (min up.base.fecParities (st0.fecPar d)) st0.capCount with
            | none => simp
            | some j =>
                dsimp only; split_ifs <;> simp only [List.length_cons, List.length_nil]
                · have : 0 < min up.base.fecParities (st0.fecPar d) := by
                    unfold pacedParityIdx at hpi; dsimp only at hpi
                    split_ifs at hpi <;> omega
                  omega
                · omega)
        (fun d x hx => ?_) cfg.remotes).trans
          (by simpa using Nat.mul_le_mul_right (1 + up.base.fecParities) h2)⟩
      · obtain ⟨_, -, hd⟩ := List.mem_flatMap.mp ha
        rcases List.mem_cons.mp hd with rfl | hp; · rfl
        · cases hpi : pacedParityIdx _ _ _ with
          | none => rw [hpi] at hp; cases hp
          | some j =>
              rw [hpi] at hp; dsimp only at hp; split_ifs at hp
              · rw [List.mem_singleton] at hp; subst hp; rfl
              · cases hp
      · rcases List.mem_cons.mp hx with rfl | hp; · rfl
        · cases hpi : pacedParityIdx _ _ _ with
          | none => rw [hpi] at hp; cases hp
          | some j =>
              rw [hpi] at hp; dsimp only at hp; split_ifs at hp
              · rw [List.mem_singleton] at hp; subst hp; rfl
              · cases hp

/-- Capture handover on `cfg.sender` with `.audioFresh` room for `1 + fecParities` symbols emits
every generated fresh audio symbol for `dst`. -/
theorem unifiedStepHanded_emits_audioFresh_of_budget [DecidableEq H]
    (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ) (st : UnifiedState H R ℝ)
    (now : ℝ) (frames : List (ℕ × ℝ)) (rep : ℝ) {dst : H}
    (hmsg : laneRecentLen st.log .audioFresh dst now + (1 + up.base.fecParities)
        ≤ up.base.freshMsgs)
    (hfr : laneRecentFrames st.log .audioFresh dst now
        + (1 + up.base.fecParities) * cfg.capBlock ≤ up.base.freshFrames) :
    let st0 := if st.ticking then st else { st with epochStart := now }
    ∀ a ∈ (unifiedStepHanded cfg up cfg.sender st0 now frames rep).audio, a.1 = dst →
      (a.1, a.2.1, some a.2.2)
        ∈ (unifiedStepHost Nat.floor Int.floor cfg up cfg.sender st
            ⟨now, .handed frames rep⟩).2.sends := by
  dsimp only; intro a ha hadst; unfold unifiedStepHost; dsimp only
  set st0 := if st.ticking then st else { st with epochStart := now }
  have hlog : (unifiedStepHanded cfg up cfg.sender st0 now frames rep).state.log = st.log := by
    unfold unifiedStepHanded; dsimp only [st0]; split_ifs <;> rfl
  obtain ⟨hlane, hcnt⟩ := unifiedStepHanded_audio_bounds cfg up st0 now frames rep dst
  have hsum_le : ∀ l : List (H × Msg H R ℝ × Option (ℕ × ℕ)),
      (l.map fun x => if x.2.2.isSome then cfg.capBlock else 0).sum ≤ l.length * cfg.capBlock := by
    intro l; induction l with | nil => simp | cons _ _ ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
      split_ifs <;> omega
  simp only [↓reduceIte, hlog, show (unifiedStepHanded cfg up cfg.sender st0 now frames rep).ctrl
    = [] from rfl, List.map_nil, List.append_nil]
  refine gateSends_preserves_of_budget _ _ _ _ _ _ (List.mem_map.mpr ⟨a, ha, rfl⟩) ?_ ?_
  · dsimp only; rw [hlane a ha, hadst]; dsimp only [unifiedLaneBudget]
    unfold laneRecentLen at hmsg; omega
  · dsimp only; rw [hlane a ha, hadst]; dsimp only [unifiedLaneBudget]
    unfold laneRecentFrames at hfr
    have := (hsum_le _).trans (Nat.mul_le_mul_right cfg.capBlock hcnt); omega

/-! ### 2.3 Bootstrap liveness: valid `.pong` → `.sync`/`.audio` → `ready = true` forever -/

/-- Whenever `xs` has a valid exchange and every exchange in `xs` satisfies
`now - p.adaptTime ≤ y.sendTime` (with `0 ≤ p.adaptTime`), `unifiedPeerEdge p now xs` succeeds
and returns an estimate fresh at `now`. -/
theorem unifiedPeerEdge_isSome_and_fresh_of_valid (slopeGridHalf knotEnds : ℕ+)
    (slopePenFrac : ℝ) (p : ProtocolParams ℝ) (now : ℝ)
    (hT : 0 ≤ p.adaptTime) (xs : List (EdgeObs ℝ)) {x : EdgeObs ℝ} (hx : x ∈ xs)
    (hvalid : 0 ≤ x.replyLag ∧ x.replyLag ≤ p.maxReplyLag ∧ 0 < x.rtt)
    (hrec : ∀ y ∈ xs, now - p.adaptTime ≤ y.sendTime) :
    ∃ e, unifiedPeerEdge slopeGridHalf knotEnds slopePenFrac p now xs = some e
      ∧ now - e.refTime ≤ p.adaptTime := by
  have hx_v : x ∈ validExchanges p.maxReplyLag xs :=
    List.mem_filter.mpr ⟨hx, decide_eq_true hvalid⟩
  have hmid : ∀ y ∈ validExchanges p.maxReplyLag xs, now - y.midTime ≤ p.adaptTime := fun y hy => by
    obtain ⟨hyx, hyv⟩ := List.mem_filter.mp hy; obtain ⟨hl0, -, hrtt⟩ := of_decide_eq_true hyv
    have := hrec y hyx; unfold EdgeObs.replyLag at hl0; unfold EdgeObs.rtt at hrtt
    unfold EdgeObs.midTime; linarith
  unfold unifiedPeerEdge driftCompOneWayEst; dsimp only
  split
  · rename_i harg; rw [List.argmin_eq_none.mp harg] at hx_v; cases hx_v
  · rename_i best harg
    have hbest := List.argmin_mem harg
    split
    · exact ⟨_, rfl, hmid best hbest⟩
    · rename_i y hrc
      exact ⟨_, rfl, hmid y (List.mem_of_mem_filter (hrc ▸ List.mem_cons_self ..))⟩
    · split; · exact ⟨_, rfl, by simp [hT]⟩
      · exact ⟨_, rfl, hmid best hbest⟩

private theorem mem_drop_getLast {α : Type*} {l : List α} (hne : l ≠ []) {k : ℕ} (hk : 1 ≤ k) :
    l.getLast hne ∈ l.drop (l.length - k) := by
  have hpos : 0 < l.length := List.length_pos_iff.mpr hne
  have hlt : (l.length - 1) - (l.length - k) < (l.drop (l.length - k)).length := by
    rw [List.length_drop]; omega
  have hmem := List.getElem_mem hlt; rw [List.getElem_drop] at hmem
  simpa only [show l.length - k + (l.length - 1 - (l.length - k)) = l.length - 1 by omega,
    ← List.getLast_eq_getElem hne] using hmem

private theorem codedState_sendAll_inFlight_subset [DecidableEq H] {Msg : Type} (w : World H R)
    (src : H) (t : Time) (held : Finset ℕ) (sends : List (H × Msg × CodedSend))
    (st : CodedState H R Msg) {m : InFlight H (Msg × CodedSend)} (hm : m ∈ st.inFlight) :
    m ∈ (st.sendAll w src t held sends).inFlight := by
  induction sends generalizing st with
  | nil => exact hm
  | cons a _ ih =>
      apply ih; unfold CodedState.send; dsimp only
      cases w.network.deliver src a.1 t (st.sentCount src a.1) with
      | none => exact hm | some _ => exact List.mem_append_left _ hm

/-- **In-flight arrival liveness (`exists_arrival_step_of_mem_inFlight`):** in any non-Zeno coded
run, every message `m ∈ (σ.states w la n₀).inFlight` is delivered at some step `n ≥ n₀`. -/
theorem exists_arrival_step_of_mem_inFlight [DecidableEq H] {Msg : Type}
    (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+)
    (hnonZeno : ∀ T : Time, ∃ k, T < σ.eventTime w la k)
    {n₀ : ℕ} {m : InFlight H (Msg × CodedSend)} (hm : m ∈ (σ.states w la n₀).inFlight) :
    ∃ n ≥ n₀, ∃ q,
      earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due = some (.arrival q)
      ∧ (σ.states w la n).inFlight[q]? = some m := by
  classical
  have hle_arr : ∀ k, m ∈ (σ.states w la k).inFlight → σ.eventTime w la k ≤ m.arrival := by
    intro k hmk; obtain ⟨q, hq, hmq⟩ := List.getElem_of_mem hmk; set st := σ.states w la k
    obtain ⟨e, he⟩ := earliest_exists (st.toState.key w) st.toState.due_ne_nil
    unfold CodedSolution.eventTime; rw [he]
    exact ((earliest_spec _ _ e he).2 (.arrival q) (by
      unfold State.due; simp only [List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inr ⟨q, hq, rfl⟩))).trans_eq (by
        unfold State.key; simp only [List.getElem?_eq_getElem hq, Option.map_some, Option.getD_some]
        exact congrArg InFlight.arrival hmq)
  obtain ⟨N, hN⟩ := hnonZeno m.arrival
  have hex : ∃ k, n₀ ≤ k ∧ m ∉ (σ.states w la k).inFlight :=
    ⟨N, by by_contra hlt; linarith [σ.eventTime_mono w la (Nat.le_of_not_ge hlt), hle_arr n₀ hm],
      fun h => not_le.mpr hN (hle_arr N h)⟩
  set k₀ := Nat.find hex; have hk₀ := Nat.find_spec hex
  have hk₀_gt : n₀ < k₀ := lt_of_le_of_ne hk₀.1 fun h => hk₀.2 (by dsimp only [k₀] at h; rwa [← h])
  set n := k₀ - 1; have hn_ge : n₀ ≤ n := by omega
  have hn_mem : m ∈ (σ.states w la n).inFlight := by
    by_contra hnot; exact Nat.find_min hex (show n < k₀ by omega) ⟨hn_ge, hnot⟩
  have hn_not : m ∉ ((σ.states w la n).step σ w la).inFlight := by
    change m ∉ (σ.states w la (n + 1)).inFlight; rw [show n + 1 = k₀ by omega]; exact hk₀.2
  have hkeep : ∀ (cs0 : CodedState H R Msg) h₀ t obs, m ∈ cs0.inFlight →
      m ∈ (cs0.handle σ w la h₀ t obs).inFlight := fun cs0 _ _ _ h =>
    codedState_sendAll_inFlight_subset w _ _ _ _ _ (show m ∈ (cs0.observe _ _ _ _).inFlight from h)
  unfold CodedState.step at hn_not
  cases he : earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due with
  | none => rw [he] at hn_not; exact (hn_not hn_mem).elim
  | some due =>
      rw [he] at hn_not; cases due with
      | handed _ | asked _ _ => exact (hn_not (hkeep _ _ _ _ hn_mem)).elim
      | timer q =>
          dsimp only at hn_not; cases hq : (σ.states w la n).timers[q]? with
          | none => rw [hq] at hn_not; exact (hn_not hn_mem).elim
          | some _ =>
              rw [hq] at hn_not; dsimp only at hn_not; exact (hn_not (hkeep _ _ _ _ hn_mem)).elim
      | arrival q =>
          dsimp only at hn_not; cases hq : (σ.states w la n).inFlight[q]? with
          | none => rw [hq] at hn_not; exact (hn_not hn_mem).elim
          | some m' =>
              rw [hq] at hn_not; dsimp only at hn_not
              by_cases heq : m' = m
              · subst heq; exact ⟨n, hn_ge, q, he, hq⟩
              · exfalso; refine hn_not (hkeep _ _ _ _ ?_)
                show m ∈ (σ.states w la n).inFlight.eraseIdx q
                obtain ⟨i, hi, him⟩ := List.getElem_of_mem hn_mem
                have hqi : i ≠ q := fun h => by
                  subst h; rw [List.getElem?_eq_getElem hi] at hq
                  exact heq ((Option.some.inj hq).symm.trans him)
                have hqlt := (List.getElem?_eq_some_iff.mp hq).1
                rcases lt_or_gt_of_ne hqi with hlt | hgt
                · have hl : i < ((σ.states w la n).inFlight.eraseIdx q).length := by
                    rw [List.length_eraseIdx_of_lt hqlt]; omega
                  simpa only [List.getElem_eraseIdx_of_lt hl hlt, him] using List.getElem_mem hl
                · have hl : i - 1 < ((σ.states w la n).inFlight.eraseIdx q).length := by
                    rw [List.length_eraseIdx_of_lt hqlt]; omega
                  simpa only [List.getElem_eraseIdx_of_ge hl (by omega : q ≤ i - 1),
                    show i - 1 + 1 = i by omega, him] using List.getElem_mem hl

private theorem arrival_step_views_self [DecidableEq H] {Msg : Type} (σ : CodedSolution H R Msg)
    (w : World H R) (la : ℕ+) {n q : ℕ} {m : InFlight H (Msg × CodedSend)}
    (he : earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due
      = some (.arrival q)) (hq : (σ.states w la n).inFlight[q]? = some m) :
    (σ.states w la (n + 1)).views m.destination = (σ.states w la n).views m.destination
      ++ [⟨(w.clock m.destination).read m.arrival,
          .received m.origin m.contents ((σ.states w la n).brought m)
            ((w.clock m.destination).read m.reached)⟩] := by
  change ((σ.states w la n).step σ w la).views m.destination = _
  unfold CodedState.step; rw [he]; dsimp only; rw [hq]; dsimp only
  rw [handle_views_eq, Function.update_self]

private theorem unifiedHostStateAt_ready_of_applySync [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+)
    (h : H) (n : ℕ) (t : ℝ) (brought : List ℕ) (info : SyncInfo R ℝ) (hr : info.ready = true) :
    let st := unifiedHostStateAt dep lookahead c u knobs w la h n
    let st0 := if st.ticking then st else { st with epochStart := t }
    let cap := (paramsOfDeployment dep lookahead c u knobs).base.cacheCap
    (unifiedApplySync knobs.latGrid { st0 with held := addHeld cap st0.held brought }
      info).ready = true := by
  dsimp only; set st := unifiedHostStateAt dep lookahead c u knobs w la h n
  refine unifiedApplySync_ready_of_info knobs.latGrid _ info (fun prev hp hpr => ?_) hr
  dsimp only at hp ⊢
  have h0 : (if st.ticking = true then st else { st with epochStart := t }).sync = st.sync
      ∧ (if st.ticking = true then st else { st with epochStart := t }).ready = st.ready := by
    split_ifs <;> exact ⟨rfl, rfl⟩
  rw [h0.2]; exact unifiedHostStateAt_syncReady_inv _ _ _ _ _ w la h n prev (h0.1 ▸ hp) hpr

/-- Arriving `.sync info` (`info.ready = true`) at remote `h ≠ dep.sender` locks `ready = true`. -/
theorem unifiedHostStateAt_ready_of_sync_arrival [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+)
    {h : H} (hh : h ≠ dep.sender) {n q : ℕ} {m : InFlight H (Msg H R ℝ × CodedSend)}
    {info : SyncInfo R ℝ} :
    let cs := (unifiedSolution dep lookahead c u knobs).states w la n
    earliest (cs.toState.key w) cs.toState.due = some (.arrival q) → cs.inFlight[q]? = some m →
      m.destination = h → m.contents.1 = .sync info → info.ready = true →
      ∀ {n' : ℕ}, n + 1 ≤ n' →
        (unifiedHostStateAt dep lookahead c u knobs w la h n').ready = true := by
  intro cs he hq hdst hmsg hr n' hn'
  refine unifiedHostStateAt_ready_mono dep lookahead c u knobs w la h hn' ?_
  have hv := hdst ▸ arrival_step_views_self _ w la he hq; unfold unifiedHostStateAt
  rw [hv, List.map_append, List.map_singleton, runUnifiedHostStep_append]
  unfold unifiedStepHost toHostEvent toObs
  simp only [hmsg, unifiedStepReceived, show h ≠ (UnifiedConfig.ofDeployment dep).sender from hh,
    ↓reduceIte]
  exact unifiedHostStateAt_ready_of_applySync _ _ _ _ _ w la h n _ _ _ hr

/-- Arriving `.audio ... info` from `dep.sender` with `info.ready = true` locks `ready = true`. -/
theorem unifiedHostStateAt_ready_of_audio_arrival [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+)
    {h : H} (hh : h ≠ dep.sender) {n q : ℕ} {m : InFlight H (Msg H R ℝ × CodedSend)}
    {seq first : ℕ} {capRead tgtLat : ℝ} {fresh : Bool} {info : SyncInfo R ℝ} :
    let cs := (unifiedSolution dep lookahead c u knobs).states w la n
    earliest (cs.toState.key w) cs.toState.due = some (.arrival q) → cs.inFlight[q]? = some m →
      m.origin = dep.sender → m.destination = h →
      m.contents.1 = .audio seq first capRead tgtLat fresh info → info.ready = true →
      ∀ {n' : ℕ}, n + 1 ≤ n' →
        (unifiedHostStateAt dep lookahead c u knobs w la h n').ready = true := by
  intro cs he hq horig hdst hmsg hr n' hn'
  refine unifiedHostStateAt_ready_mono dep lookahead c u knobs w la h hn' ?_
  have hv := hdst ▸ arrival_step_views_self _ w la he hq; unfold unifiedHostStateAt
  rw [hv, List.map_append, List.map_singleton, runUnifiedHostStep_append]
  unfold unifiedStepHost toHostEvent toObs
  simp only [hmsg, horig, unifiedStepReceived,
    show ¬ (h = (UnifiedConfig.ofDeployment dep).sender
      ∨ dep.sender ≠ (UnifiedConfig.ofDeployment dep).sender) from fun hc => hc.elim hh (· rfl),
    ↓reduceIte, unifiedReceiveAudio]
  exact unifiedHostStateAt_ready_of_applySync _ _ _ _ _ w la h n _ _ _ hr

/-- Whenever `dep.sender` holds a fresh direct edge `(dep.sender, h)`, `unifiedSyncFor` sets
`ready = true`. -/
theorem unifiedSyncFor_ready_of_fresh_edge [DecidableEq H] (cfg : UnifiedConfig H R ℝ)
    (p : ProtocolParams ℝ) (st : UnifiedState H R ℝ) (dst : H)
    (hf : (edgeLookup (freshEdges p.adaptTime st.blueRef st.edges) cfg.sender dst).isSome = true) :
    (unifiedSyncFor cfg p st dst).ready = true := hf

private theorem unifiedStepHost_sender_pong_sends [DecidableEq H] (cfg : UnifiedConfig H R ℝ)
    (up : UnifiedParams ℝ) (st : UnifiedState H R ℝ) (now : ℝ) (h : H) (t1 t2 t3 stamp : ℝ)
    (brought : List ℕ) (e : EdgeEst ℝ) :
    let st0 := if st.ticking then st else { st with epochStart := now }
    let kept := (st0.probes h ++ [EdgeObs.mk t1 t2 t3 stamp]).filter
      fun y => decide (now - up.base.adaptTime ≤ y.sendTime)
    let edges' := setEdge st0.edges cfg.sender h e
    let st2 : UnifiedState H R ℝ := { st0 with
      held := addHeld up.base.cacheCap st0.held brought
      probes := Function.update st0.probes h (kept.drop (kept.length - up.base.probeCap))
      edges := edges', blue := blindBlueSolve cfg up.base edges' now, blueRef := now }
    unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds up.knobs.slopePenFrac
      up.base now (kept.drop (kept.length - up.base.probeCap)) = some e →
      (edgeLookup (freshEdges up.base.adaptTime st.blueRef st.edges) cfg.sender h).isSome = false →
      laneRecentLen st.log .report h now + 1 ≤ up.base.reportMsgs →
      laneRecentFrames st.log .report h now = 0 →
      (unifiedStepHost Nat.floor Int.floor cfg up cfg.sender st
        ⟨now, .received h (.pong t1 t2 t3) brought stamp⟩).2.sends
        = [(h, Msg.sync (unifiedSyncFor cfg up.base st2 h), none)] := by
  intro st0 kept edges' st2 he hnr hmsg hfr; unfold unifiedStepHost; dsimp only
  dsimp only [st2, edges', kept, st0] at he ⊢
  cases htk : st.ticking <;> (
    simp only [htk, Bool.false_eq_true, ↓reduceIte, unifiedStepReceived, unifiedReceivePong,
      Function.update_self] at he ⊢
    rw [he, hnr]
    simp only [Bool.not_false, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.map_nil,
      List.nil_append, List.map_cons, gateSends, List.foldl_cons, List.foldl_nil, gateStep,
      Msg.lane, unifiedLaneBudget]
    split_ifs with hc'
    · rfl
    · exfalso; exact hc' ⟨hmsg, by unfold laneRecentFrames at hfr; rw [Nat.add_zero]; exact hfr.le⟩)

/-- **Closed-loop ping-pong-sync bootstrap liveness (`unifiedHostStateAt_ready_of_pingPongSync`):**
when `dep.sender` receives a valid recent `.pong` from remote host `h ≠ dep.sender` (on first
measurement `!wasReady`, with `.report` budget room and non-dropped `.sync` delivery) in a
non-Zeno run, `dep.sender` emits `.sync info` with `info.ready = true`, which arrives at some
step `n_arr ≥ n + 1` and locks `h.ready = true` for all `n' ≥ n_arr + 1`. -/
theorem unifiedHostStateAt_ready_of_pingPongSync [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs)
    (w : World H R) (la : ℕ+) {h : H} (hh : h ≠ dep.sender) {n q : ℕ}
    {m : InFlight H (Msg H R ℝ × CodedSend)} {t1 t2 t3 : ℝ} {t_arr : Time} :
    let σ := unifiedSolution dep lookahead c u knobs
    let cfg := UnifiedConfig.ofDeployment dep
    let up := paramsOfDeployment dep lookahead c u knobs
    let st := unifiedHostStateAt dep lookahead c u knobs w la dep.sender n
    let now := (w.clock dep.sender).read m.arrival
    let x : EdgeObs ℝ := ⟨t1, t2, t3, (w.clock dep.sender).read m.reached⟩
    (∀ T : Time, ∃ k, T < σ.eventTime w la k) →
      earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due = some (.arrival q) →
      (σ.states w la n).inFlight[q]? = some m →
      m.origin = h → m.destination = dep.sender → m.contents.1 = .pong t1 t2 t3 →
      (0 ≤ x.replyLag ∧ x.replyLag ≤ up.base.maxReplyLag ∧ 0 < x.rtt
        ∧ now - up.base.adaptTime ≤ x.sendTime) →
      (edgeLookup (freshEdges up.base.adaptTime st.blueRef st.edges) cfg.sender h).isSome = false →
      (laneRecentLen st.log .report h now + 1 ≤ up.base.reportMsgs
        ∧ laneRecentFrames st.log .report h now = 0) →
      w.network.deliver dep.sender h m.arrival ((σ.states w la n).sentCount dep.sender h)
        = some t_arr →
      ∃ n_arr ≥ n + 1, ∀ n' ≥ n_arr + 1,
        (unifiedHostStateAt dep lookahead c u knobs w la h n').ready = true := by
  intro σ cfg up st now x hnonZeno he hq horig hdst hmsg hvalid hnotReady hbud hdel
  set st0 := if st.ticking then st else { st with epochStart := now }
  set kept := (st0.probes h ++ [x]).filter fun y => decide (now - up.base.adaptTime ≤ y.sendTime)
  have hkept_eq : kept = (st0.probes h).filter
      (fun y => decide (now - up.base.adaptTime ≤ y.sendTime)) ++ [x] := by
    simp only [kept, List.filter_append, List.filter_cons, List.filter_nil,
      decide_eq_true hvalid.2.2.2, ↓reduceIte]
  have hx_drop : x ∈ kept.drop (kept.length - up.base.probeCap) := by
    have hne : kept ≠ [] := by rw [hkept_eq]; simp
    rw [show x = kept.getLast hne by simp [hkept_eq]]
    exact mem_drop_getLast hne (show 1 ≤ Nat.floor _ + 2 by omega)
  obtain ⟨e, he_eq, he_fresh⟩ := unifiedPeerEdge_isSome_and_fresh_of_valid
    up.knobs.slopeGridHalf up.knobs.knotEnds up.knobs.slopePenFrac up.base now
    hk.adaptTime_pos.le _ hx_drop
    ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1⟩ fun y hy =>
      of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_drop hy)).2
  let edges' := setEdge st0.edges dep.sender h e
  let st2 : UnifiedState H R ℝ := { st0 with
    held := addHeld up.base.cacheCap st0.held (((σ.states w la n).brought m).sort (· ≤ ·))
    probes := Function.update st0.probes h (kept.drop (kept.length - up.base.probeCap))
    edges := edges', blue := blindBlueSolve cfg up.base edges' now, blueRef := now }
  let info := unifiedSyncFor cfg up.base st2 h
  have hinfo_ready : info.ready = true := by
    have hsf : freshEdges up.base.adaptTime now edges'
        = setEdge (freshEdges up.base.adaptTime now st0.edges) dep.sender h e := by
      unfold edges' setEdge freshEdges
      rw [List.filter_append, List.filter_cons, List.filter_nil, decide_eq_true he_fresh]
      simp only [↓reduceIte, List.filter_filter]; congr 2; funext a; exact Bool.and_comm _ _
    show (edgeLookup (freshEdges up.base.adaptTime now edges') cfg.sender h).isSome = true
    rw [hsf]; change (edgeLookup (setEdge _ dep.sender h e) dep.sender h).isSome = true
    rw [edgeLookup_setEdge_self]; rfl
  have hsends_eq : (σ dep.sender ((σ.states w la n).views dep.sender
      ++ [⟨now, .received m.origin m.contents ((σ.states w la n).brought m)
        ((w.clock dep.sender).read m.reached)⟩])).sends = [(h, Msg.sync info, .raw ∅)] := by
    have hstep := unifiedStepHost_sender_pong_sends cfg up st now h t1 t2 t3
      ((w.clock dep.sender).read m.reached) (((σ.states w la n).brought m).sort (· ≤ ·)) e
      he_eq hnotReady hbud.1 hbud.2
    change ((runUnifiedHostStep Nat.floor Int.floor cfg up cfg.sender
      (((σ.states w la n).views dep.sender ++ [Event.mk now (.received m.origin m.contents
        ((σ.states w la n).brought m) ((w.clock dep.sender).read m.reached))]).map
          toHostEvent)).2.toCodedAction up.base.fecK cfg.capBlock).sends = _
    rw [List.map_append, List.map_singleton, runUnifiedHostStep_append]
    change ((unifiedStepHost Nat.floor Int.floor cfg up cfg.sender st _).2.toCodedAction
      up.base.fecK cfg.capBlock).sends = _
    rw [show toHostEvent ⟨now, .received m.origin m.contents ((σ.states w la n).brought m)
          ((w.clock dep.sender).read m.reached)⟩
        = ⟨now, .received h (.pong t1 t2 t3) (((σ.states w la n).brought m).sort (· ≤ ·))
          ((w.clock dep.sender).read m.reached)⟩ by simp [toHostEvent, toObs, horig, hmsg]]
    simp only [HostAction.toCodedAction, hstep, List.map_cons, List.map_nil, codedSendOf]; rfl
  let m_sync : InFlight H (Msg H R ℝ × CodedSend) :=
    ⟨t_arr, w.network.reach dep.sender h m.arrival ((σ.states w la n).sentCount dep.sender h),
      dep.sender, h, (Msg.sync info, .raw ∅), ∅⟩
  have hmem_fl : m_sync ∈ (σ.states w la (n + 1)).inFlight := by
    change m_sync ∈ ((σ.states w la n).step σ w la).inFlight
    unfold CodedState.step; rw [he]; dsimp only; rw [hq]; dsimp only [CodedState.handle]
    rw [hdst, hsends_eq]; unfold CodedState.sendAll CodedState.send CodedState.observe
    simp only [List.foldl_cons, List.foldl_nil, hdel]
    exact List.mem_append_right _ (List.mem_singleton_self m_sync)
  obtain ⟨n_arr, hn_ge, q', he', hq'⟩ := exists_arrival_step_of_mem_inFlight σ w la hnonZeno hmem_fl
  exact ⟨n_arr, hn_ge, fun n' hn' => unifiedHostStateAt_ready_of_sync_arrival dep lookahead c u
    knobs w la hh he' hq' rfl rfl hinfo_ready hn'⟩

/-! ### 2.4 Remote `capRef` update, `held` soundness, and remote held delivery -/

/-- When remote host `h ≠ dep.sender` holds a fresh `pongFence` and receives audio with
`st.rxMax.all (· ≤ seq)`, `unifiedReceiveAudio` refreshes `capRef` and sets `capRefRx = now`. -/
theorem unifiedReceiveAudio_updates_capRef_of_pongFence [DecidableEq H]
    (cfg : UnifiedConfig H R ℝ) (knobs : UnifiedKnobs ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : UnifiedState H R ℝ) (now : ℝ) (seq first : ℕ) (capRead tgtLat : ℝ) (brought : List ℕ)
    (t1 t3 t4 : ℝ) (hfence : st.pongFence = some (t1, t3, t4))
    (hseq : st.rxMax.all (· ≤ seq) = true)
    (hcap1 : now - t4
      ≤ (2 * p.maxLat + 2 * cfg.capBufDur + 2 * p.tick + 2 * knobs.ageSlack) * physRateBound)
    (hcap2 : t3 - capRead
      ≤ (2 * p.maxLat + 2 * cfg.capBufDur + 2 * p.tick + 2 * knobs.ageSlack) * physRateBound) :
    (unifiedReceiveAudio cfg knobs p h st now seq first capRead tgtLat brought).1.capRef
        = some (first, capRead, tgtLat)
      ∧ (unifiedReceiveAudio cfg knobs p h st now seq first capRead tgtLat brought).1.capRefRx
        = now := by
  unfold unifiedReceiveAudio
  simp only [hfence, hseq, hcap1, hcap2, and_self, decide_true, Bool.and_self, ↓reduceIte]

private theorem inHeld_insertHeld_imp {ranges : List (ℕ × ℕ)} (hwf : WellFormedHeld ranges)
    (n j : ℕ) (hj : InHeld (insertHeld ranges n) j) : j = n ∨ InHeld ranges j := by
  induction ranges with
  | nil =>
      obtain ⟨iv, hiv, h1, h2⟩ := hj
      simp only [insertHeld, List.mem_singleton] at hiv; subst hiv; exact Or.inl (by omega)
  | cons a rest ih =>
      rcases a with ⟨lo, hi⟩; have hlo : lo ≤ hi := hwf (lo, hi) (List.mem_cons_self ..)
      have hrest : WellFormedHeld rest := fun iv hiv => hwf iv (List.mem_cons_of_mem _ hiv)
      unfold insertHeld at hj; split_ifs at hj
      · obtain ⟨iv, hiv, h1, h2⟩ := hj; rcases List.mem_cons.mp hiv with rfl | hiv'
        · exact Or.inl (by omega)
        · exact Or.inr ⟨iv, hiv', h1, h2⟩
      · obtain ⟨iv, hiv, h1, h2⟩ := hj; rcases List.mem_cons.mp hiv with rfl | hiv'
        · exact if hjn : j = n then Or.inl hjn
            else Or.inr ⟨(lo, hi), List.mem_cons_self .., by omega, h2⟩
        · exact Or.inr ⟨iv, List.mem_cons_of_mem _ hiv', h1, h2⟩
      · exact Or.inr hj
      · cases rest with
        | nil =>
            obtain ⟨iv, hiv, h1, h2⟩ := hj; simp only [List.mem_singleton] at hiv; subst hiv
            exact if hjn : j = n then Or.inl hjn
              else Or.inr ⟨(lo, hi), List.mem_cons_self .., h1, by omega⟩
        | cons b rest2 =>
            rcases b with ⟨lo2, hi2⟩; dsimp only at hj
            have hlo2 : lo2 ≤ hi2 := hrest (lo2, hi2) (List.mem_cons_self ..)
            split_ifs at hj <;>
              (obtain ⟨iv, hiv, h1, h2⟩ := hj; rcases List.mem_cons.mp hiv with rfl | hiv')
            · exact if hjn : j = n then Or.inl hjn else if hjh : j ≤ hi
                then Or.inr ⟨(lo, hi), List.mem_cons_self .., h1, hjh⟩
                else Or.inr ⟨(lo2, hi2), List.mem_cons_of_mem _ (List.mem_cons_self ..),
                  by omega, h2⟩
            · exact Or.inr ⟨iv, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hiv'), h1, h2⟩
            · exact if hjn : j = n then Or.inl hjn
                else Or.inr ⟨(lo, hi), List.mem_cons_self .., h1, by omega⟩
            · exact Or.inr ⟨iv, List.mem_cons_of_mem _ hiv', h1, h2⟩
      · obtain ⟨iv, hiv, h1, h2⟩ := hj; rcases List.mem_cons.mp hiv with rfl | hiv'
        · exact Or.inr ⟨(lo, hi), List.mem_cons_self .., h1, h2⟩
        · exact (ih hrest ⟨iv, hiv', h1, h2⟩).imp_right fun ⟨iv', hiv'', h3, h4⟩ =>
            ⟨iv', List.mem_cons_of_mem _ hiv'', h3, h4⟩

private theorem foldl_insertHeld_all (frames : List ℕ) (ranges : List (ℕ × ℕ))
    (hwf : WellFormedHeld ranges) :
    WellFormedHeld (frames.foldl insertHeld ranges)
      ∧ (∀ j, InHeld (frames.foldl insertHeld ranges) j → InHeld ranges j ∨ j ∈ frames)
      ∧ (∀ j, InHeld ranges j → InHeld (frames.foldl insertHeld ranges) j) := by
  induction frames generalizing ranges with
  | nil => exact ⟨hwf, fun _ h => Or.inl h, fun _ h => h⟩
  | cons a _ ih =>
      obtain ⟨hwf', himp, hpres⟩ := ih (insertHeld ranges a) (wellFormedHeld_insertHeld hwf a)
      refine ⟨hwf', fun j hj => (himp j hj).elim (fun h1 => (inHeld_insertHeld_imp hwf a j h1).elim
        (fun hEq => Or.inr (hEq ▸ List.mem_cons_self ..)) Or.inl)
        (fun h2 => Or.inr (List.mem_cons_of_mem _ h2)),
        fun j hj => hpres j (inHeld_insertHeld_of_inHeld hwf hj a)⟩

private theorem wellFormedHeld_addHeld_and_imp (cap : ℕ) {ranges : List (ℕ × ℕ)}
    (hwf : WellFormedHeld ranges) (frames : List ℕ) :
    WellFormedHeld (addHeld cap ranges frames)
      ∧ ∀ j, InHeld (addHeld cap ranges frames) j → InHeld ranges j ∨ j ∈ frames := by
  obtain ⟨hwf', himp, -⟩ := foldl_insertHeld_all frames ranges hwf
  exact ⟨fun iv hiv => hwf' iv (List.mem_of_mem_drop hiv),
    fun j ⟨iv, hiv, h1, h2⟩ => himp j ⟨iv, List.mem_of_mem_drop hiv, h1, h2⟩⟩

private theorem unifiedStepHost_held_eq [DecidableEq H] (cfg : UnifiedConfig H R ℝ)
    (up : UnifiedParams ℝ) (h : H) (st : UnifiedState H R ℝ) (e : HostEvent H R ℝ) :
    (unifiedStepHost Nat.floor Int.floor cfg up h st e).1.held =
      match e.obs with
      | .handed frames _ => addHeld up.base.cacheCap st.held (frames.map Prod.fst)
      | .received _ _ brought _ => addHeld up.base.cacheCap st.held brought
      | .asked _ _ _ => st.held
      | .timer => st.held :=
  (unifiedStepHost_fields_inv cfg up h st e).2.1

/-- **Held-interval soundness (`unifiedHostStateAt_held_subset`):** at every step `n` and host `h`,
`st.held` is well-formed and every frame in `InHeld st.held` lies in `CodedState.held h`. -/
theorem unifiedHostStateAt_held_subset [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+) (h : H) (n : ℕ) :
    let st := unifiedHostStateAt dep lookahead c u knobs w la h n
    WellFormedHeld st.held
      ∧ ∀ j, InHeld st.held j
          → j ∈ ((unifiedSolution dep lookahead c u knobs).states w la n).held h := by
  set σ := unifiedSolution dep lookahead c u knobs
  set cfg := UnifiedConfig.ofDeployment dep
  set up := paramsOfDeployment dep lookahead c u knobs
  exact codedState_step_ind σ w la (fun views held _ =>
      let st := (runUnifiedHostStep Nat.floor Int.floor cfg up h ((views h).map toHostEvent)).1
      WellFormedHeld st.held ∧ ∀ j, InHeld st.held j → j ∈ held h)
    ⟨fun _ hiv => (List.not_mem_nil hiv).elim, fun _ ⟨_, hiv, _⟩ => (List.not_mem_nil hiv).elim⟩
    (fun cs ⟨ihWf, ihSub⟩ cs0 h₀ t obs hvs hhd _ _ => by
      dsimp only; rw [handle_views_eq, hvs, CodedState.handle_held, hhd]
      by_cases hh : h = h₀
      · subst hh; simp only [Function.update_self, ↓reduceIte, List.map_append,
          List.map_singleton, runUnifiedHostStep_append, unifiedStepHost_held_eq]
        cases obs with
        | handed frames _ =>
            obtain ⟨hwf', himp⟩ := wellFormedHeld_addHeld_and_imp _ ihWf (frames.map Prod.fst)
            exact ⟨hwf', fun j hj => (himp j hj).elim (Finset.mem_union_left _ ∘ ihSub j)
              fun h2 => Finset.mem_union_right _ (by simp [Observation.frames, h2])⟩
        | received _ _ brought _ =>
            obtain ⟨hwf', himp⟩ := wellFormedHeld_addHeld_and_imp _ ihWf (brought.sort (· ≤ ·))
            exact ⟨hwf', fun j hj => (himp j hj).elim (Finset.mem_union_left _ ∘ ihSub j)
              fun h2 => Finset.mem_union_right _ ((Finset.mem_sort (· ≤ ·)).mp h2)⟩
        | asked _ _ _ | timer => exact ⟨ihWf, fun j hj => Finset.mem_union_left _ (ihSub j hj)⟩
      · simp only [Function.update_of_ne hh, hh, ↓reduceIte]; exact ⟨ihWf, ihSub⟩) n

/-- If frame `j` is in `InHeld st.held` at step `n₀` and `st.held` does not exceed `cacheCap`
intervals at any step in `[n₀, N)`, then `j` remains in `InHeld st.held` at step `N`. -/
theorem unifiedHostStateAt_inHeld_mono_of_noEvict [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+)
    (h : H) {n₀ N j : ℕ} (hle : n₀ ≤ N) :
    let stAt := unifiedHostStateAt dep lookahead c u knobs w la h
    let cap := (paramsOfDeployment dep lookahead c u knobs).base.cacheCap
    InHeld (stAt n₀).held j →
      (∀ m, n₀ ≤ m → m < N → ∀ fs, (stAt (m + 1)).held = addHeld cap (stAt m).held fs →
        (fs.foldl insertHeld (stAt m).held).length ≤ cap) →
      InHeld (stAt N).held j := by
  intro stAt cap hj hnoEvict
  induction N, hle using Nat.le_induction with
  | base => exact hj
  | succ m hm ih =>
      have hj_m := ih fun k hk1 hk2 => hnoEvict k hk1 (Nat.lt_succ_of_lt hk2)
      have hadd : ∀ fs, (stAt (m + 1)).held = addHeld cap (stAt m).held fs →
          InHeld (stAt (m + 1)).held j := fun fs hEq => by
        rw [hEq]; unfold addHeld; dsimp only
        rw [Nat.sub_eq_zero_of_le (hnoEvict m hm (Nat.lt_succ_self m) fs hEq), List.drop_zero]
        exact (foldl_insertHeld_all _ _
          (unifiedHostStateAt_held_subset _ _ _ _ _ w la h m).1).2.2 j hj_m
      rcases unifiedHostStateAt_succ_cases _ _ _ _ _ w la h m with heq | ⟨obs, heq⟩
      · dsimp only [stAt] at hj_m ⊢; rw [heq]; exact hj_m
      · have hstep := (congrArg UnifiedState.held heq).trans (unifiedStepHost_held_eq _ _ h _ _)
        cases hobs : (toHostEvent ⟨(w.clock h).read
          ((unifiedSolution dep lookahead c u knobs).eventTime w la m), obs⟩).obs with
        | handed frames _ => exact hadd (frames.map Prod.fst) (by rw [hstep, hobs])
        | received _ _ brought _ => exact hadd brought (by rw [hstep, hobs])
        | asked _ _ _ | timer => rw [hstep, hobs]; exact hj_m

/-- **Remote-host coded delivery into `UnifiedState.held`:** connects
`AlgorithmCodedDelivery.codedState_blockFrames_subset_held_of_arrival` and `inHeld_addHeld_of_mem`
to `unifiedHostStateAt ... h N |>.held` for any remote host receiving a systematic, ARQ, or
`fecK`-th MDS-FEC parity symbol of block `b`. -/
theorem unifiedHostStateAt_remote_held_of_delivered [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+)
    {h : H} {b n q i N : ℕ} {m : InFlight H (Msg H R ℝ × CodedSend)} :
    let σ := unifiedSolution dep lookahead c u knobs
    let cfg := UnifiedConfig.ofDeployment dep
    let up := paramsOfDeployment dep lookahead c u knobs
    let stAt := unifiedHostStateAt dep lookahead c u knobs w la h
    earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due = some (.arrival q) →
      (σ.states w la n).inFlight[q]? = some m → m.destination = h →
      m.contents.2 = .fec (fecGroup up.base.fecK cfg.capBlock (b / up.base.fecK)) i →
      (i = b % (up.base.fecK : ℕ) ∨ (up.base.fecK : ℕ) ≤ (insert i ((σ.states w la n).symbols h
        (fecGroup up.base.fecK cfg.capBlock (b / up.base.fecK)))).card) →
      n + 1 ≤ N →
      ((((σ.states w la n).brought m).sort (· ≤ ·)).foldl insertHeld (stAt n).held).length
        ≤ up.base.cacheCap →
      (∀ k, n + 1 ≤ k → k < N → ∀ fs, (stAt (k + 1)).held = addHeld up.base.cacheCap
        (stAt k).held fs → (fs.foldl insertHeld (stAt k).held).length ≤ up.base.cacheCap) →
      Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock) ⊆ (σ.states w la N).held h
        ∧ (∀ j ∈ Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock), InHeld (stAt N).held j)
        ∧ heldAll (stAt N).held (b * cfg.capBlock) ((b + 1) * cfg.capBlock - 1) = true := by
  intro σ cfg up stAt he hq hdst hsym hrec hN hcap_arr hnoEvict
  have hspec : Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock)
      ⊆ (σ.states w la N).held h :=
    hdst ▸ codedState_blockFrames_subset_held_of_arrival σ w la up.base.fecK cfg.capBlock b n q m i
      he hq hsym (by rwa [hdst]) hN
  have hbrought : Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock)
      ⊆ (σ.states w la n).brought m := by
    unfold CodedState.brought; rw [hsym, hdst]
    rcases hrec with rfl | hcard
    · exact blockFrames_subset_recovered_of_mem_sys _ _ b (Finset.mem_insert_self _ _)
    · exact blockFrames_subset_recovered_of_card_ge _ _ b hcard
  have hheld_n1 : (stAt (n + 1)).held
      = addHeld up.base.cacheCap (stAt n).held (((σ.states w la n).brought m).sort (· ≤ ·)) := by
    have hv := hdst ▸ arrival_step_views_self σ w la he hq
    dsimp only [stAt]; unfold unifiedHostStateAt
    rw [hv, List.map_append, List.map_singleton, runUnifiedHostStep_append, unifiedStepHost_held_eq]
    rfl
  have hinN : ∀ j ∈ Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock),
      InHeld (stAt N).held j := fun j hj =>
    unifiedHostStateAt_inHeld_mono_of_noEvict dep lookahead c u knobs w la h hN
      (hheld_n1 ▸ inHeld_addHeld_of_mem
        (unifiedHostStateAt_held_subset dep lookahead c u knobs w la h n).1 hcap_arr
        ((Finset.mem_sort (· ≤ ·)).mpr (hbrought hj))) hnoEvict
  refine ⟨hspec, hinN, heldAll_of_inHeld fun j h1 h2 => hinN j (Finset.mem_Ico.mpr ⟨h1, ?_⟩)⟩
  have hpos : 0 < (b + 1) * cfg.capBlock :=
    Nat.mul_pos (Nat.succ_pos b) (by unfold UnifiedConfig.capBlock; omega)
  omega

end RemoteMonotonicityAndBootstrap

/-! ## Section 3: Closed-loop remote-speaker playout liveness & latency bound -/

section RemotePlayLiveness

/-- **Hardware provisioning contract (`RemotePlayContract`):** purely a property of `(dep,
lookahead, u)` with zero environment parameters, guaranteeing a remote speaker, `0 ≤ u < 1`,
`lookahead ≤ capBlock`, full `(6, 4)` MDS-FEC headroom, positive ARQ budgets, and `4 ≤ pingMsgs`. -/
structure RemotePlayContract (dep : Deployment H R) (lookahead : ℕ+) (u : ℝ) : Prop where
  hasRemote : ∃ r : Fin R, dep.host r ≠ dep.sender
  speed_nonneg : 0 ≤ u
  speed_lt_one : u < 1
  lookahead_le_capBlock : (lookahead : ℕ) ≤ dep.devBlockSize none
  capBuf_ge : 2 ≤ dep.captureBuffer
  capBuf_dur_le : (dep.captureBuffer : ℝ) * ((dep.devBlockSize none : ℝ) / dep.rate) ≤ 2
  messages_ge : 4 * (Nat.floor (dep.rate / (dep.devBlockSize none : ℝ) * physRateBound) + 1)
    + 4 * dep.captureBuffer + 64 ≤ dep.messages
  frames_ge : 3 * ((Nat.floor (dep.rate / (dep.devBlockSize none : ℝ) * physRateBound) + 1)
    + dep.captureBuffer + 4) * dep.devBlockSize none ≤ dep.frames

/-- Under `RemotePlayContract` and parametric control/FEC headroom bounds on `knobs`,
`paramsOfDeployment` activates `fecParities = 2` MDS-FEC (`fecK = knobs.fecK`), positive ARQ
headroom, `4 ≤ pingMsgs`, `0 < tick`, `0 < rttFloor`, and `maxLat = knobs.maxLat`. -/
theorem RemotePlayContract.params_spec {dep : Deployment H R} {lookahead : ℕ+} {u : ℝ}
    (hC : RemotePlayContract dep lookahead u) (c : Weights) {knobs : UnifiedKnobs ℝ}
    (hk : UnifiedKnobsValid knobs) (hctrl_lo : 4 ≤ (knobs.ctrlMsgsCap : ℕ))
    (hctrl_hi : 4 * (knobs.ctrlMsgsCap : ℕ) ≤ dep.messages / 2)
    (hfecK : 4 ≤ (knobs.fecK : ℕ)) :
    let up := paramsOfDeployment dep lookahead c u knobs
    4 ≤ up.base.pingMsgs ∧ 2 < up.base.pingMsgs ∧ 4 ≤ up.base.pongMsgs ∧ 4 ≤ up.base.reportMsgs
      ∧ up.base.fecK = knobs.fecK ∧ up.base.fecParities = 2
      ∧ 0 < up.base.retxMsgs ∧ 0 < up.base.retxFrames
      ∧ 0 < up.base.tick ∧ 0 < up.base.rttFloor ∧ up.base.maxLat = knobs.maxLat := by
  dsimp only [paramsOfDeployment, deriveUnifiedParams,
    UnifiedConfig.ofDeployment, UnifiedConfig.capBlock, UnifiedConfig.blockDur]
  simp only [Nat.max_eq_right (dep.devBlockSize_pos none)]
  set B := Nat.floor (dep.rate / (dep.devBlockSize none : ℝ) * physRateBound) + 1
  have hcb_pos := dep.devBlockSize_pos none
  have hmsg : 4 * B + 4 * dep.captureBuffer + 64 ≤ dep.messages := hC.messages_ge
  have hfr : 3 * (B + dep.captureBuffer + 4) * dep.devBlockSize none ≤ dep.frames := hC.frames_ge
  have hbuf := hC.capBuf_ge
  set pm := min (knobs.ctrlMsgsCap : ℕ) ((dep.messages - min dep.messages B) / 4)
  have hpm4 : 4 ≤ pm := le_min hctrl_lo (by omega)
  have hpm_le : 4 * pm ≤ dep.messages / 2 := le_trans (Nat.mul_le_mul_left 4 (min_le_left _ _))
    hctrl_hi
  set audioMsgs := dep.messages - pm - pm - pm - pm
  have haudio : 2 * B + 2 * dep.captureBuffer + 32 ≤ audioMsgs := by omega
  set K : ℕ := (knobs.fecK : ℕ)
  have hfec_m : (K + 2) * B ≤ K * audioMsgs := by
    calc (K + 2) * B ≤ (2 * K) * B := Nat.mul_le_mul_right B (by omega)
      _ = K * (2 * B) := by ring
      _ ≤ K * audioMsgs := Nat.mul_le_mul_left K (by omega)
  have hfec_f : (K + 2) * (B * dep.devBlockSize none) ≤ K * dep.frames := by
    have h1 : 3 * (B * dep.devBlockSize none) ≤ dep.frames :=
      (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega) :
        3 * (B * dep.devBlockSize none)
          ≤ 3 * (B + dep.captureBuffer + 4) * dep.devBlockSize none).trans hfr
    calc (K + 2) * (B * dep.devBlockSize none)
        ≤ (3 * K) * (B * dep.devBlockSize none) := Nat.mul_le_mul_right _ (by omega)
      _ = K * (3 * (B * dep.devBlockSize none)) := by ring
      _ ≤ K * dep.frames := Nat.mul_le_mul_left K h1
  have hdiv_le : (B + dep.captureBuffer) / K ≤ (B + dep.captureBuffer) / 4 :=
    Nat.div_le_div_left hfecK (by omega)
  have hbf : (B + dep.captureBuffer) + 2 * ((B + dep.captureBuffer) / K + 1) + (2 + 1)
      < audioMsgs := by omega
  have hbf_fr : ((B + dep.captureBuffer) + 2 * ((B + dep.captureBuffer) / K + 1) + (2 + 1))
      * dep.devBlockSize none < dep.frames :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega) hcb_pos) hfr
  refine ⟨hpm4, by omega, hpm4, hpm4, trivial, by simp only [hfec_m, hfec_f, and_self, ↓reduceIte],
    by simp only [hfec_m, hfec_f, and_self, ↓reduceIte, Nat.min_eq_right hbf.le]; omega,
    by simp only [hfec_m, hfec_f, and_self, ↓reduceIte, Nat.min_eq_right hbf.le,
      Nat.min_eq_right hbf_fr.le]; omega,
    by simp only [show 2 < pm by omega, ↓reduceIte]
       exact div_pos (by unfold physRateBound; norm_num) (Nat.cast_pos.mpr (by omega)),
    hk.rttFloor_pos, trivial⟩

/-- Concrete multi-host witness for `RemotePlayContract`: 2-host (`Bool`, sender `false`, remote
speaker `true`, `48 kHz`, `240`-frame blocks, `16`-block capture buffer, `2000` msgs/s,
`200000` frames/s, `lookahead = 8`, `u = 1 / 100`). -/
theorem exists_remotePlayContract :
    ∃ (dep : Deployment Bool 1) (lookahead : ℕ+) (u : ℝ),
      RemotePlayContract dep lookahead u := by
  let dep : Deployment Bool 1 :=
    { rate := 48000, rate_pos := by norm_num, sender := false, host := fun _ => true
      hosts_covered := fun h => by cases h <;> [exact Or.inl rfl; exact Or.inr ⟨0, rfl⟩]
      device := fun r => r, device_idem := fun _ => rfl, device_host := fun _ => rfl
      devBlockSize := fun _ => 240, devBlockSize_pos := fun _ => by omega
      speakerLead := fun _ => 1 / 200, speakerLead_pos := fun _ => by norm_num
      captureBuffer := 16, captureBuffer_pos := by omega
      messages := 2000, messages_pos := by omega, frames := 200000, frames_pos := by omega }
  have hfl : Nat.floor (dep.rate / (dep.devBlockSize none : ℝ) * physRateBound) = 200 := by
    change Nat.floor ((48000 : ℝ) / ((240 : ℕ) : ℝ) * (10006 / 10000)) = 200
    rw [Nat.floor_eq_iff (by norm_num)]; exact ⟨by norm_num, by norm_num⟩
  refine ⟨dep, ⟨8, by omega⟩, 1 / 100, ⟨⟨0, by simp [dep]⟩, by norm_num, by norm_num,
    by change 8 ≤ 240; omega, by change 2 ≤ 16; omega,
    by change (16 : ℝ) * ((240 : ℕ) / 48000) ≤ 2; norm_num,
    by rw [hfl]; change 4 * (200 + 1) + 4 * 16 + 64 ≤ 2000; omega,
    by rw [hfl]; change 3 * (200 + 1 + 16 + 4) * 240 ≤ 200000; omega⟩⟩

/-- Speaker device estimate `nextSpkEst` computed by `unifiedStepAsked` at step `n`, block `b`. -/
def unifiedNextSpkEst [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+) (r : Fin R) (n b : ℕ) :
    Option (DevEst ℝ) :=
  let cfg := UnifiedConfig.ofDeployment dep
  let up := paramsOfDeployment dep lookahead c u knobs
  let p := up.base
  let st := unifiedHostStateAt dep lookahead c u knobs w la (w.host r) n
  let now := (w.clock (w.host r)).read ((w.speaker r).asked b)
  let b0 := st.outCount r; let first := ((w.speaker r).block b).head?.getD 0
  let outD := cfg.outBlockDur r
  let safeRep := devSafeReport up.knobs.cbJitterTol
    (devBiasTol up.knobs.biasTolFloor outD (cfg.speakerLead r)) (cfg.speakerLead r)
    now ((w.speaker r).reported b) - ((first : ℝ) - ((b0 * cfg.outBlock r : ℕ) : ℝ)) / cfg.rate
  let ring := pushBounded (2 * p.devWin) (b0, now, safeRep) (st.outRing r)
  (deviceFilterWithSlow up.knobs.devSlowCap up.knobs.slowMinAnchors p.devWin
    (devSlowStride Nat.floor up.knobs.slowStrideDur outD)
    (gateTol physRateBound p.devWin outD) outD ring (st.outSlowRing r)).1.or (st.lastSpkEst r)

/-- Exact `(pos, pace)` playout candidate computed by `unifiedStepAsked` at sample `k` of block `b`
handled at global step `n`. -/
def unifiedStepAskedCand [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+) (r : Fin R) (n b k : ℕ) :
    ℝ × ℝ :=
  let p := (paramsOfDeployment dep lookahead c u knobs).base
  let st := unifiedHostStateAt dep lookahead c u knobs w la (w.host r) n
  let now := (w.clock (w.host r)).read ((w.speaker r).asked b)
  let tg := unifiedAskedTarget dep lookahead c u knobs (w.host r) st now r
    ((w.speaker r).block b) ((w.speaker r).reported b)
  playSampleCand p (tg k) k (playBlockPreState p
    (unifiedAskedGuard dep lookahead c u knobs (w.host r) st now) tg
    (st.lastPlayed r) (st.lqr r) ((w.speaker r).first b) k)

private theorem unifiedStepHost_asked_plays_eq [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (h : H)
    (st : UnifiedState H R ℝ) (now : ℝ) (r : Fin R) (outs : List ℕ) (rep : ℝ) :
    (unifiedStepHost Nat.floor Int.floor (UnifiedConfig.ofDeployment dep)
      (paramsOfDeployment dep lookahead c u knobs) h st
      ⟨now, .asked r outs rep⟩).2.plays
      = (playBlock (paramsOfDeployment dep lookahead c u knobs).base
          (unifiedAskedGuard dep lookahead c u knobs h st now)
          (unifiedAskedTarget dep lookahead c u knobs h st now r outs rep)
          (st.lastPlayed r) (st.lqr r) outs).2.2 := by
  unfold unifiedStepHost; dsimp only; cases st.ticking <;>
    simp only [Bool.false_eq_true, ↓reduceIte, unifiedStepAsked,
      show ∀ t, unifiedOffsetFromSender (UnifiedConfig.ofDeployment dep) h
        { st with ticking := false, epochStart := now } t
        = unifiedOffsetFromSender (UnifiedConfig.ofDeployment dep) h st t from fun _ => rfl] <;>
    (apply congrArg (fun x : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ) => x.2.2); congr 1)

/-- **Deterministic remote-speaker playout bridge (`unifiedStepAsked_remote_plays_of_cand`):**
at the asked step `n` for block `b` containing `k`, if the callback is on time, `st.ready = true`,
`st.capRef` is fresh, `cand.1` is nonnegative and age-bounded, and `st.held` covers the lookahead
neighborhood around `cand.1`, then `unifiedSolution.plays w lookahead r k = some cand.1`. -/
theorem unifiedStepAsked_remote_plays_of_cand [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R)
    {r : Fin R} {b n k ref : ℕ} {refRead tgtLat : ℝ} :
    let σ := unifiedSolution dep lookahead c u knobs
    let up := paramsOfDeployment dep lookahead c u knobs
    let st := unifiedHostStateAt dep lookahead c u knobs w lookahead (w.host r) n
    let cand := unifiedStepAskedCand dep lookahead c u knobs w lookahead r n b k
    k ∈ (w.speaker r).block b → (σ.states w lookahead n).askedNext r = b →
      earliest ((σ.states w lookahead n).toState.key w) ((σ.states w lookahead n).toState.due)
        = some (.asked r b) →
      (w.speaker r).asked b < (w.speaker r).out k →
      st.ready = true → st.capRef = some (ref, refRead, tgtLat) →
      (w.clock (w.host r)).read ((w.speaker r).asked b) - st.capRefRx
        ≤ (up.base.maxLat + knobs.ageSlack) * physRateBound →
      0 ≤ cand.1 → (ref : ℝ) ≤ cand.1 + (up.base.maxLat + knobs.ageSlack) * dep.rate →
      cand.1 ≤ (ref : ℝ) + (dep.devBlockSize none : ℝ) + (lookahead : ℕ) →
      (∀ j : ℕ, |(j : ℝ) - cand.1| < (lookahead : ℕ) → InHeld st.held j) →
      σ.plays w lookahead r k = some cand.1 := by
  intro σ up st cand hk hb he hask hready hcapRef hfresh hcand_nn hage_lo hage_hi hheld
  set cfg := UnifiedConfig.ofDeployment dep; set blk := (w.speaker r).block b
  set now := (w.clock (w.host r)).read ((w.speaker r).asked b)
  set g := unifiedAskedGuard dep lookahead c u knobs (w.host r) st now
  set tg := unifiedAskedTarget dep lookahead c u knobs (w.host r) st now r blk
    ((w.speaker r).reported b)
  rw [plays_eq_at_asked_step σ w lookahead hk hb he]; simp only [hask, ↓reduceIte]
  have hact_plays : (σ (w.host r) ((σ.states w lookahead n).views (w.host r)
      ++ [⟨now, .asked r blk ((w.speaker r).reported b)⟩])).plays k
      = playAt (playBlock up.base g tg (st.lastPlayed r) (st.lqr r) blk).2.2 k := by
    rw [show (σ (w.host r) ((σ.states w lookahead n).views (w.host r)
        ++ [⟨now, .asked r blk ((w.speaker r).reported b)⟩])).plays k
        = playAt (unifiedStepHost Nat.floor Int.floor cfg up (w.host r) st
            ⟨now, .asked r blk ((w.speaker r).reported b)⟩).2.plays k by
      dsimp only [σ, st]; unfold unifiedSolution unifiedHostStateAt
      rw [List.map_append, List.map_singleton, runUnifiedHostStep_append]; rfl]
    exact congrArg (fun l => playAt l k)
      (unifiedStepHost_asked_plays_eq _ _ _ _ _ (w.host r) st now r blk _)
  have hmem := (mem_block_iff (w.speaker r) b k).mp hk
  have hpb := playBlock_playAt_eq_of_guard up.base g tg (st.lastPlayed r) (st.lqr r)
    (s := (w.speaker r).first b) (m := (w.speaker r).first (b + 1) - (w.speaker r).first b)
    hmem.1 (by omega)
  have hguard : g cand.1 = true := by
    have hcp : candPlayable Nat.floor up.base.lookahead st.held cand.1 = true :=
      (candPlayable_eq_true_iff lookahead st.held cand.1).mpr ⟨hcand_nn, hheld⟩
    have hage : unifiedAgeBounded cfg.rate cfg.capBlock up.base.lookahead up.base.maxLat
      knobs.ageSlack st.capRef cand.1
        = true := by
      unfold unifiedAgeBounded; rw [hcapRef, show cfg.capBlock = dep.devBlockSize none from
        Nat.max_eq_right (dep.devBlockSize_pos none)]; exact decide_eq_true ⟨hage_lo, hage_hi⟩
    change (decide (w.host r = cfg.sender) || st.ready)
      && candPlayable Nat.floor up.base.lookahead st.held cand.1
      && unifiedAgeBounded cfg.rate cfg.capBlock up.base.lookahead up.base.maxLat
      knobs.ageSlack st.capRef cand.1
      && decide (now - st.capRefRx ≤ (up.base.maxLat + knobs.ageSlack) * physRateBound) = true
    simp only [hready, Bool.or_true, Bool.true_and, hcp, hage, decide_eq_true hfresh, decide_true]
  rw [hact_plays]
  change playable lookahead ((σ.states w lookahead n).held (w.host r)) (playAt (playBlock up.base
    g tg (st.lastPlayed r) (st.lqr r) (List.range' ((w.speaker r).first b)
      ((w.speaker r).first (b + 1) - (w.speaker r).first b))).2.2 k) = some cand.1
  rw [hpb]; change playable lookahead ((σ.states w lookahead n).held (w.host r))
    (if g cand.1 = true then some cand.1 else none) = some cand.1
  simp only [hguard, ↓reduceIte, playable]; split_ifs with hpl
  · rfl
  · exact (hpl ⟨hcand_nn, fun j hj =>
      (unifiedHostStateAt_held_subset _ _ _ _ _ w lookahead (w.host r) n).2 j (hheld j hj)⟩).elim

/-- Every playback block `b` of every speaker `r` has an asked step `n` in `unifiedSolution` on
`UnifiedWorld`. -/
theorem unifiedSolution_exists_asked_step [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs)
    (p : UnifiedSpace H R) (r : Fin R) (b : ℕ) :
    let σ := unifiedSolution dep lookahead c u knobs; let w := unifiedWorld dep p
    ∃ n, (σ.states w lookahead n).askedNext r = b
      ∧ earliest ((σ.states w lookahead n).toState.key w) ((σ.states w lookahead n).toState.due)
        = some (.asked r b) :=
  exists_asked_step_of_nonZeno _ (unifiedWorld dep p) lookahead
    (fun T =>
      let ⟨m, hm⟩ := unifiedSolution_nonZeno dep lookahead c u hk.adaptTime_pos p lookahead T
      ⟨m, hm.le⟩) r b

/-- **Closed-loop remote-speaker playout liveness & direct-RTT latency bound:**
for any finite deployment satisfying `RemotePlayContract dep lookahead u`, any remote speaker `r`
(`dep.host r ≠ dep.sender`), and any `p : UnifiedSpace H R`, when the remote host is ready with
fresh `capRef`, accurate device estimates, blind Graph-BLUE sync on a connected antisymmetric
edge table with direct edge `(dep.sender, dep.host r)` (`minRtt ≤ R_sh`), and held frames covering
the lookahead window, `unifiedSolution.plays w lookahead r k = some cand.1` (non-muted) AND the
target position satisfies the closed-loop direct-RTT physical latency tracking bound. -/
theorem unifiedSolution_remote_plays_of_good [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) {c : Weights} (hc_lat : c.latency = 0) (u : ℝ) {knobs : UnifiedKnobs ℝ}
    (hkv : UnifiedKnobsValid knobs) (_hC : RemotePlayContract dep lookahead u)
    (p : UnifiedSpace H R)
    {r : Fin R} (hrem : dep.host r ≠ dep.sender) {b n k ref bRefCap bRefSpk n_tgt : ℕ}
    {eCap eSpk : DevEst ℝ} {info : SyncInfo R ℝ} {edges : List (H × H × EdgeEst ℝ)}
    {t_sync R_sh α β ε_origCap ε_slopeCap ε_origSpk ε_slopeSpk : ℝ} :
    let σ := unifiedSolution dep lookahead c u knobs
    let w := unifiedWorld dep p; let θ := extractHyper p.1; let ω := extractDyn p.2
    let cfg := UnifiedConfig.ofDeployment dep
    let up := paramsOfDeployment dep lookahead c u knobs
    let st := unifiedHostStateAt dep lookahead c u knobs w lookahead (dep.host r) n
    let cand := unifiedStepAskedCand dep lookahead c u knobs w lookahead r n b k
    let z := unifiedStepAskedTargetAt dep lookahead c u knobs w lookahead r n b k
    let act := freshEdges up.base.adaptTime info.refTime edges
    let Dc := (dep.devBlockSize none : ℝ) / dep.rate
    let Ds := (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
    let t_cap := PathSample.devTimeOf θ ω dep none 0 ((bRefCap : ℝ) * Dc)
    let t_spk := PathSample.devTimeOf θ ω dep (some (dep.device r))
      (PathSample.devStartTime ω (dep.device r)) ((bRefSpk : ℝ) * Ds)
    let t_out := (w.speaker r).out k; let t_ref := w.source.capture ref
    let t_tgt := w.source.capture n_tgt; let dt := |t_out - t_sync|
    let Δc := |(ref : ℝ) / dep.rate - (bRefCap : ℝ) * Dc|
    let Δs := |(k : ℝ) / dep.rate - (bRefSpk : ℝ) * Ds|
    let ε_spk := ε_origSpk + ε_slopeSpk * Δs + devLinErr θ dep (some (dep.device r)) Δs
    let ε_clk := 2 * (α * Real.sqrt (act.length : ℝ) * max up.base.rttFloor R_sh + (1 / 2) * ε_spk
      + (β * Real.sqrt (act.length : ℝ) * max up.base.rttFloor R_sh)
          * (Real.exp maxClockLogRate * dt)
      + Real.exp maxClockLogRate * (2 * maxRelSkew ^ 2 * dt
          + (hostWanderLip θ dep.sender + hostWanderLip θ (dep.host r)) * dt ^ 2))
    k ∈ (w.speaker r).block b → (σ.states w lookahead n).askedNext r = b →
      earliest ((σ.states w lookahead n).toState.key w) ((σ.states w lookahead n).toState.due)
        = some (.asked r b) →
      (w.speaker r).asked b < (w.speaker r).out k →
      eCap.refBlock = bRefCap → eSpk.refBlock = bRefSpk →
      st.ready = true →
      st.capRef = some (ref, eCap.readAt dep.rate Dc ref,
        PathSample.targetLatencyAt θ (PathSample.captureAt θ ω dep ref)) →
      (w.clock (dep.host r)).read ((w.speaker r).asked b) - st.capRefRx
        ≤ (up.base.maxLat + knobs.ageSlack) * physRateBound →
      unifiedNextSpkEst dep lookahead c u knobs w lookahead r n b = some eSpk →
      st.sync = some info → info.refTime = (w.clock dep.sender).read t_sync →
      info.off = (blindBlueSolve cfg up.base edges info.refTime (dep.host r)).1 →
      info.slope = (blindBlueSolve cfg up.base edges info.refTime (dep.host r)).2 →
      |info.slope| ≤ 1 / 2 → AntisymmEdges act →
      (∀ v : H, Relation.ReflTransGen (fun u v => u ≠ v ∧ (edgeLookup act u v).isSome)
        dep.sender v) →
      (∃ e_sh, edgeLookup act dep.sender (dep.host r) = some e_sh ∧ e_sh.minRtt ≤ R_sh) →
      0 ≤ α → 0 ≤ β →
      (∀ u v e, (u, v, e) ∈ act → u ≠ v →
        |e.offsetAt info.refTime - ((w.clock v).read t_sync - (w.clock u).read t_sync)|
          ≤ α * max up.base.rttFloor e.minRtt) →
      (∀ u v e, (u, v, e) ∈ act → u ≠ v →
        |e.slope - (PathSample.hostLogRateAt θ ω v t_sync
            - PathSample.hostLogRateAt θ ω u t_sync)| ≤ β * max up.base.rttFloor e.minRtt) →
      |eCap.origin - (PathSample.hostReading θ ω dep.sender t_cap - (bRefCap : ℝ) * Dc)|
        ≤ ε_origCap →
      |eCap.devSlope - (PathSample.hostLogRateAt θ ω dep.sender t_cap
          - PathSample.devLogRateAt θ ω dep none t_cap)| ≤ ε_slopeCap →
      |eSpk.origin - (PathSample.hostReading θ ω (dep.host r) t_spk - (bRefSpk : ℝ) * Ds)|
        ≤ ε_origSpk →
      |eSpk.devSlope - (PathSample.hostLogRateAt θ ω (dep.host r) t_spk
          - PathSample.devLogRateAt θ ω dep (some (dep.device r)) t_spk)| ≤ ε_slopeSpk →
      PathSample.targetRegime θ (PathSample.captureAt θ ω dep ref)
        = PathSample.targetRegime θ (PathSample.captureAt θ ω dep n_tgt) →
      0 ≤ cand.1 → (ref : ℝ) ≤ cand.1 + (up.base.maxLat + knobs.ageSlack) * dep.rate →
      cand.1 ≤ (ref : ℝ) + (dep.devBlockSize none : ℝ) + (lookahead : ℕ) →
      (∀ j : ℕ, |(j : ℝ) - cand.1| < (lookahead : ℕ) → InHeld st.held j) → 0 ≤ z →
      PathSample.targetLatencyAt θ (PathSample.captureAt θ ω dep ref) + st.excess r
        ≤ up.base.maxLat →
      (let rawTgt : ℕ → ℝ := fun j => (ref : ℝ) + (eSpk.readAt dep.rate Ds j
          - unifiedOffsetFromSender cfg (dep.host r) st (eSpk.readAt dep.rate Ds j)
          - eCap.readAt dep.rate Dc ref
          - (PathSample.targetLatencyAt θ (PathSample.captureAt θ ω dep ref) + st.excess r))
          * dep.rate
        let first := ((w.speaker r).block b).head?.getD 0
        let anchor : ℝ := match st.lastPlayed r with
          | none => max 0 (rawTgt first)
          | some (kLast, xLast) =>
              if first = kLast + 1
                ∧ decide ((ref : ℝ) ≤ xLast + 1 + u + (up.base.maxLat + knobs.ageSlack) * dep.rate)
              then xLast + 1 else max (xLast + 1 + u) (max 0 (rawTgt first))
        |rawTgt k - (anchor + ((k : ℝ) - (first : ℝ)))| ≤ knobs.clampDur * dep.rate) →
      σ.plays w lookahead r k = some cand.1 ∧ σ.plays w lookahead r k ≠ none
        ∧ |(t_out - w.captured z) - (w.target n_tgt + st.excess r)|
            ≤ ε_spk + ε_clk + (ε_origCap + ε_slopeCap * Δc + devLinErr θ dep none Δc)
              + targetDriftLip θ (PathSample.targetRegime θ t_ref) * |t_tgt - t_ref|
              + (Real.exp maxClockLogRate - 1) * |t_out - t_ref|
              + (Real.exp maxClockLogRate - 1) * |z - (ref : ℝ)| / dep.rate := by
  intro σ w θ ω cfg up st cand z act Dc Ds t_cap t_spk t_out t_ref t_tgt dt Δc Δs ε_spk ε_clk
    hk hb he hask hbCap hbSpk hready hcapRef hfresh hspkEst hsync href hoff_eq hslp_eq hslp_bd
    hA hconn hdirect hα hβ hedge_off hedge_slp horigCap hslopeCap horigSpk hslopeSpk hsameReg
    hcand_nn hage_lo hage_hi hheld hz_nn hlvl_le hunsat
  have hplays := unifiedStepAsked_remote_plays_of_cand dep lookahead c u knobs w
    hk hb he hask hready hcapRef hfresh hcand_nn hage_lo hage_hi hheld
  refine ⟨hplays, by rw [hplays]; simp, ?_⟩
  have hrtt_pos : 0 < up.base.rttFloor := hkv.rttFloor_pos
  have hc := coversNonSender_of_deployment dep
  have hoff_bb : |info.off - ((w.clock (dep.host r)).read t_sync
      - (w.clock dep.sender).read t_sync)|
      ≤ α * Real.sqrt (act.length : ℝ) * max up.base.rttFloor R_sh := by
    rw [hoff_eq]; exact blindBlueSolve_offset_err_le_directRtt cfg up.base edges info.refTime hc
      hrtt_pos hA hconn (φ := fun v => (w.clock v).read t_sync - (w.clock dep.sender).read t_sync)
      (sub_self _) hα (fun u v e hm hne => by
        simpa [sub_sub_sub_cancel_right] using hedge_off u v e hm hne) (Or.inr hdirect)
  have hslp_bb : |info.slope - (PathSample.hostLogRateAt θ ω (dep.host r) t_sync
      - PathSample.hostLogRateAt θ ω dep.sender t_sync)|
      ≤ β * Real.sqrt (act.length : ℝ) * max up.base.rttFloor R_sh := by
    rw [hslp_eq]; exact blindBlueSolve_slope_err_le_directRtt cfg up.base edges info.refTime hc
      hrtt_pos hA hconn (δ := fun v => PathSample.hostLogRateAt θ ω v t_sync
        - PathSample.hostLogRateAt θ ω dep.sender t_sync) (sub_self _) hβ (fun u v e hm hne => by
          simpa [sub_sub_sub_cancel_right] using hedge_slp u v e hm hne) (Or.inr hdirect)
  have hspk_err : |eSpk.readAt dep.rate Ds k - (w.clock (dep.host r)).read ((w.speaker r).out k)|
      ≤ ε_spk := by
    have hdh_s : PathSample.devHost dep (some (dep.device r)) = dep.host r := dep.device_host r
    simpa [hbSpk, hdh_s, θ, ω, Ds, w, unifiedWorld, Sample.buildWorld, PathSample.buildWorld,
      PathSample.outAt] using unifiedWorld_devReadAt_error θ ω (extractRegular p.1 p.2) dep
      (some (dep.device r)) (PathSample.devStartTime ω (dep.device r)) eSpk k
      (by simpa [hbSpk, hdh_s, θ, ω] using horigSpk) (by simpa [hbSpk, hdh_s, θ, ω] using hslopeSpk)
  have hclk_err := unifiedOffsetFromSender_err_le dep p hrem st info hsync t_sync
    ((w.speaker r).out k) (eSpk.readAt dep.rate Ds k) href hoff_bb hslp_bb hslp_bd hspk_err
  have hmax_eq : max 0 (PathSample.targetLatencyAt θ (PathSample.captureAt θ ω dep ref)
      + st.excess r) = PathSample.targetLatencyAt θ (PathSample.captureAt θ ω dep ref)
      + st.excess r :=
    max_eq_right (add_nonneg (PathSample.targetLatencyAt_pos θ _).le
      (unifiedHostStateAt_excess_bounds dep lookahead c u hkv w lookahead
        (dep.host r) n r).1)
  have hbase_eq : unifiedBaseTarget up.base
      (PathSample.targetLatencyAt θ (PathSample.captureAt θ ω dep ref))
      = PathSample.targetLatencyAt θ (PathSample.captureAt θ ω dep ref) := by
    unfold unifiedBaseTarget
    have hwl : up.base.weights.latency = 0 := by change (c.latency : ℝ) = 0; simp [hc_lat]
    simp only [hwl, ↓reduceIte, zero_div, sub_zero]
    split_ifs
    · rfl
    · exact max_eq_right (PathSample.targetLatencyAt_pos θ _).le
  have hz_eq : z = (ref : ℝ) + (eSpk.readAt dep.rate Ds k
      - unifiedOffsetFromSender cfg (dep.host r) st (eSpk.readAt dep.rate Ds k)
      - eCap.readAt dep.rate Dc ref
      - (PathSample.targetLatencyAt θ (PathSample.captureAt θ ω dep ref) + st.excess r))
      * dep.rate := by
    have houtDur : cfg.outBlockDur r = Ds := by
      unfold UnifiedConfig.outBlockDur UnifiedConfig.outBlock cfg UnifiedConfig.ofDeployment Ds
      rw [Nat.max_eq_right (dep.devBlockSize_pos (some (dep.device r)))]
    dsimp only [z]; unfold unifiedStepAskedTargetAt unifiedAskedTarget unifiedAskedTargetK
    unfold unifiedNextSpkEst at hspkEst
    simp only [show w.host r = dep.host r from rfl] at hspkEst ⊢
    dsimp only [st, up, cfg] at hcapRef houtDur hmax_eq hbase_eq hlvl_le hunsat ⊢
    rw [hcapRef, hspkEst, houtDur]; dsimp only
    unfold unifiedClampBlockTarget; dsimp only
    have hrate_eq : (UnifiedConfig.ofDeployment dep).rate = dep.rate := rfl
    have hu_eq :
        (paramsOfDeployment dep lookahead c u knobs).base.speedBound = u := rfl
    have hmin_eq : min (PathSample.targetLatencyAt θ (PathSample.captureAt θ ω dep ref)
        + (unifiedHostStateAt dep lookahead c u knobs w lookahead
            (dep.host r) n).excess r)
        (paramsOfDeployment dep lookahead c u knobs).base.maxLat
      = PathSample.targetLatencyAt θ (PathSample.captureAt θ ω dep ref)
        + (unifiedHostStateAt dep lookahead c u knobs w lookahead
            (dep.host r) n).excess r := min_eq_left hlvl_le
    have hcd : (paramsOfDeployment dep lookahead c u knobs).knobs.clampDur = knobs.clampDur := rfl
    have has : (paramsOfDeployment dep lookahead c u knobs).knobs.ageSlack = knobs.ageSlack := rfl
    simp only [hrate_eq, hu_eq, hcd, has, hbase_eq, hmin_eq, hmax_eq]
    have hb := abs_le.mp hunsat
    cases hlp : (unifiedHostStateAt dep lookahead c u knobs w lookahead
        (dep.host r) n).lastPlayed r with
    | none =>
        rw [hlp] at hb; dsimp only at hb ⊢
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    | some lp =>
        rcases lp with ⟨kLast, xLast⟩
        rw [hlp] at hb; dsimp only at hb ⊢
        split_ifs at hb ⊢ <;> rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  rw [hz_eq] at hz_nn ⊢
  exact unifiedWorld_playout_latency_err_of_est dep p r bRefCap bRefSpk k eCap eSpk
    (unifiedOffsetFromSender cfg (dep.host r) st (eSpk.readAt dep.rate Ds k)) (st.excess r)
    hbCap hbSpk horigCap hslopeCap horigSpk hslopeSpk hclk_err ref n_tgt hsameReg hz_nn

private theorem unifiedBaseTarget_nonneg (p : ProtocolParams ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ unifiedBaseTarget p t := by
  unfold unifiedBaseTarget
  split_ifs
  · exact ht
  · exact le_rfl
  · exact le_max_left _ _

private theorem unifiedBaseTarget_lipschitz (p : ProtocolParams ℝ) (a b : ℝ) :
    |unifiedBaseTarget p a - unifiedBaseTarget p b| ≤ |a - b| := by
  unfold unifiedBaseTarget
  split_ifs
  · exact le_rfl
  · simp [abs_nonneg]
  · rw [max_comm 0, max_comm 0]
    exact (abs_max_sub_max_le_abs _ _ 0).trans_eq (by ring_nf)

/-- **Closed-loop remote-speaker playout liveness & direct-RTT latency bound for arbitrary weights
(all 4 objective-weight quadrants):** removes the `c.latency = 0` restriction of
`unifiedSolution_remote_plays_of_good`, proving non-muted playout AND direct-RTT physical latency
tracking around the exact 4-quadrant optimal base latency
`unifiedBaseTarget up.base (w.target n_tgt) + st.excess r` (covering all-6-nonzero weights and
low-latency mode `c.tracking = 0 < c.latency`). -/
theorem unifiedSolution_remote_plays_of_good_anyWeights [Fintype H] [DecidableEq H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u : ℝ) {knobs : UnifiedKnobs ℝ}
    (hkv : UnifiedKnobsValid knobs) (_hC : RemotePlayContract dep lookahead u)
    (p : UnifiedSpace H R)
    {r : Fin R} (hrem : dep.host r ≠ dep.sender) {b n k ref bRefCap bRefSpk n_tgt : ℕ}
    {eCap eSpk : DevEst ℝ} {info : SyncInfo R ℝ} {edges : List (H × H × EdgeEst ℝ)}
    {t_sync R_sh α β ε_origCap ε_slopeCap ε_origSpk ε_slopeSpk : ℝ} :
    let σ := unifiedSolution dep lookahead c u knobs
    let w := unifiedWorld dep p; let θ := extractHyper p.1; let ω := extractDyn p.2
    let cfg := UnifiedConfig.ofDeployment dep
    let up := paramsOfDeployment dep lookahead c u knobs
    let st := unifiedHostStateAt dep lookahead c u knobs w lookahead (dep.host r) n
    let cand := unifiedStepAskedCand dep lookahead c u knobs w lookahead r n b k
    let z := unifiedStepAskedTargetAt dep lookahead c u knobs w lookahead r n b k
    let act := freshEdges up.base.adaptTime info.refTime edges
    let Dc := (dep.devBlockSize none : ℝ) / dep.rate
    let Ds := (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
    let t_cap := PathSample.devTimeOf θ ω dep none 0 ((bRefCap : ℝ) * Dc)
    let t_spk := PathSample.devTimeOf θ ω dep (some (dep.device r))
      (PathSample.devStartTime ω (dep.device r)) ((bRefSpk : ℝ) * Ds)
    let t_out := (w.speaker r).out k; let t_ref := w.source.capture ref
    let t_tgt := w.source.capture n_tgt; let dt := |t_out - t_sync|
    let Δc := |(ref : ℝ) / dep.rate - (bRefCap : ℝ) * Dc|
    let Δs := |(k : ℝ) / dep.rate - (bRefSpk : ℝ) * Ds|
    let ε_spk := ε_origSpk + ε_slopeSpk * Δs + devLinErr θ dep (some (dep.device r)) Δs
    let ε_clk := 2 * (α * Real.sqrt (act.length : ℝ) * max up.base.rttFloor R_sh + (1 / 2) * ε_spk
      + (β * Real.sqrt (act.length : ℝ) * max up.base.rttFloor R_sh)
          * (Real.exp maxClockLogRate * dt)
      + Real.exp maxClockLogRate * (2 * maxRelSkew ^ 2 * dt
          + (hostWanderLip θ dep.sender + hostWanderLip θ (dep.host r)) * dt ^ 2))
    let baseRef := unifiedBaseTarget up.base
      (PathSample.targetLatencyAt θ (PathSample.captureAt θ ω dep ref))
    k ∈ (w.speaker r).block b → (σ.states w lookahead n).askedNext r = b →
      earliest ((σ.states w lookahead n).toState.key w) ((σ.states w lookahead n).toState.due)
        = some (.asked r b) →
      (w.speaker r).asked b < (w.speaker r).out k →
      eCap.refBlock = bRefCap → eSpk.refBlock = bRefSpk →
      st.ready = true →
      st.capRef = some (ref, eCap.readAt dep.rate Dc ref,
        PathSample.targetLatencyAt θ (PathSample.captureAt θ ω dep ref)) →
      (w.clock (dep.host r)).read ((w.speaker r).asked b) - st.capRefRx
        ≤ (up.base.maxLat + knobs.ageSlack) * physRateBound →
      unifiedNextSpkEst dep lookahead c u knobs w lookahead r n b = some eSpk →
      st.sync = some info → info.refTime = (w.clock dep.sender).read t_sync →
      info.off = (blindBlueSolve cfg up.base edges info.refTime (dep.host r)).1 →
      info.slope = (blindBlueSolve cfg up.base edges info.refTime (dep.host r)).2 →
      |info.slope| ≤ 1 / 2 → AntisymmEdges act →
      (∀ v : H, Relation.ReflTransGen (fun u v => u ≠ v ∧ (edgeLookup act u v).isSome)
        dep.sender v) →
      (∃ e_sh, edgeLookup act dep.sender (dep.host r) = some e_sh ∧ e_sh.minRtt ≤ R_sh) →
      0 ≤ α → 0 ≤ β →
      (∀ u v e, (u, v, e) ∈ act → u ≠ v →
        |e.offsetAt info.refTime - ((w.clock v).read t_sync - (w.clock u).read t_sync)|
          ≤ α * max up.base.rttFloor e.minRtt) →
      (∀ u v e, (u, v, e) ∈ act → u ≠ v →
        |e.slope - (PathSample.hostLogRateAt θ ω v t_sync
            - PathSample.hostLogRateAt θ ω u t_sync)| ≤ β * max up.base.rttFloor e.minRtt) →
      |eCap.origin - (PathSample.hostReading θ ω dep.sender t_cap - (bRefCap : ℝ) * Dc)|
        ≤ ε_origCap →
      |eCap.devSlope - (PathSample.hostLogRateAt θ ω dep.sender t_cap
          - PathSample.devLogRateAt θ ω dep none t_cap)| ≤ ε_slopeCap →
      |eSpk.origin - (PathSample.hostReading θ ω (dep.host r) t_spk - (bRefSpk : ℝ) * Ds)|
        ≤ ε_origSpk →
      |eSpk.devSlope - (PathSample.hostLogRateAt θ ω (dep.host r) t_spk
          - PathSample.devLogRateAt θ ω dep (some (dep.device r)) t_spk)| ≤ ε_slopeSpk →
      PathSample.targetRegime θ (PathSample.captureAt θ ω dep ref)
        = PathSample.targetRegime θ (PathSample.captureAt θ ω dep n_tgt) →
      0 ≤ cand.1 → (ref : ℝ) ≤ cand.1 + (up.base.maxLat + knobs.ageSlack) * dep.rate →
      cand.1 ≤ (ref : ℝ) + (dep.devBlockSize none : ℝ) + (lookahead : ℕ) →
      (∀ j : ℕ, |(j : ℝ) - cand.1| < (lookahead : ℕ) → InHeld st.held j) → 0 ≤ z →
      baseRef + st.excess r ≤ up.base.maxLat →
      (let rawTgt : ℕ → ℝ := fun j => (ref : ℝ) + (eSpk.readAt dep.rate Ds j
          - unifiedOffsetFromSender cfg (dep.host r) st (eSpk.readAt dep.rate Ds j)
          - eCap.readAt dep.rate Dc ref - (baseRef + st.excess r)) * dep.rate
        let first := ((w.speaker r).block b).head?.getD 0
        let anchor : ℝ := match st.lastPlayed r with
          | none => max 0 (rawTgt first)
          | some (kLast, xLast) =>
              if first = kLast + 1
                ∧ decide ((ref : ℝ) ≤ xLast + 1 + u + (up.base.maxLat + knobs.ageSlack) * dep.rate)
              then xLast + 1 else max (xLast + 1 + u) (max 0 (rawTgt first))
        |rawTgt k - (anchor + ((k : ℝ) - (first : ℝ)))| ≤ knobs.clampDur * dep.rate) →
      σ.plays w lookahead r k = some cand.1 ∧ σ.plays w lookahead r k ≠ none
        ∧ |(t_out - w.captured z) - (unifiedBaseTarget up.base (w.target n_tgt) + st.excess r)|
            ≤ ε_spk + ε_clk + (ε_origCap + ε_slopeCap * Δc + devLinErr θ dep none Δc)
              + targetDriftLip θ (PathSample.targetRegime θ t_ref) * |t_tgt - t_ref|
              + (Real.exp maxClockLogRate - 1) * |t_out - t_ref|
              + (Real.exp maxClockLogRate - 1) * |z - (ref : ℝ)| / dep.rate := by
  intro σ w θ ω cfg up st cand z act Dc Ds t_cap t_spk t_out t_ref t_tgt dt Δc Δs ε_spk ε_clk
    baseRef hk hb he hask hbCap hbSpk hready hcapRef hfresh hspkEst hsync href hoff_eq hslp_eq
    hslp_bd hA hconn hdirect hα hβ hedge_off hedge_slp horigCap hslopeCap horigSpk hslopeSpk
    hsameReg hcand_nn hage_lo hage_hi hheld hz_nn hlvl_le hunsat
  have hplays := unifiedStepAsked_remote_plays_of_cand dep lookahead c u knobs w
    hk hb he hask hready hcapRef hfresh hcand_nn hage_lo hage_hi hheld
  refine ⟨hplays, by rw [hplays]; simp, ?_⟩
  have hrtt_pos : 0 < up.base.rttFloor := hkv.rttFloor_pos
  have hc := coversNonSender_of_deployment dep
  have hoff_bb : |info.off - ((w.clock (dep.host r)).read t_sync
      - (w.clock dep.sender).read t_sync)|
      ≤ α * Real.sqrt (act.length : ℝ) * max up.base.rttFloor R_sh := by
    rw [hoff_eq]; exact blindBlueSolve_offset_err_le_directRtt cfg up.base edges info.refTime hc
      hrtt_pos hA hconn (φ := fun v => (w.clock v).read t_sync - (w.clock dep.sender).read t_sync)
      (sub_self _) hα (fun u v e hm hne => by
        simpa [sub_sub_sub_cancel_right] using hedge_off u v e hm hne) (Or.inr hdirect)
  have hslp_bb : |info.slope - (PathSample.hostLogRateAt θ ω (dep.host r) t_sync
      - PathSample.hostLogRateAt θ ω dep.sender t_sync)|
      ≤ β * Real.sqrt (act.length : ℝ) * max up.base.rttFloor R_sh := by
    rw [hslp_eq]; exact blindBlueSolve_slope_err_le_directRtt cfg up.base edges info.refTime hc
      hrtt_pos hA hconn (δ := fun v => PathSample.hostLogRateAt θ ω v t_sync
        - PathSample.hostLogRateAt θ ω dep.sender t_sync) (sub_self _) hβ (fun u v e hm hne => by
          simpa [sub_sub_sub_cancel_right] using hedge_slp u v e hm hne) (Or.inr hdirect)
  have hspk_err : |eSpk.readAt dep.rate Ds k - (w.clock (dep.host r)).read ((w.speaker r).out k)|
      ≤ ε_spk := by
    have hdh_s : PathSample.devHost dep (some (dep.device r)) = dep.host r := dep.device_host r
    simpa [hbSpk, hdh_s, θ, ω, Ds, w, unifiedWorld, Sample.buildWorld, PathSample.buildWorld,
      PathSample.outAt] using unifiedWorld_devReadAt_error θ ω (extractRegular p.1 p.2) dep
      (some (dep.device r)) (PathSample.devStartTime ω (dep.device r)) eSpk k
      (by simpa [hbSpk, hdh_s, θ, ω] using horigSpk) (by simpa [hbSpk, hdh_s, θ, ω] using hslopeSpk)
  have hcap_err : |eCap.readAt dep.rate Dc ref - (w.clock dep.sender).read t_ref|
      ≤ ε_origCap + ε_slopeCap * Δc + devLinErr θ dep none Δc := by
    have hdh_c : PathSample.devHost dep none = dep.sender := rfl
    simpa [hbCap, hdh_c, θ, ω, Dc, Δc, t_ref, w, unifiedWorld, Sample.buildWorld,
      PathSample.buildWorld, PathSample.captureAt] using unifiedWorld_devReadAt_error θ ω
      (extractRegular p.1 p.2) dep none 0 eCap ref
      (by simpa [hbCap, hdh_c, θ, ω] using horigCap) (by simpa [hbCap, hdh_c, θ, ω] using hslopeCap)
  have hclk_err := unifiedOffsetFromSender_err_le dep p hrem st info hsync t_sync
    ((w.speaker r).out k) (eSpk.readAt dep.rate Ds k) href hoff_bb hslp_bb hslp_bd hspk_err
  have hmax_eq : max 0 (baseRef + st.excess r) = baseRef + st.excess r :=
    max_eq_right (add_nonneg
      (unifiedBaseTarget_nonneg up.base (PathSample.targetLatencyAt_pos θ _).le)
      (unifiedHostStateAt_excess_bounds dep lookahead c u hkv w lookahead
        (dep.host r) n r).1)
  have hz_eq : z = (ref : ℝ) + (eSpk.readAt dep.rate Ds k
      - unifiedOffsetFromSender cfg (dep.host r) st (eSpk.readAt dep.rate Ds k)
      - eCap.readAt dep.rate Dc ref - (baseRef + st.excess r)) * dep.rate := by
    have houtDur : cfg.outBlockDur r = Ds := by
      unfold UnifiedConfig.outBlockDur UnifiedConfig.outBlock cfg UnifiedConfig.ofDeployment Ds
      rw [Nat.max_eq_right (dep.devBlockSize_pos (some (dep.device r)))]
    dsimp only [z]; unfold unifiedStepAskedTargetAt unifiedAskedTarget unifiedAskedTargetK
    unfold unifiedNextSpkEst at hspkEst
    simp only [show w.host r = dep.host r from rfl] at hspkEst ⊢
    dsimp only [st, up, cfg, baseRef] at hcapRef houtDur hmax_eq hlvl_le hunsat ⊢
    rw [hcapRef, hspkEst, houtDur]; dsimp only
    unfold unifiedClampBlockTarget; dsimp only
    have hrate_eq : (UnifiedConfig.ofDeployment dep).rate = dep.rate := rfl
    have hu_eq :
        (paramsOfDeployment dep lookahead c u knobs).base.speedBound = u := rfl
    have hmin_eq : min (unifiedBaseTarget
          (paramsOfDeployment dep lookahead c u knobs).base
          (PathSample.targetLatencyAt θ (PathSample.captureAt θ ω dep ref))
        + (unifiedHostStateAt dep lookahead c u knobs w lookahead
            (dep.host r) n).excess r)
        (paramsOfDeployment dep lookahead c u knobs).base.maxLat
      = unifiedBaseTarget (paramsOfDeployment dep lookahead c u knobs).base
          (PathSample.targetLatencyAt θ (PathSample.captureAt θ ω dep ref))
        + (unifiedHostStateAt dep lookahead c u knobs w lookahead
            (dep.host r) n).excess r := min_eq_left hlvl_le
    have hcd : (paramsOfDeployment dep lookahead c u knobs).knobs.clampDur = knobs.clampDur := rfl
    have has : (paramsOfDeployment dep lookahead c u knobs).knobs.ageSlack = knobs.ageSlack := rfl
    simp only [hrate_eq, hu_eq, hcd, has, hmin_eq, hmax_eq]
    have hb := abs_le.mp hunsat
    cases hlp : (unifiedHostStateAt dep lookahead c u knobs w lookahead
        (dep.host r) n).lastPlayed r with
    | none =>
        rw [hlp] at hb; dsimp only at hb ⊢
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    | some lp =>
        rcases lp with ⟨kLast, xLast⟩
        rw [hlp] at hb; dsimp only at hb ⊢
        split_ifs at hb ⊢ <;> rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have htgt_err : |baseRef - unifiedBaseTarget up.base (w.target n_tgt)|
      ≤ targetDriftLip θ (PathSample.targetRegime θ t_ref) * |t_tgt - t_ref| := by
    have h1 := unifiedBaseTarget_lipschitz up.base
      (PathSample.targetLatencyAt θ (PathSample.captureAt θ ω dep ref)) (w.target n_tgt)
    have h2 := unifiedWorld_targetLatency_drift_le θ ω (extractRegular p.1 p.2) hsameReg
    rw [abs_sub_comm] at h2
    refine h1.trans ?_
    simpa [t_ref, t_tgt, w, unifiedWorld, Sample.buildWorld, PathSample.buildWorld] using h2
  rw [hz_eq] at hz_nn ⊢
  exact unifiedAskedTarget_latency_err_le dep p (dep.host r) ref t_out
    (eCap.readAt dep.rate Dc ref) (eSpk.readAt dep.rate Ds k)
    (unifiedOffsetFromSender cfg (dep.host r) st (eSpk.readAt dep.rate Ds k))
    baseRef (unifiedBaseTarget up.base (w.target n_tgt)) (st.excess r)
    hz_nn hspk_err hclk_err hcap_err htgt_err

end RemotePlayLiveness

/-! ## Section 4: Wired-LAN Graph-BLUE bound & `< 1 / 16` remote-window failure bound -/

section WiredLanProbabilisticBridge

/-- On `wiredLanSlice` (`baseRtt ≤ 2 ms`), `blindBlueSolve` bounds host `h`'s clock-offset error
purely by `α * √|E| * (2 / 1000 + δ_nic)`. -/
theorem wiredLan_blindBlue_offset_err_le [Fintype H] [DecidableEq H]
    (cfg : UnifiedConfig H R ℝ) (p : ProtocolParams ℝ) (edges : List (H × H × EdgeEst ℝ))
    (now : ℝ) (hc : CoversNonSender cfg.remotes cfg.sender) (hrtt : 0 < p.rttFloor)
    (hrtt_le : p.rttFloor ≤ 2 / 1000) (hA : AntisymmEdges (freshEdges p.adaptTime now edges))
    (hconn : ∀ v : H, Relation.ReflTransGen
      (fun u v => u ≠ v ∧ (edgeLookup (freshEdges p.adaptTime now edges) u v).isSome)
      cfg.sender v)
    {θ : HyperSpace H R} (hθ : θ ∈ wiredLanSlice) {φ : H → ℝ} (hφ0 : φ cfg.sender = 0)
    {α δ_nic : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ_nic)
    (hedge : ∀ u v e, (u, v, e) ∈ freshEdges p.adaptTime now edges → u ≠ v →
      |e.offsetAt now - (φ v - φ u)| ≤ α * max p.rttFloor e.minRtt)
    {h : H} (hdirect : h = cfg.sender ∨ ∃ e_sh,
      edgeLookup (freshEdges p.adaptTime now edges) cfg.sender h = some e_sh
        ∧ e_sh.minRtt ≤ PathSample.baseRtt (extractHyper θ) cfg.sender h + δ_nic) :
    |(blindBlueSolve cfg p edges now h).1 - φ h|
      ≤ α * Real.sqrt ((freshEdges p.adaptTime now edges).length : ℝ) * (2 / 1000 + δ_nic) := by
  have hbr := (wiredLanSlice_envelopes hθ cfg.sender h).2.1
  simpa [max_eq_right (by linarith : p.rttFloor ≤ 2 / 1000 + δ_nic)] using
    blindBlueSolve_offset_err_le_directRtt cfg p edges now hc hrtt hA hconn hφ0 hα hedge
      (R_sh := 2 / 1000 + δ_nic) (hdirect.imp_right fun ⟨e, hsh, hle⟩ => ⟨e, hsh, by linarith⟩)

open Classical in
/-- Under `RemotePlayContract` and parametric FEC/control headroom, the unrecovered block
probability for `(knobs.fecK + 2, knobs.fecK)` MDS-FEC is bounded explicitly by
`((knobs.fecK + 2).choose 3) * (p_mac ^ 5 + p_drop) ^ 3`. -/
theorem wiredLan_mdsFec_fail_le [DecidableEq H] (θ : HyperSpace H R) (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) {knobs : UnifiedKnobs ℝ}
    (hk : UnifiedKnobsValid knobs) (hC : RemotePlayContract dep lookahead u)
    (hctrl_lo : 4 ≤ (knobs.ctrlMsgsCap : ℕ))
    (hctrl_hi : 4 * (knobs.ctrlMsgsCap : ℕ) ≤ dep.messages / 2)
    (hfecK : 4 ≤ (knobs.fecK : ℕ)) (i j : H)
    (seq : Fin ((paramsOfDeployment dep lookahead c u knobs).base.fecK
      + (paramsOfDeployment dep lookahead c u knobs).base.fecParities) → ℕ)
    (hseq : Function.Injective seq)
    (sendAt : Fin ((paramsOfDeployment dep lookahead c u knobs).base.fecK
      + (paramsOfDeployment dep lookahead c u knobs).base.fecParities) → Time)
    {p_drop p_mac : ℝ} (hd0 : 0 ≤ p_drop) (hd1 : p_drop ≤ 1)
    (hm0 : 0 ≤ p_mac) (hm1 : p_mac ≤ 1) :
    let up := paramsOfDeployment dep lookahead c u knobs
    let clean := unifiedCleanBlockEvent θ dep i j sendAt p_drop p_mac
    let unrec : Set (DynSpace H R) := {ω : DynSpace H R |
      up.base.fecParities < (Finset.univ.filter fun a =>
        PathSample.lost (extractHyper θ) (extractDyn ω) dep i j (sendAt a) (seq a)).card}
    let B : ℝ := (((knobs.fecK : ℕ) + 2).choose 3 : ℝ) * (p_mac ^ 5 + p_drop) ^ 3
    ProbabilityTheory.cond dynMeasure clean unrec ≤ ENNReal.ofReal B
      ∧ dynMeasure (clean ∩ unrec) ≤ ENNReal.ofReal B := by
  intro up clean unrec B
  have hspec := hC.params_spec c hk hctrl_lo hctrl_hi hfecK
  have hfk : (up.base.fecK : ℕ) = (knobs.fecK : ℕ) := by rw [hspec.2.2.2.2.1]
  have hfp : up.base.fecParities = 2 := hspec.2.2.2.2.2.1
  have hmds := unified_indep_pktLoss_mdsFec_le θ dep lookahead c u knobs i j seq
    hseq sendAt hd0 hd1 hm0 hm1
  have hB : ENNReal.ofReal B = (((knobs.fecK : ℕ) + 2).choose 3 : ℝ≥0∞)
      * ENNReal.ofReal ((p_mac ^ 5 + p_drop) ^ 3) := by
    dsimp only [B]; rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hmds' : ProbabilityTheory.cond dynMeasure clean unrec
      ≤ (((knobs.fecK : ℕ) + 2).choose 3 : ℝ≥0∞) * ENNReal.ofReal ((p_mac ^ 5 + p_drop) ^ 3)
      ∧ dynMeasure (clean ∩ unrec)
      ≤ (((knobs.fecK : ℕ) + 2).choose 3 : ℝ≥0∞) * ENNReal.ofReal ((p_mac ^ 5 + p_drop) ^ 3) := by
    have h21 : (2 : ℕ) + 1 = 3 := rfl
    simpa [clean, unrec, up, hfk, hfp, h21, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast] using hmds
  rwa [hB]

open Classical in
/-- **Parametric wired-LAN remote-window failure bound:** on `wiredLanSlice` (`> 0`
`hyperMeasure`), under `RemotePlayContract`, the union of `(knobs.fecK + 2, knobs.fecK)` MDS-FEC
block loss, capture/speaker `≥ 1/4` device-outlier windows, and all-noisy probe windows has
`dynMeasure` bounded explicitly by
`((knobs.fecK + 2).choose 3) * (p_mac ^ 5 + p_drop) ^ 3 + (7/8)^|S_cap| + (7/8)^|S_spk|`
`+ (p_d + p_m + exp (-a_j))^|S_prb|`. -/
theorem wiredLan_remote_goodWindow_fail_le [Fintype H] [DecidableEq H]
    (θ : HyperSpace H R) (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs)
    (hC : RemotePlayContract dep lookahead u)
    (hctrl_lo : 4 ≤ (knobs.ctrlMsgsCap : ℕ))
    (hctrl_hi : 4 * (knobs.ctrlMsgsCap : ℕ) ≤ dep.messages / 2)
    (hfecK : 4 ≤ (knobs.fecK : ℕ)) (r : Fin R)
    (seq : Fin ((paramsOfDeployment dep lookahead c u knobs).base.fecK
      + (paramsOfDeployment dep lookahead c u knobs).base.fecParities) → ℕ)
    (hseq : Function.Injective seq)
    (sendAt : Fin ((paramsOfDeployment dep lookahead c u knobs).base.fecK
      + (paramsOfDeployment dep lookahead c u knobs).base.fecParities) → Time)
    (S_cap S_spk S_prb : Finset ℕ) {p_drop p_mac p_cap p_spk p_d p_m a_j : ℝ}
    (hd0 : 0 ≤ p_drop) (hd1 : p_drop ≤ 1) (hm0 : 0 ≤ p_mac) (hm1 : p_mac ≤ 1)
    (hc0 : 0 ≤ p_cap) (hc16 : p_cap ≤ 1 / 16) (hs0 : 0 ≤ p_spk) (hs16 : p_spk ≤ 1 / 16)
    (hpd0 : 0 ≤ p_d) (hpd1 : p_d ≤ 1) (hpm0 : 0 ≤ p_m) (hpm1 : p_m ≤ 1) (haj : 0 ≤ a_j) :
    let up := paramsOfDeployment dep lookahead c u knobs
    let badTrans : Set (DynSpace H R) :=
      unifiedCleanBlockEvent θ dep dep.sender (dep.host r) sendAt p_drop p_mac ∩
        {ω | up.base.fecParities < (Finset.univ.filter fun a =>
          PathSample.lost (extractHyper θ) (extractDyn ω) dep dep.sender (dep.host r)
            (sendAt a) (seq a)).card}
    let badCap : Set (DynSpace H R) := {ω | (1 / 4 : ℝ) * (S_cap.card : ℝ) ≤ ∑ b ∈ S_cap,
      ({ω' : DynSpace H R | ω' (.devOutU none b) < p_cap}).indicator (fun _ => (1 : ℝ)) ω}
    let badSpk : Set (DynSpace H R) := {ω | (1 / 4 : ℝ) * (S_spk.card : ℝ) ≤ ∑ b ∈ S_spk,
      ({ω' : DynSpace H R | ω' (.devOutU (some (dep.device r)) b) < p_spk}).indicator
        (fun _ => (1 : ℝ)) ω}
    let badPrb : Set (DynSpace H R) := ⋂ q ∈ S_prb, {ω : DynSpace H R |
      ω (.pktDropU dep.sender (dep.host r) q) < p_d
        ∨ ω (.pktMacU dep.sender (dep.host r) q) < p_m
        ∨ a_j < ω (.pktJitExp dep.sender (dep.host r) q)}
    0 < hyperMeasure (wiredLanSlice (H := H) (R := R))
      ∧ dynMeasure (badTrans ∪ badCap ∪ badSpk ∪ badPrb)
        ≤ ENNReal.ofReal ((((knobs.fecK : ℕ) + 2).choose 3 : ℝ) * (p_mac ^ 5 + p_drop) ^ 3
          + (7 / 8 : ℝ) ^ S_cap.card + (7 / 8 : ℝ) ^ S_spk.card
          + (p_d + p_m + Real.exp (-a_j)) ^ S_prb.card) := by
  refine ⟨hyperMeasure_wiredLanSlice_pos, ?_⟩
  have h1 := (wiredLan_mdsFec_fail_le θ dep lookahead c u hk hC hctrl_lo hctrl_hi hfecK
    dep.sender (dep.host r) seq hseq sendAt hd0 hd1 hm0 hm1).2
  have h2 := devFilter_outlier_quarter_le (H := H) (R := R) none S_cap hc0 hc16
  have h3 := devFilter_outlier_quarter_le (H := H) (R := R) (some (dep.device r)) S_spk hs0 hs16
  have h4 := probe_quarter_quiet_fail_prob_le (H := H) (R := R) dep.sender (dep.host r) S_prb
    hpd0 hpd1 hpm0 hpm1 haj
  have hnn1 : 0 ≤ (((knobs.fecK : ℕ) + 2).choose 3 : ℝ) * (p_mac ^ 5 + p_drop) ^ 3 := by positivity
  have hnn2 : 0 ≤ (7 / 8 : ℝ) ^ S_cap.card := by positivity
  have hnn3 : 0 ≤ (7 / 8 : ℝ) ^ S_spk.card := by positivity
  have hnn4 : 0 ≤ (p_d + p_m + Real.exp (-a_j)) ^ S_prb.card :=
    pow_nonneg (add_nonneg (add_nonneg hpd0 hpm0) (Real.exp_pos _).le) _
  refine ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add h1 h2)) h3)) h4)).trans_eq ?_
  rw [← ENNReal.ofReal_add hnn1 hnn2, ← ENNReal.ofReal_add (add_nonneg hnn1 hnn2) hnn3,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg hnn1 hnn2) hnn3) hnn4]

end WiredLanProbabilisticBridge

end Unisono.Solutions.Adaptive.Unified
