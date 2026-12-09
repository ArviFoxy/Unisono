/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingDisturbanceCell

/-!
# Spliced per-cell expectation lower bounds across all four disturbance types

Combines the pure-`d₂` cell integral lower bounds (`StreamingDisturbanceCell`)
with causal invariance before `outSampleFromM` and exact quiet-window stall
cancellation (`StreamingDisturbanceWindow`) via `Prior.spliceLinkAndHost_cell_lower`
to establish per-cell expectation lower bounds for any compared solution:

* `cell_spliced_host_lower`: sender host pauses at `readyHostSet`,
* `cell_spliced_linkPause_lower`, `cell_spliced_outage_lower`, and
  `cell_spliced_linkSlow_lower`: link pauses + burst outages at
  `hostClearSet ∩ readyLinkSet`,
* `cell_spliced_jitter_lower`: redrawn link jitter at
  `hostClearSet ∩ linkIdleSet ∩ readyLinkSet`,
* `cell_spliced_all_lower`: combined per-cell expectation bound bounded above
  by `∫⁻ ω, fireWindowCostSG ... (D ω) j ∂P`.
-/

@[expose] public noncomputable section

namespace Unisono.Spec.StreamingWorld

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open GenerativeWorld (Tame backlogM)

variable {H : Type} {R : ℕ}

/-! ## Cut-sample indices, readiness sets, and cut-time buffers -/

/-- First output sample of speaker `r` at or after `j * ℓ`. -/
def hostCutSample (m : Told H R) (f : Member m) (ℓ : ℝ) (r : Fin R) (d : Draw H R) (j : ℕ) : ℕ :=
  outSampleFromM m f d r ((j : ℝ) * ℓ)

/-- First output sample of speaker `r` at or after `j * ℓ + δ_r`. -/
def linkCutSample (m : Told H R) (f : Member m) (ℓ : ℝ) (r : Fin R) (d : Draw H R) (j : ℕ) : ℕ :=
  outSampleFromM m f d r ((j : ℝ) * ℓ + d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r))

/-- Readiness event for a sender-host pause in cell `j`: capture block 0 has
finished by `(j + 1) * ℓ`, speaker `r` has started before `j * ℓ`, and the
solution played a sample at `hostCutSample - 1`. -/
def readyHostSet (S : Fin R → ℕ → Set (Draw H R)) (m : Told H R) (f : Member m) (ℓ : ℝ)
    (r : Fin R) (j : ℕ) : Set (Draw H R) :=
  {d | d.captureAtM f (m.devBlockSize none - 1) < ((j + 1 : ℕ) : ℝ) * ℓ
    ∧ d.outAtM f r 0 < (j : ℝ) * ℓ
    ∧ d ∈ S r (hostCutSample m f ℓ r d j - 1)}

/-- Readiness event for a link disturbance in cell `j`: capture block 0 has
finished by `(j + 1) * ℓ`, speaker `r` has started before `j * ℓ + δ_r`, and
the solution played a sample at `linkCutSample - 1`. -/
def readyLinkSet (S : Fin R → ℕ → Set (Draw H R)) (m : Told H R) (f : Member m) (ℓ : ℝ)
    (r : Fin R) (j : ℕ) : Set (Draw H R) :=
  {d | d.captureAtM f (m.devBlockSize none - 1) < ((j + 1 : ℕ) : ℝ) * ℓ
    ∧ d.outAtM f r 0 < (j : ℝ) * ℓ + d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r)
    ∧ d ∈ S r (linkCutSample m f ℓ r d j - 1)}

/-- Buffer-in-time just before `hostCutSample` (always nonnegative). -/
def bufHostAt (G : Fin R → ℕ → Draw H R → ℝ) (m : Told H R) (f : Member m) (ℓ : ℝ)
    (r : Fin R) (j : ℕ) (d : Draw H R) : ℝ :=
  bufAtM m f d r (hostCutSample m f ℓ r d j - 1) (G r (hostCutSample m f ℓ r d j - 1) d)

/-- Buffer-in-time just before `linkCutSample` (always nonnegative). -/
def bufLinkAt (G : Fin R → ℕ → Draw H R → ℝ) (m : Told H R) (f : Member m) (ℓ : ℝ)
    (r : Fin R) (j : ℕ) (d : Draw H R) : ℝ :=
  bufAtM m f d r (linkCutSample m f ℓ r d j - 1) (G r (linkCutSample m f ℓ r d j - 1) d)

theorem bufHostAt_nonneg (G : Fin R → ℕ → Draw H R → ℝ) (m : Told H R) (f : Member m) (ℓ : ℝ)
    (r : Fin R) (j : ℕ) (d : Draw H R) : 0 ≤ bufHostAt G m f ℓ r j d :=
  bufAtM_nonneg m f d r _ _

theorem bufLinkAt_nonneg (G : Fin R → ℕ → Draw H R → ℝ) (m : Told H R) (f : Member m) (ℓ : ℝ)
    (r : Fin R) (j : ℕ) (d : Draw H R) : 0 ≤ bufLinkAt G m f ℓ r j d :=
  bufAtM_nonneg m f d r _ _

private theorem measurable_eval_nat {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {g : α → ℕ → γ} (hg : ∀ n, Measurable fun a => g a n) {k : α → ℕ} (hk : Measurable k) :
    Measurable fun a => g a (k a) := by
  intro s hs
  have hpre : (fun a => g a (k a)) ⁻¹' s = ⋃ n : ℕ, (k ⁻¹' {n}) ∩ ((fun a => g a n) ⁻¹' s) := by
    ext a; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun ha => ⟨k a, rfl, ha⟩, fun ⟨n, hn, ha⟩ => hn ▸ ha⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun n => (hk (measurableSet_singleton n)).inter (hg n hs)

private theorem measurableSet_mem_eval_nat {α : Type*} [MeasurableSpace α]
    {S : ℕ → Set α} (hS : ∀ n, MeasurableSet (S n)) {k : α → ℕ} (hk : Measurable k) :
    MeasurableSet {a | a ∈ S (k a)} := by
  have heq : {a | a ∈ S (k a)} = ⋃ n : ℕ, (k ⁻¹' {n}) ∩ S n := by
    ext a; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun ha => ⟨k a, rfl, ha⟩, fun ⟨n, hn, ha⟩ => hn ▸ ha⟩
  rw [heq]
  exact MeasurableSet.iUnion fun n => (hk (measurableSet_singleton n)).inter (hS n)

theorem measurable_hostCutSample (m : Told H R) (f : Member m) (ℓ : ℝ) (r : Fin R) (j : ℕ) :
    Measurable fun d : Draw H R => hostCutSample m f ℓ r d j :=
  measurable_outSampleFromM f r measurable_const

theorem measurable_linkCutSample (m : Told H R) (f : Member m) (ℓ : ℝ) (r : Fin R) (j : ℕ) :
    Measurable fun d : Draw H R => linkCutSample m f ℓ r d j :=
  measurable_outSampleFromM f r (measurable_const.add
    (((measurable_pi_apply (m.host r)).comp ((measurable_pi_apply m.sender).comp measurable_draw_split)).mul
      measurable_const))

theorem measurableSet_readyHostSet {S : Fin R → ℕ → Set (Draw H R)}
    (hS : ∀ r k, MeasurableSet (S r k)) (m : Told H R) (f : Member m) (ℓ : ℝ) (r : Fin R) (j : ℕ) :
    MeasurableSet (readyHostSet S m f ℓ r j) := by
  have h1 : MeasurableSet {d : Draw H R | d.captureAtM f (m.devBlockSize none - 1) < ((j + 1 : ℕ) : ℝ) * ℓ} :=
    measurableSet_lt (measurable_captureAtM f (m.devBlockSize none - 1)) measurable_const
  have h2 : MeasurableSet {d : Draw H R | d.outAtM f r 0 < (j : ℝ) * ℓ} :=
    measurableSet_lt (measurable_outAtM f r 0) measurable_const
  have hk : Measurable fun d : Draw H R => hostCutSample m f ℓ r d j - 1 :=
    (Measurable.of_discrete (f := fun n : ℕ => n - 1)).comp (measurable_hostCutSample m f ℓ r j)
  have h3 : MeasurableSet {d : Draw H R | d ∈ S r (hostCutSample m f ℓ r d j - 1)} :=
    measurableSet_mem_eval_nat (hS r) hk
  exact h1.inter (h2.inter h3)

theorem measurableSet_readyLinkSet {S : Fin R → ℕ → Set (Draw H R)}
    (hS : ∀ r k, MeasurableSet (S r k)) (m : Told H R) (f : Member m) (ℓ : ℝ) (r : Fin R) (j : ℕ) :
    MeasurableSet (readyLinkSet S m f ℓ r j) := by
  have h1 : MeasurableSet {d : Draw H R | d.captureAtM f (m.devBlockSize none - 1) < ((j + 1 : ℕ) : ℝ) * ℓ} :=
    measurableSet_lt (measurable_captureAtM f (m.devBlockSize none - 1)) measurable_const
  have h2 : MeasurableSet {d : Draw H R | d.outAtM f r 0
      < (j : ℝ) * ℓ + d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r)} :=
    measurableSet_lt (measurable_outAtM f r 0)
      (measurable_const.add
        (((measurable_pi_apply (m.host r)).comp ((measurable_pi_apply m.sender).comp measurable_draw_split)).mul
          measurable_const))
  have hk : Measurable fun d : Draw H R => linkCutSample m f ℓ r d j - 1 :=
    (Measurable.of_discrete (f := fun n : ℕ => n - 1)).comp (measurable_linkCutSample m f ℓ r j)
  have h3 : MeasurableSet {d : Draw H R | d ∈ S r (linkCutSample m f ℓ r d j - 1)} :=
    measurableSet_mem_eval_nat (hS r) hk
  exact h1.inter (h2.inter h3)

theorem measurable_bufHostAt {G : Fin R → ℕ → Draw H R → ℝ}
    (hG : ∀ r k, Measurable (G r k)) (m : Told H R) (f : Member m) (ℓ : ℝ) (r : Fin R) (j : ℕ) :
    Measurable fun d : Draw H R => bufHostAt G m f ℓ r j d := by
  have hk : Measurable fun d : Draw H R => hostCutSample m f ℓ r d j - 1 :=
    (Measurable.of_discrete (f := fun n : ℕ => n - 1)).comp (measurable_hostCutSample m f ℓ r j)
  exact measurable_bufAtM f r hk (measurable_eval_nat (hG r) hk)

theorem measurable_bufLinkAt {G : Fin R → ℕ → Draw H R → ℝ}
    (hG : ∀ r k, Measurable (G r k)) (m : Told H R) (f : Member m) (ℓ : ℝ) (r : Fin R) (j : ℕ) :
    Measurable fun d : Draw H R => bufLinkAt G m f ℓ r j d := by
  have hk : Measurable fun d : Draw H R => linkCutSample m f ℓ r d j - 1 :=
    (Measurable.of_discrete (f := fun n : ℕ => n - 1)).comp (measurable_linkCutSample m f ℓ r j)
  exact measurable_bufAtM f r hk (measurable_eval_nat (hG r) hk)

private theorem measurable_eventStallCap_comp {α : Type*} [MeasurableSpace α]
    (m : Told H R) (wM wD u C_cap off : ℝ) {B L : α → ℝ} (hB : Measurable B) (hL : Measurable L) :
    Measurable fun a => eventStallCap m wM wD u C_cap (B a) off (L a) := by
  unfold eventStallCap eventStall stallSampleCost eventExcess
  refine measurable_const.min (ENNReal.measurable_ofReal.comp ?_)
  have hex_m : Measurable fun a =>
      m.rate * ((1 - u) * Real.exp (-m.clockTolerance) * L a
          - Real.exp m.clockTolerance * B a - off)
        - (3 * (1 - u) + 2 * Real.exp (2 * m.clockTolerance)) :=
    (measurable_const.mul
      (((measurable_const.mul hL).sub (measurable_const.mul hB)).sub measurable_const)).sub
      measurable_const
  exact Measurable.ite (measurableSet_lt measurable_const hex_m)
    (measurable_const.add (measurable_const.mul ((hex_m.sub measurable_const).max measurable_const)))
    measurable_const

/-! ## Splice invariance helpers -/

private theorem backlogM_splicePath_of_le {θ t : Time} (ht : t ≤ θ) {X Y : Time → ℝ}
    (hX : ∀ u, ContinuousWithinAt X (Set.Ici u) u)
    (hY : ∀ u, ContinuousWithinAt Y (Set.Ici u) u) :
    backlogM (splicePath θ X Y) t = backlogM X t := by
  rw [GenerativeWorld.backlogM_eq_iSup (splicePath_rightContinuous hX hY) t,
    GenerativeWorld.backlogM_eq_iSup hX t]
  congr 1; funext q
  have hq : (0 : ℝ) ≤ ((q : ℚ) : ℝ) := by exact_mod_cast q.2
  have hval : ∀ u ≤ θ, splicePath θ X Y u = X u := fun u hu => by
    rcases eq_or_lt_of_le hu with rfl | hlt
    · exact splicePath_at u X Y
    · exact splicePath_of_lt X Y hlt
  rw [hval t ht, hval (t - ((q : ℚ) : ℝ)) (by linarith)]

private theorem cellInc_splicePath_of_ge {θ ℓ : ℝ} (hℓ : 0 < ℓ) {X Y : Time → ℝ} {k : ℕ}
    (hk : θ ≤ (k : ℝ) * ℓ) :
    cellInc ℓ (splicePath θ X Y) k = cellInc ℓ Y k := by
  unfold cellInc
  exact splicePath_sub_of_ge X Y hk (by push_cast; linarith)

private theorem exists_measurableNull_outageTame [DecidableEq H] [Countable H]
    (m : Told H R) (f : Member m) (r : Fin R) :
    ∃ N_tame : Set (Draw H R), MeasurableSet N_tame ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (D : Ω → Draw H R),
        Prior m f P D → P (D ⁻¹' N_tame) = 0) ∧
      ∀ d : Draw H R, d.Regular f → d.Shaped f → d ∉ N_tame →
        Tame (d.outage m.sender (m.host r)) := by
  have hP := shapedPrior m f
  have hae := hP.ae_outage_tame m.sender (m.host r)
  rw [ae_iff] at hae
  obtain ⟨M₁, hsub₁, hM₁m, hM₁0⟩ := exists_measurable_superset_of_null hae
  rcases MeasurableSpace.measurableSet_comap.mp hM₁m with ⟨N₁, hN₁m, hN₁pre⟩
  refine ⟨N₁, hN₁m, ?_, ?_⟩
  · intro Ω _ P D hD
    have hmap := hD.map_draw_eq hP
    rw [← Measure.map_apply_of_aemeasurable hD.aemeasurable hN₁m, hmap,
      Measure.map_apply_of_aemeasurable hP.aemeasurable hN₁m, hN₁pre]
    exact hM₁0
  · intro d hr hs hdN
    by_contra hnot
    have hmem : (⟨d, hr, hs⟩ : ShapedDraw m f) ∈ M₁ := hsub₁ hnot
    rw [← hN₁pre] at hmem
    exact hdN hmem

/-! ## 1. Spliced cell lower bound for sender host pauses -/

theorem cell_spliced_host_lower [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+) {u wM wD C_cap ℓ : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hℓ : 0 < ℓ)
    {M : ℕ} (hM : 1 ≤ M) {r : Fin R} (hr : m.host r ≠ m.sender) (j : ℕ)
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ} {N : Set (Draw H R)}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (hNm : MeasurableSet N) (hN0 : P (D ⁻¹' N) = 0)
    (hNok : ∀ (d : Draw H R) (hd : d.Regular f), d.Shaped f → d ∉ N →
      (∀ r' k, σ.plays (drawWorld m f hex d hd) lookahead r' k = playsSG S G d r' k)
        ∧ σ.WithinStep (drawWorld m f hex d hd) lookahead u) :
    ∫⁻ ω in D ⁻¹' readyHostSet S m f ℓ r j,
        ENNReal.ofReal ℓ * hostCurveDisc m f wM wD u C_cap ℓ M r (bufHostAt G m f ℓ r j (D ω)) ∂P
      ≤ ∫⁻ ω, min (ENNReal.ofReal C_cap) (fireKindCostSG m f ℓ M r wM wD S G .hostPause (D ω) j) ∂P := by
  classical
  have _ := hD.prob
  set s := m.sender
  set h := m.host r
  set θ : Time := (j : ℝ) * ℓ
  set sep := if f.hostPauseRate s = 0 then (0 : ℝ) else f.roundTrip s h
  set off := hostDriftOffset m f u r + Real.exp m.clockTolerance * ℓ
  have hθ : 0 ≤ θ := mul_nonneg (Nat.cast_nonneg j) hℓ.le
  let evH : Set (Draw H R) := {d | 0 < f.hostPauseRate s
    ∧ cellInc ℓ (d.linkPaused s h) j = 0 ∧ cellInc ℓ (d.outage s h) j = 0
    ∧ 0 < cellInc ℓ (d.hostPaused s) j}
  have hevHm : MeasurableSet evH :=
    (MeasurableSet.const _).inter
      (((measurableSet_singleton 0).preimage
          ((measurable_cellInc_path ℓ j).comp ((measurable_pi_apply h).comp
            ((measurable_pi_apply s).comp measurable_draw_linkPaused)))).inter
        (((measurableSet_singleton 0).preimage
            ((measurable_cellInc_path ℓ j).comp ((measurable_pi_apply h).comp
              ((measurable_pi_apply s).comp measurable_draw_outage)))).inter
          (measurableSet_lt measurable_const
            ((measurable_cellInc_path ℓ j).comp ((measurable_pi_apply s).comp
              measurable_draw_hostPaused)))))
  let low : Draw H R → Draw H R → ℝ≥0∞ := fun d₁ d₂ =>
    evH.indicator (fun d => eventStallCap m wM wD u C_cap (bufHostAt G m f ℓ r j d₁) off
      (min (cellInc ℓ (d.hostPaused s) j)
        (((firstSlowJumpAfter m ℓ M r d j - 1 : ℕ) : ℝ) * ℓ - sep))) d₂
  have hlow_m : Measurable fun p : Draw H R × Draw H R => low p.1 p.2 := by
    have hset : MeasurableSet (Set.univ ×ˢ evH : Set (Draw H R × Draw H R)) :=
      MeasurableSet.univ.prod hevHm
    have hB : Measurable fun p : Draw H R × Draw H R => bufHostAt G m f ℓ r j p.1 :=
      (measurable_bufHostAt hGm m f ℓ r j).comp measurable_fst
    have hL : Measurable fun p : Draw H R × Draw H R =>
        min (cellInc ℓ (p.2.hostPaused s) j)
          (((firstSlowJumpAfter m ℓ M r p.2 j - 1 : ℕ) : ℝ) * ℓ - sep) :=
      (((measurable_cellInc_path ℓ j).comp ((measurable_pi_apply s).comp
          measurable_draw_hostPaused)).comp measurable_snd).min
        ((((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
            (((measurable_firstSlowJumpAfter m ℓ M r j).comp measurable_snd).sub measurable_const)).mul
          measurable_const).sub measurable_const)
    have hval : Measurable fun p : Draw H R × Draw H R =>
        eventStallCap m wM wD u C_cap (bufHostAt G m f ℓ r j p.1) off
          (min (cellInc ℓ (p.2.hostPaused s) j)
            (((firstSlowJumpAfter m ℓ M r p.2 j - 1 : ℕ) : ℝ) * ℓ - sep)) :=
      measurable_eventStallCap_comp m wM wD u C_cap off hB hL
    have hrew : (fun p : Draw H R × Draw H R => low p.1 p.2)
        = (Set.univ ×ˢ evH).indicator (fun p => eventStallCap m wM wD u C_cap
            (bufHostAt G m f ℓ r j p.1) off
            (min (cellInc ℓ (p.2.hostPaused s) j)
              (((firstSlowJumpAfter m ℓ M r p.2 j - 1 : ℕ) : ℝ) * ℓ - sep))) := by
      funext ⟨d₁, d₂⟩; by_cases hc : d₂ ∈ evH <;> simp [low, hc]
    rw [hrew]; exact hval.indicator hset
  have hpath : ∀ d₁ d₂ : Draw H R,
      d₁.Regular f → d₂.Regular f → d₁.Shaped f → d₂.Shaped f →
      d₁ ∉ N → d₂ ∉ N → d₁.spliceLinkAndHost s h s θ θ d₂ ∉ N →
      d₁ ∈ readyHostSet S m f ℓ r j →
      low d₁ d₂ ≤ min (ENNReal.ofReal C_cap) (fireKindCostSG m f ℓ M r wM wD S G .hostPause
        (d₁.spliceLinkAndHost s h s θ θ d₂) j) := by
    intro d₁ d₂ hr₁ hr₂ hs₁ hs₂ hN₁ _ hNs hA₁
    set d' := d₁.spliceLinkAndHost s h s θ θ d₂
    have hd' : d'.Regular f := hr₁.spliceLinkAndHost hr₂ s h s θ θ
    by_cases hc : d₂ ∈ evH
    · rw [show low d₁ d₂ = eventStallCap m wM wD u C_cap (bufHostAt G m f ℓ r j d₁) off
          (min (cellInc ℓ (d₂.hostPaused s) j)
            (((firstSlowJumpAfter m ℓ M r d₂ j - 1 : ℕ) : ℝ) * ℓ - sep))
        from Set.indicator_of_mem hc _]
      have hP_eq : ∀ k, j ≤ k → cellInc ℓ (d'.linkPaused s h) k = cellInc ℓ (d₂.linkPaused s h) k :=
        fun k hk => by
          have : d'.linkPaused s h = splicePath θ (d₁.linkPaused s h) (d₂.linkPaused s h) := by
            simp [d', Draw.spliceLinkAndHost, Draw.spliceHost, Draw.spliceLink]
          rw [this]
          exact cellInc_splicePath_of_ge hℓ (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hℓ.le)
      have hO_eq : ∀ k, j ≤ k → cellInc ℓ (d'.outage s h) k = cellInc ℓ (d₂.outage s h) k :=
        fun k hk => by
          have : d'.outage s h = splicePath θ (d₁.outage s h) (d₂.outage s h) := by
            simp [d', Draw.spliceLinkAndHost, Draw.spliceHost, Draw.spliceLink]
          rw [this]
          exact cellInc_splicePath_of_ge hℓ (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hℓ.le)
      have hH_eq : ∀ k, j ≤ k → cellInc ℓ (d'.hostPaused s) k = cellInc ℓ (d₂.hostPaused s) k :=
        fun k hk => by
          have : d'.hostPaused s = splicePath θ (d₁.hostPaused s) (d₂.hostPaused s) := by
            simp [d', Draw.spliceLinkAndHost, Draw.spliceHost, Draw.spliceLink]
          rw [this]
          exact cellInc_splicePath_of_ge hℓ (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hℓ.le)
      have hfk : fireKindOf m f ℓ r d' j = some .hostPause := by
        unfold fireKindOf; dsimp only
        rw [hP_eq j le_rfl, hO_eq j le_rfl, hH_eq j le_rfl]
        exact ite_eq_left hc
      have hmS : firstSlowJumpAfter m ℓ M r d' j = firstSlowJumpAfter m ℓ M r d₂ j := by
        unfold firstSlowJumpAfter
        congr 1; funext k
        by_cases hk : j ≤ j + k
        · rw [hP_eq (j + k) hk, hO_eq (j + k) hk, hH_eq (j + k) hk]
        · omega
      have hcut : fireCutTime m f ℓ r d' j = θ := by unfold fireCutTime; rw [hfk]
      have hav : fireAvailLen m f ℓ M r d' j
          = min (cellInc ℓ (d₂.hostPaused s) j)
              (((firstSlowJumpAfter m ℓ M r d₂ j - 1 : ℕ) : ℝ) * ℓ - sep) := by
        unfold fireAvailLen; dsimp only; rw [hfk]; dsimp only; rw [hH_eq j le_rfl, hmS]
      have hcap0 : d'.captureAt f (m.devBlockSize none - 1) < θ + ℓ := by
        have h1 := hA₁.1
        rw [Draw.captureAtM_eq hr₁] at h1
        change d₁.captureAt f (m.devBlockSize none - 1) < θ + ℓ
        push_cast at h1; linarith
      have hout0 : d'.outAt f r 0 < θ := by
        have h1 := hA₁.2.1
        rw [Draw.outAtM_eq hr₁] at h1
        exact h1
      have hk1 : 1 ≤ hostCutSample m f ℓ r d₁ j := (outSampleFromM_bounds hr₁ r hout0).1
      have hδ_le : d'.split s h * f.roundTrip s h ≤ f.roundTrip s h := by
        have := (hd'.split_mem s h).2; nlinarith [f.roundTrip_pos s h]
      have hδ_nn : 0 ≤ d'.split s h * f.roundTrip s h :=
        mul_nonneg (hd'.split_mem s h).1.le (f.roundTrip_pos s h).le
      have hT_le : θ ≤ θ + d'.split s h * f.roundTrip s h := by linarith
      have hprev : σ.plays (drawWorld m f hex d' hd') lookahead r (outSampleFromM m f d' r θ - 1)
          = some (G r (hostCutSample m f ℓ r d₁ j - 1) d₁) := by
        have hk_lt : hostCutSample m f ℓ r d₁ j - 1 < outSampleFromM m f d₁ r θ :=
          show hostCutSample m f ℓ r d₁ j - 1 < hostCutSample m f ℓ r d₁ j by omega
        have heq_spl := plays_eq_before_outSampleFromM_spliceLinkAndHost hex hr₁ hr₂
          (hs₁.jitterCount_monotone s h) σ lookahead (θ_L := θ) (θ_H := θ) (T_cut := θ)
          hT_le le_rfl hk_lt
        have heq1 := (hNok d₁ hr₁ hs₁ hN₁).1 r (hostCutSample m f ℓ r d₁ j - 1)
        have hS1 : d₁ ∈ S r (hostCutSample m f ℓ r d₁ j - 1) := hA₁.2.2
        change σ.plays (drawWorld m f hex d' hd') lookahead r (hostCutSample m f ℓ r d₁ j - 1) = _
        rw [heq_spl, heq1]
        simp [playsSG, hS1]
      have hquiet : ∀ u' q a, θ + ℓ ≤ u' →
          (drawWorld m f hex d' hd').network.deliver s h u' q = some a →
          θ + cellInc ℓ (d'.hostPaused s) j + d'.split s h * f.roundTrip s h ≤ a := by
        intro u' q a hu' ha
        have hu1' : ((j + 1 : ℕ) : ℝ) * ℓ ≤ u' := by push_cast; linarith
        exact quiet_of_hostPaused hex hd' hℓ j u' q a hu1' ha
      have he_le : θ + d'.split s h * f.roundTrip s h + fireAvailLen m f ℓ M r d' j
            - 2 * Real.exp m.clockTolerance / m.rate
          ≤ θ + cellInc ℓ (d'.hostPaused s) j + d'.split s h * f.roundTrip s h := by
        have h1 : fireAvailLen m f ℓ M r d' j ≤ cellInc ℓ (d'.hostPaused s) j := by
          rw [hav, hH_eq j le_rfl]; exact min_le_left _ _
        have h2 : 0 < 2 * Real.exp m.clockTolerance / m.rate :=
          div_pos (mul_pos zero_lt_two (Real.exp_pos _)) m.rate_pos
        linarith
      have hoff : Real.exp m.clockTolerance * ℓ
            + (Real.exp m.clockTolerance - (1 - u) * Real.exp (-m.clockTolerance))
              * (θ + d'.split s h * f.roundTrip s h - θ) ≤ off := by
        unfold off hostDriftOffset
        have hsub : θ + d'.split s h * f.roundTrip s h - θ = d'.split s h * f.roundTrip s h := by ring
        rw [hsub]
        have hcoeff : 0 ≤ Real.exp m.clockTolerance - (1 - u) * Real.exp (-m.clockTolerance) := by
          have h1 : Real.exp (-m.clockTolerance) ≤ Real.exp m.clockTolerance :=
            Real.exp_le_exp.mpr (by linarith [m.clockTolerance_nonneg])
          have h2 : (1 - u) * Real.exp (-m.clockTolerance) ≤ 1 * Real.exp (-m.clockTolerance) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
          linarith
        have h1 : (Real.exp m.clockTolerance - (1 - u) * Real.exp (-m.clockTolerance))
              * (d'.split s h * f.roundTrip s h)
            ≤ (Real.exp m.clockTolerance - (1 - u) * Real.exp (-m.clockTolerance))
              * f.roundTrip s h :=
          mul_le_mul_of_nonneg_left hδ_le hcoeff
        linarith
      have hst := eventStall_le_cellWindowCost hex hd' σ lookahead hframes hr hu0 hu1
        (hNok d' hd' (hs₁.spliceLinkAndHost hs₂ s h s hθ hθ) hNs).2 hwM hwD hℓ.le hT_le hcap0 hout0
        hquiet he_le hoff hprev
      dsimp only at hst
      have hbuf_eq : bufAtM m f d' r (outSampleFromM m f d' r θ - 1)
          (G r (hostCutSample m f ℓ r d₁ j - 1) d₁) = bufHostAt G m f ℓ r j d₁ := rfl
      rw [hbuf_eq, hav] at hst
      refine le_min (min_le_left _ _) ((min_le_right _ _).trans (hst.trans_eq ?_))
      unfold fireKindCostSG fireWindowCostSG
      rw [ite_eq_left hfk]
      have hplays_eq : σ.plays (drawWorld m f hex d' hd') lookahead r = playsSG S G d' r :=
        funext fun k => (hNok d' hd' (hs₁.spliceLinkAndHost hs₂ s h s hθ hθ) hNs).1 r k
      have hstart_eq : fireStartSample m f ℓ r d' j = outSampleFromM m f d' r θ := by
        unfold fireStartSample; rw [hcut]
      have hend_eq : fireEndSample m f ℓ M r d' j
          = outSampleAfterM m f d' r (θ + d'.split s h * f.roundTrip s h
              + fireAvailLen m f ℓ M r d' j - 2 * Real.exp m.clockTolerance / m.rate) - 1 := rfl
      have hne_iff : (d'.outAt f r (outSampleFromM m f d' r θ)
            ≤ θ + d'.split s h * f.roundTrip s h + fireAvailLen m f ℓ M r d' j
              - 2 * Real.exp m.clockTolerance / m.rate)
          ↔ fireNonempty m f ℓ M r d' j := by
        unfold fireNonempty fireEndTime
        rw [hfk, hstart_eq, Draw.outAtM_eq hd']
        simp only [Option.isSome_some, true_and]
        exact ⟨fun hle => ⟨hk1, hle⟩, fun h => h.2⟩
      unfold cellWindowCost
      rw [hplays_eq, hstart_eq, hend_eq, ← hav]
      by_cases hne : d'.outAt f r (outSampleFromM m f d' r θ)
          ≤ θ + d'.split s h * f.roundTrip s h + fireAvailLen m f ℓ M r d' j
            - 2 * Real.exp m.clockTolerance / m.rate
      · rw [ite_eq_left hne, ite_eq_left (hne_iff.mp hne)]
      · rw [ite_eq_right hne, ite_eq_right (mt hne_iff.mpr hne)]
    · rw [show low d₁ d₂ = 0 from Set.indicator_of_notMem hc _]; exact zero_le
  have hspl := hD.spliceLinkAndHost_cell_lower (i₀ := s) (j₀ := h) (h₀ := s) hθ hθ
    MeasurableSet.univ (measurableSet_readyHostSet hSm m f ℓ r j) hNm (Set.subset_univ _)
    (fun _ _ _ _ _ => trivial) hN0
    (measurable_const.min (measurable_fireKindCostSG m f ℓ M r wM wD hSm hGm .hostPause j))
    hlow_m hpath
  have hpre_univ : D ⁻¹' Set.univ = Set.univ := rfl
  rw [hpre_univ, Measure.restrict_univ] at hspl
  refine (lintegral_mono fun ω => ?_).trans hspl
  exact hD.lintegral_host_cell_ge hwM hwD hu0 hu1 hℓ hM hr j (bufHostAt_nonneg G m f ℓ r j (D ω))

/-! ## 2. Spliced cell lower bounds for link pauses and burst outages -/

private theorem hostClearSet_splice_inv [DecidableEq H] {m : Told H R} {f : Member m} {r : Fin R}
    {θ : Time} {d₁ d₂ : Draw H R} (hs₁ : d₁.Shaped f) (hs₂ : d₂.Shaped f)
    (h1 : d₁ ∈ hostClearSet m f r θ) :
    d₁.spliceLinkAndHost m.sender (m.host r) m.sender θ (θ + f.roundTrip m.sender (m.host r)) d₂
      ∈ hostClearSet m f r θ := by
  set s := m.sender
  set Rtt := f.roundTrip s (m.host r)
  have hRtt : 0 < Rtt := f.roundTrip_pos s (m.host r)
  unfold hostClearSet at h1 ⊢
  by_cases h0 : f.hostPauseRate s = 0
  · rw [ite_eq_left h0]; trivial
  · rw [ite_eq_right h0] at h1 ⊢
    have hH : (d₁.spliceLinkAndHost s (m.host r) s θ (θ + Rtt) d₂).hostPaused s
        = splicePath (θ + Rtt) (d₁.hostPaused s) (d₂.hostPaused s) := by
      simp [Draw.spliceLinkAndHost, Draw.spliceHost, Draw.spliceLink]
    refine ⟨?_, ?_⟩
    · rw [hH, backlogM_splicePath_of_le (by linarith) (hs₁.hostPaused_right s)
        (hs₂.hostPaused_right s)]
      exact h1.1
    · rw [hH, splicePath_at, splicePath_of_lt _ _ (by linarith)]
      exact h1.2

private theorem linkIdleSet_splice_inv [DecidableEq H] {m : Told H R} {f : Member m} {r : Fin R}
    {θ : Time} {d₁ d₂ : Draw H R} (hs₁ : d₁.Shaped f) (hs₂ : d₂.Shaped f)
    (h1 : d₁ ∈ linkIdleSet m r θ) :
    d₁.spliceLinkAndHost m.sender (m.host r) m.sender θ (θ + f.roundTrip m.sender (m.host r)) d₂
      ∈ linkIdleSet m r θ := by
  set s := m.sender
  set h := m.host r
  unfold linkIdleSet at h1 ⊢
  have hP : (d₁.spliceLinkAndHost s h s θ (θ + f.roundTrip s h) d₂).linkPaused s h
      = splicePath θ (d₁.linkPaused s h) (d₂.linkPaused s h) := by
    simp [Draw.spliceLinkAndHost, Draw.spliceHost, Draw.spliceLink]
  have hO : (d₁.spliceLinkAndHost s h s θ (θ + f.roundTrip s h) d₂).outage s h
      = splicePath θ (d₁.outage s h) (d₂.outage s h) := by
    simp [Draw.spliceLinkAndHost, Draw.spliceHost, Draw.spliceLink]
  refine ⟨?_, ?_⟩
  · rw [hP, backlogM_splicePath_of_le le_rfl (hs₁.linkPaused_right s h)
      (hs₂.linkPaused_right s h)]
    exact h1.1
  · rw [hO, backlogM_splicePath_of_le le_rfl (hs₁.outage_right s h)
      (hs₂.outage_right s h)]
    exact h1.2

private theorem cellInc_hostPaused_zero_of_hostClear [DecidableEq H] {m : Told H R} {f : Member m}
    {r : Fin R} {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ_rtt : ℓ ≤ f.roundTrip m.sender (m.host r)) (j : ℕ)
    {d : Draw H R} (hd : d.Regular f) (hhc : d ∈ hostClearSet m f r ((j : ℝ) * ℓ))
    (hpos : 0 < f.hostPauseRate m.sender) :
    cellInc ℓ (d.hostPaused m.sender) j = 0 := by
  unfold hostClearSet at hhc
  rw [ite_eq_right hpos.ne'] at hhc
  have h1 : d.hostPaused m.sender ((j : ℝ) * ℓ) ≤ d.hostPaused m.sender (((j + 1 : ℕ) : ℝ) * ℓ) :=
    hd.hostPaused_monotone m.sender (by push_cast; linarith)
  have h2 : d.hostPaused m.sender (((j + 1 : ℕ) : ℝ) * ℓ)
      ≤ d.hostPaused m.sender ((j : ℝ) * ℓ + f.roundTrip m.sender (m.host r)) :=
    hd.hostPaused_monotone m.sender (by push_cast; linarith)
  unfold cellInc
  linarith [hhc.2]

private theorem firstHostJumpAfterRtt_splice [DecidableEq H] {m : Told H R} {f : Member m}
    {r : Fin R} {ℓ : ℝ} (hℓ : 0 < ℓ) (M : ℕ) (j : ℕ) (d₁ d₂ : Draw H R) :
    firstHostJumpAfterRtt m f ℓ M r
      (d₁.spliceLinkAndHost m.sender (m.host r) m.sender ((j : ℝ) * ℓ)
        ((j : ℝ) * ℓ + f.roundTrip m.sender (m.host r)) d₂) j
      = firstHostJumpAfterRtt m f ℓ M r d₂ j := by
  unfold firstHostJumpAfterRtt
  by_cases h0 : f.hostPauseRate m.sender = 0
  · simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte]
    congr 1; funext k
    have hH : (d₁.spliceLinkAndHost m.sender (m.host r) m.sender ((j : ℝ) * ℓ)
          ((j : ℝ) * ℓ + f.roundTrip m.sender (m.host r)) d₂).hostPaused m.sender
        = splicePath ((j : ℝ) * ℓ + f.roundTrip m.sender (m.host r))
            (d₁.hostPaused m.sender) (d₂.hostPaused m.sender) := by
      simp [Draw.spliceLinkAndHost, Draw.spliceHost, Draw.spliceLink]
    rw [hH, splicePath_sub_of_ge _ _ (by nlinarith [Nat.cast_nonneg (α := ℝ) (k - 1)])
      (by nlinarith [Nat.cast_nonneg (α := ℝ) k])]

theorem cell_spliced_linkPause_lower [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+) {u wM wD C_cap ℓ : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hwM : 0 ≤ wM) (hwD : 0 ≤ wD)
    {M : ℕ} (hM : 1 ≤ M) {r : Fin R} (hr : m.host r ≠ m.sender)
    (hℓ : 0 < ℓ) (hℓ_rtt : ℓ ≤ f.roundTrip m.sender (m.host r)) (j : ℕ)
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ} {N : Set (Draw H R)}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (hNm : MeasurableSet N) (hN0 : P (D ⁻¹' N) = 0)
    (hNok : ∀ (d : Draw H R) (hd : d.Regular f), d.Shaped f → d ∉ N →
      (∀ r' k, σ.plays (drawWorld m f hex d hd) lookahead r' k = playsSG S G d r' k)
        ∧ σ.WithinStep (drawWorld m f hex d hd) lookahead u) :
    ∫⁻ ω in D ⁻¹' (hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j),
        ENNReal.ofReal ℓ
          * (ENNReal.ofReal (f.linkPauseRate m.sender (m.host r) * Real.exp (-3 * slowRate m f r * ℓ))
            * ∫⁻ L, expTruncate (slowRate m f r)
                (eventStallCap m wM wD u C_cap (bufLinkAt G m f ℓ r j (D ω))
                  (Real.exp m.clockTolerance * ℓ))
                (min (L - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - 2 * ℓ))
              ∂(f.linkPauseLength m.sender (m.host r))) ∂P
      ≤ ∫⁻ ω, min (ENNReal.ofReal C_cap) (fireKindCostSG m f ℓ M r wM wD S G .linkPause (D ω) j) ∂P := by
  classical
  have _ := hD.prob
  set s := m.sender
  set h := m.host r
  set θ : Time := (j : ℝ) * ℓ
  set Rtt := f.roundTrip s h
  set off := Real.exp m.clockTolerance * ℓ
  have hθ : 0 ≤ θ := mul_nonneg (Nat.cast_nonneg j) hℓ.le
  have hθH : 0 ≤ θ + Rtt := add_nonneg hθ (f.roundTrip_pos s h).le
  let evP : Set (Draw H R) := {d | 0 < cellInc ℓ (d.linkPaused s h) j ∧ cellInc ℓ (d.outage s h) j = 0}
  have hevPm : MeasurableSet evP :=
    (measurableSet_lt measurable_const ((measurable_cellInc_path ℓ j).comp
        ((measurable_pi_apply h).comp ((measurable_pi_apply s).comp measurable_draw_linkPaused)))).inter
      ((measurableSet_singleton 0).preimage ((measurable_cellInc_path ℓ j).comp
        ((measurable_pi_apply h).comp ((measurable_pi_apply s).comp measurable_draw_outage))))
  let Z : Draw H R → ℕ := fun d =>
    min (firstLinkSlowJumpAfter m ℓ M r d j) (firstHostJumpAfterRtt m f ℓ M r d j)
  have hZm : Measurable Z :=
    (measurable_firstLinkSlowJumpAfter m ℓ M r j).min (measurable_firstHostJumpAfterRtt m f ℓ M r j)
  let low : Draw H R → Draw H R → ℝ≥0∞ := fun d₁ d₂ =>
    evP.indicator (fun d => eventStallCap m wM wD u C_cap (bufLinkAt G m f ℓ r j d₁) off
      (min (cellInc ℓ (d.linkPaused s h) j) (((Z d - 1 : ℕ) : ℝ) * ℓ - ℓ))) d₂
  have hlow_m : Measurable fun p : Draw H R × Draw H R => low p.1 p.2 := by
    have hset : MeasurableSet (Set.univ ×ˢ evP : Set (Draw H R × Draw H R)) :=
      MeasurableSet.univ.prod hevPm
    have hB : Measurable fun p : Draw H R × Draw H R => bufLinkAt G m f ℓ r j p.1 :=
      (measurable_bufLinkAt hGm m f ℓ r j).comp measurable_fst
    have hL : Measurable fun p : Draw H R × Draw H R =>
        min (cellInc ℓ (p.2.linkPaused s h) j) (((Z p.2 - 1 : ℕ) : ℝ) * ℓ - ℓ) :=
      (((measurable_cellInc_path ℓ j).comp ((measurable_pi_apply h).comp
          ((measurable_pi_apply s).comp measurable_draw_linkPaused))).comp measurable_snd).min
        ((((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
            ((hZm.comp measurable_snd).sub measurable_const)).mul
          measurable_const).sub measurable_const)
    have hval : Measurable fun p : Draw H R × Draw H R =>
        eventStallCap m wM wD u C_cap (bufLinkAt G m f ℓ r j p.1) off
          (min (cellInc ℓ (p.2.linkPaused s h) j) (((Z p.2 - 1 : ℕ) : ℝ) * ℓ - ℓ)) :=
      measurable_eventStallCap_comp m wM wD u C_cap off hB hL
    have hrew : (fun p : Draw H R × Draw H R => low p.1 p.2)
        = (Set.univ ×ˢ evP).indicator (fun p => eventStallCap m wM wD u C_cap
            (bufLinkAt G m f ℓ r j p.1) off
            (min (cellInc ℓ (p.2.linkPaused s h) j) (((Z p.2 - 1 : ℕ) : ℝ) * ℓ - ℓ))) := by
      funext ⟨d₁, d₂⟩; by_cases hc : d₂ ∈ evP <;> simp [low, hc]
    rw [hrew]; exact hval.indicator hset
  have hpath : ∀ d₁ d₂ : Draw H R,
      d₁.Regular f → d₂.Regular f → d₁.Shaped f → d₂.Shaped f →
      d₁ ∉ N → d₂ ∉ N → d₁.spliceLinkAndHost s h s θ (θ + Rtt) d₂ ∉ N →
      d₁ ∈ hostClearSet m f r θ ∩ readyLinkSet S m f ℓ r j →
      low d₁ d₂ ≤ min (ENNReal.ofReal C_cap) (fireKindCostSG m f ℓ M r wM wD S G .linkPause
        (d₁.spliceLinkAndHost s h s θ (θ + Rtt) d₂) j) := by
    intro d₁ d₂ hr₁ hr₂ hs₁ hs₂ hN₁ _ hNs ⟨hHC₁, hA₁⟩
    set d' := d₁.spliceLinkAndHost s h s θ (θ + Rtt) d₂
    have hd' : d'.Regular f := hr₁.spliceLinkAndHost hr₂ s h s θ (θ + Rtt)
    by_cases hc : d₂ ∈ evP
    · rw [show low d₁ d₂ = eventStallCap m wM wD u C_cap (bufLinkAt G m f ℓ r j d₁) off
          (min (cellInc ℓ (d₂.linkPaused s h) j) (((Z d₂ - 1 : ℕ) : ℝ) * ℓ - ℓ))
        from Set.indicator_of_mem hc _]
      have hP_eq : ∀ k, j ≤ k → cellInc ℓ (d'.linkPaused s h) k = cellInc ℓ (d₂.linkPaused s h) k :=
        fun k hk => by
          have : d'.linkPaused s h = splicePath θ (d₁.linkPaused s h) (d₂.linkPaused s h) := by
            simp [d', Draw.spliceLinkAndHost, Draw.spliceHost, Draw.spliceLink]
          rw [this]
          exact cellInc_splicePath_of_ge hℓ (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hℓ.le)
      have hO_eq : ∀ k, j ≤ k → cellInc ℓ (d'.outage s h) k = cellInc ℓ (d₂.outage s h) k :=
        fun k hk => by
          have : d'.outage s h = splicePath θ (d₁.outage s h) (d₂.outage s h) := by
            simp [d', Draw.spliceLinkAndHost, Draw.spliceHost, Draw.spliceLink]
          rw [this]
          exact cellInc_splicePath_of_ge hℓ (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hℓ.le)
      have hHC' : d' ∈ hostClearSet m f r θ := hostClearSet_splice_inv hs₁ hs₂ hHC₁
      have hfk : fireKindOf m f ℓ r d' j = some .linkPause := by
        unfold fireKindOf; dsimp only
        have hnotA : ¬ (0 < f.hostPauseRate s ∧ cellInc ℓ (d'.linkPaused s h) j = 0
            ∧ cellInc ℓ (d'.outage s h) j = 0 ∧ 0 < cellInc ℓ (d'.hostPaused s) j) := by
          rintro ⟨hpos, _, _, hHpos⟩
          linarith [cellInc_hostPaused_zero_of_hostClear hℓ hℓ_rtt j hd' hHC' hpos]
        rw [ite_eq_right hnotA, hP_eq j le_rfl, hO_eq j le_rfl]
        exact ite_eq_left ⟨hHC', hc.1, hc.2⟩
      have hZ_eq : Z d' = Z d₂ := by
        unfold Z
        congr 1
        · unfold firstLinkSlowJumpAfter
          congr 1; funext k
          rw [hP_eq (j + k) (Nat.le_add_right j k), hO_eq (j + k) (Nat.le_add_right j k)]
        · exact firstHostJumpAfterRtt_splice hℓ M j d₁ d₂
      set δ := d'.split s h * Rtt
      have hcut : fireCutTime m f ℓ r d' j = θ + δ := by unfold fireCutTime; rw [hfk]
      have hav : fireAvailLen m f ℓ M r d' j
          = min (cellInc ℓ (d₂.linkPaused s h) j) (((Z d₂ - 1 : ℕ) : ℝ) * ℓ - ℓ) := by
        unfold fireAvailLen; dsimp only; rw [hfk]; dsimp only; rw [hP_eq j le_rfl]
        exact congrArg (fun z => min _ (((z - 1 : ℕ) : ℝ) * ℓ - ℓ)) hZ_eq
      have hcap0 : d'.captureAt f (m.devBlockSize none - 1) < θ + ℓ := by
        have h1 := hA₁.1; rw [Draw.captureAtM_eq hr₁] at h1
        change d₁.captureAt f (m.devBlockSize none - 1) < θ + ℓ; push_cast at h1; linarith
      have hout0 : d'.outAt f r 0 < θ + δ := by
        have h1 := hA₁.2.1; rw [Draw.outAtM_eq hr₁] at h1; exact h1
      have hk1 : 1 ≤ linkCutSample m f ℓ r d₁ j := (outSampleFromM_bounds hr₁ r hout0).1
      have hδ_le : δ ≤ Rtt := by
        have := (hd'.split_mem s h).2; nlinarith [f.roundTrip_pos s h]
      have hprev : σ.plays (drawWorld m f hex d' hd') lookahead r (outSampleFromM m f d' r (θ + δ) - 1)
          = some (G r (linkCutSample m f ℓ r d₁ j - 1) d₁) := by
        have hk_lt : linkCutSample m f ℓ r d₁ j - 1 < outSampleFromM m f d₁ r (θ + δ) :=
          show linkCutSample m f ℓ r d₁ j - 1 < linkCutSample m f ℓ r d₁ j by omega
        have heq_spl := plays_eq_before_outSampleFromM_spliceLinkAndHost hex hr₁ hr₂
          (hs₁.jitterCount_monotone s h) σ lookahead (θ_L := θ) (θ_H := θ + Rtt) (T_cut := θ + δ)
          le_rfl (by linarith) hk_lt
        have heq1 := (hNok d₁ hr₁ hs₁ hN₁).1 r (linkCutSample m f ℓ r d₁ j - 1)
        have hS1 : d₁ ∈ S r (linkCutSample m f ℓ r d₁ j - 1) := hA₁.2.2
        change σ.plays (drawWorld m f hex d' hd') lookahead r (linkCutSample m f ℓ r d₁ j - 1) = _
        rw [heq_spl, heq1]; simp [playsSG, hS1]
      have hquiet : ∀ u' q a, θ + ℓ ≤ u' →
          (drawWorld m f hex d' hd').network.deliver s h u' q = some a →
          θ + cellInc ℓ (d'.linkPaused s h) j + δ ≤ a := by
        intro u' q a hu' ha
        exact quiet_of_linkPaused hex hd' hℓ j u' q a (by push_cast; linarith) ha
      have he_le : θ + δ + fireAvailLen m f ℓ M r d' j - 2 * Real.exp m.clockTolerance / m.rate
          ≤ θ + cellInc ℓ (d'.linkPaused s h) j + δ := by
        have h1 : fireAvailLen m f ℓ M r d' j ≤ cellInc ℓ (d'.linkPaused s h) j := by
          rw [hav, hP_eq j le_rfl]; exact min_le_left _ _
        have h2 : 0 < 2 * Real.exp m.clockTolerance / m.rate :=
          div_pos (mul_pos zero_lt_two (Real.exp_pos _)) m.rate_pos
        linarith
      have hoff : Real.exp m.clockTolerance * ℓ
            + (Real.exp m.clockTolerance - (1 - u) * Real.exp (-m.clockTolerance))
              * (θ + δ - (θ + δ)) ≤ off := by simp [off]
      have hst := eventStall_le_cellWindowCost hex hd' σ lookahead hframes hr hu0 hu1
        (hNok d' hd' (hs₁.spliceLinkAndHost hs₂ s h s hθ hθH) hNs).2 hwM hwD hℓ.le le_rfl
        hcap0 hout0 hquiet he_le hoff hprev
      dsimp only at hst
      have hbuf_eq : bufAtM m f d' r (outSampleFromM m f d' r (θ + δ) - 1)
          (G r (linkCutSample m f ℓ r d₁ j - 1) d₁) = bufLinkAt G m f ℓ r j d₁ := rfl
      rw [hbuf_eq, hav] at hst
      refine le_min (min_le_left _ _) ((min_le_right _ _).trans (hst.trans_eq ?_))
      unfold fireKindCostSG fireWindowCostSG
      rw [ite_eq_left hfk]
      have hplays_eq : σ.plays (drawWorld m f hex d' hd') lookahead r = playsSG S G d' r :=
        funext fun k => (hNok d' hd' (hs₁.spliceLinkAndHost hs₂ s h s hθ hθH) hNs).1 r k
      have hstart_eq : fireStartSample m f ℓ r d' j = outSampleFromM m f d' r (θ + δ) := by
        unfold fireStartSample; rw [hcut]
      have hend_eq : fireEndSample m f ℓ M r d' j
          = outSampleAfterM m f d' r (θ + δ + fireAvailLen m f ℓ M r d' j
              - 2 * Real.exp m.clockTolerance / m.rate) - 1 := rfl
      have hne_iff : (d'.outAt f r (outSampleFromM m f d' r (θ + δ))
            ≤ θ + δ + fireAvailLen m f ℓ M r d' j - 2 * Real.exp m.clockTolerance / m.rate)
          ↔ fireNonempty m f ℓ M r d' j := by
        unfold fireNonempty fireEndTime
        rw [hfk, hstart_eq, Draw.outAtM_eq hd']
        simp only [Option.isSome_some, true_and]
        exact ⟨fun hle => ⟨hk1, hle⟩, fun h => h.2⟩
      unfold cellWindowCost
      rw [hplays_eq, hstart_eq, hend_eq, ← hav]
      by_cases hne : d'.outAt f r (outSampleFromM m f d' r (θ + δ))
          ≤ θ + δ + fireAvailLen m f ℓ M r d' j - 2 * Real.exp m.clockTolerance / m.rate
      · rw [ite_eq_left hne, ite_eq_left (hne_iff.mp hne)]
      · rw [ite_eq_right hne, ite_eq_right (mt hne_iff.mpr hne)]
    · rw [show low d₁ d₂ = 0 from Set.indicator_of_notMem hc _]; exact zero_le
  have hspl := hD.spliceLinkAndHost_cell_lower (i₀ := s) (j₀ := h) (h₀ := s) hθ hθH
    (measurableSet_hostClearSet m f r θ)
    ((measurableSet_hostClearSet m f r θ).inter (measurableSet_readyLinkSet hSm m f ℓ r j))
    hNm Set.inter_subset_left (fun _ _ hs₁ hs₂ h1 => hostClearSet_splice_inv hs₁ hs₂ h1) hN0
    (measurable_const.min (measurable_fireKindCostSG m f ℓ M r wM wD hSm hGm .linkPause j))
    hlow_m hpath
  have hsub_all : ∫⁻ ω in D ⁻¹' hostClearSet m f r θ,
        min (ENNReal.ofReal C_cap) (fireKindCostSG m f ℓ M r wM wD S G .linkPause (D ω) j) ∂P
      ≤ ∫⁻ ω, min (ENNReal.ofReal C_cap) (fireKindCostSG m f ℓ M r wM wD S G .linkPause (D ω) j) ∂P :=
    setLIntegral_le_lintegral _ _
  refine (lintegral_mono fun ω => ?_).trans (hspl.trans hsub_all)
  exact hD.lintegral_linkPause_cell_ge hwM hwD hu1 hℓ hM r j (bufLinkAt_nonneg G m f ℓ r j (D ω))

theorem cell_spliced_outage_lower [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+) {u wM wD C_cap ℓ : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hwM : 0 ≤ wM) (hwD : 0 ≤ wD)
    {M : ℕ} (hM : 1 ≤ M) {r : Fin R} (hr : m.host r ≠ m.sender)
    (hℓ : 0 < ℓ) (hℓ_rtt : ℓ ≤ f.roundTrip m.sender (m.host r)) (j : ℕ)
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ} {N : Set (Draw H R)}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (hNm : MeasurableSet N) (hN0 : P (D ⁻¹' N) = 0)
    (hNok : ∀ (d : Draw H R) (hd : d.Regular f), d.Shaped f → d ∉ N →
      (∀ r' k, σ.plays (drawWorld m f hex d hd) lookahead r' k = playsSG S G d r' k)
        ∧ σ.WithinStep (drawWorld m f hex d hd) lookahead u) :
    ∫⁻ ω in D ⁻¹' (hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j),
        ENNReal.ofReal ℓ
          * (ENNReal.ofReal (f.outageRate m.sender (m.host r) * Real.exp (-3 * slowRate m f r * ℓ))
            * ∫⁻ L, expTruncate (slowRate m f r)
                (eventStallCap m wM wD u C_cap (bufLinkAt G m f ℓ r j (D ω))
                  (Real.exp m.clockTolerance * ℓ))
                (min (L - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - 2 * ℓ))
              ∂(f.outageLength m.sender (m.host r))) ∂P
      ≤ ∫⁻ ω, min (ENNReal.ofReal C_cap) (fireKindCostSG m f ℓ M r wM wD S G .outage (D ω) j) ∂P := by
  classical
  have _ := hD.prob
  obtain ⟨N_tame, hNtm, hNt0, hNtok⟩ := exists_measurableNull_outageTame m f r
  let N' : Set (Draw H R) := N ∪ N_tame
  have hN'm : MeasurableSet N' := hNm.union hNtm
  have hN'0 : P (D ⁻¹' N') = 0 := measure_union_null hN0 (hNt0 Ω P D hD)
  set s := m.sender
  set h := m.host r
  set θ : Time := (j : ℝ) * ℓ
  set Rtt := f.roundTrip s h
  set off := Real.exp m.clockTolerance * ℓ
  have hθ : 0 ≤ θ := mul_nonneg (Nat.cast_nonneg j) hℓ.le
  have hθH : 0 ≤ θ + Rtt := add_nonneg hθ (f.roundTrip_pos s h).le
  let evO : Set (Draw H R) := {d | cellInc ℓ (d.linkPaused s h) j = 0 ∧ 0 < cellInc ℓ (d.outage s h) j}
  have hevOm : MeasurableSet evO :=
    ((measurableSet_singleton 0).preimage ((measurable_cellInc_path ℓ j).comp
        ((measurable_pi_apply h).comp ((measurable_pi_apply s).comp measurable_draw_linkPaused)))).inter
      (measurableSet_lt measurable_const ((measurable_cellInc_path ℓ j).comp
        ((measurable_pi_apply h).comp ((measurable_pi_apply s).comp measurable_draw_outage))))
  let Z : Draw H R → ℕ := fun d =>
    min (firstLinkSlowJumpAfter m ℓ M r d j) (firstHostJumpAfterRtt m f ℓ M r d j)
  have hZm : Measurable Z :=
    (measurable_firstLinkSlowJumpAfter m ℓ M r j).min (measurable_firstHostJumpAfterRtt m f ℓ M r j)
  let low : Draw H R → Draw H R → ℝ≥0∞ := fun d₁ d₂ =>
    evO.indicator (fun d => eventStallCap m wM wD u C_cap (bufLinkAt G m f ℓ r j d₁) off
      (min (cellInc ℓ (d.outage s h) j) (((Z d - 1 : ℕ) : ℝ) * ℓ - ℓ))) d₂
  have hlow_m : Measurable fun p : Draw H R × Draw H R => low p.1 p.2 := by
    have hset : MeasurableSet (Set.univ ×ˢ evO : Set (Draw H R × Draw H R)) :=
      MeasurableSet.univ.prod hevOm
    have hB : Measurable fun p : Draw H R × Draw H R => bufLinkAt G m f ℓ r j p.1 :=
      (measurable_bufLinkAt hGm m f ℓ r j).comp measurable_fst
    have hL : Measurable fun p : Draw H R × Draw H R =>
        min (cellInc ℓ (p.2.outage s h) j) (((Z p.2 - 1 : ℕ) : ℝ) * ℓ - ℓ) :=
      (((measurable_cellInc_path ℓ j).comp ((measurable_pi_apply h).comp
          ((measurable_pi_apply s).comp measurable_draw_outage))).comp measurable_snd).min
        ((((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
            ((hZm.comp measurable_snd).sub measurable_const)).mul
          measurable_const).sub measurable_const)
    have hval : Measurable fun p : Draw H R × Draw H R =>
        eventStallCap m wM wD u C_cap (bufLinkAt G m f ℓ r j p.1) off
          (min (cellInc ℓ (p.2.outage s h) j) (((Z p.2 - 1 : ℕ) : ℝ) * ℓ - ℓ)) :=
      measurable_eventStallCap_comp m wM wD u C_cap off hB hL
    have hrew : (fun p : Draw H R × Draw H R => low p.1 p.2)
        = (Set.univ ×ˢ evO).indicator (fun p => eventStallCap m wM wD u C_cap
            (bufLinkAt G m f ℓ r j p.1) off
            (min (cellInc ℓ (p.2.outage s h) j) (((Z p.2 - 1 : ℕ) : ℝ) * ℓ - ℓ))) := by
      funext ⟨d₁, d₂⟩; by_cases hc : d₂ ∈ evO <;> simp [low, hc]
    rw [hrew]; exact hval.indicator hset
  have hpath : ∀ d₁ d₂ : Draw H R,
      d₁.Regular f → d₂.Regular f → d₁.Shaped f → d₂.Shaped f →
      d₁ ∉ N' → d₂ ∉ N' → d₁.spliceLinkAndHost s h s θ (θ + Rtt) d₂ ∉ N' →
      d₁ ∈ hostClearSet m f r θ ∩ readyLinkSet S m f ℓ r j →
      low d₁ d₂ ≤ min (ENNReal.ofReal C_cap) (fireKindCostSG m f ℓ M r wM wD S G .outage
        (d₁.spliceLinkAndHost s h s θ (θ + Rtt) d₂) j) := by
    intro d₁ d₂ hr₁ hr₂ hs₁ hs₂ hN₁' _ hNs' ⟨hHC₁, hA₁⟩
    have hN₁ : d₁ ∉ N := fun hm => hN₁' (Or.inl hm)
    have hNs : d₁.spliceLinkAndHost s h s θ (θ + Rtt) d₂ ∉ N := fun hm => hNs' (Or.inl hm)
    have hNts : d₁.spliceLinkAndHost s h s θ (θ + Rtt) d₂ ∉ N_tame := fun hm => hNs' (Or.inr hm)
    set d' := d₁.spliceLinkAndHost s h s θ (θ + Rtt) d₂
    have hd' : d'.Regular f := hr₁.spliceLinkAndHost hr₂ s h s θ (θ + Rtt)
    have hs' : d'.Shaped f := hs₁.spliceLinkAndHost hs₂ s h s hθ hθH
    have hout_tame : Tame (d'.outage s h) := hNtok d' hd' hs' hNts
    by_cases hc : d₂ ∈ evO
    · rw [show low d₁ d₂ = eventStallCap m wM wD u C_cap (bufLinkAt G m f ℓ r j d₁) off
          (min (cellInc ℓ (d₂.outage s h) j) (((Z d₂ - 1 : ℕ) : ℝ) * ℓ - ℓ))
        from Set.indicator_of_mem hc _]
      have hP_eq : ∀ k, j ≤ k → cellInc ℓ (d'.linkPaused s h) k = cellInc ℓ (d₂.linkPaused s h) k :=
        fun k hk => by
          have : d'.linkPaused s h = splicePath θ (d₁.linkPaused s h) (d₂.linkPaused s h) := by
            simp [d', Draw.spliceLinkAndHost, Draw.spliceHost, Draw.spliceLink]
          rw [this]
          exact cellInc_splicePath_of_ge hℓ (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hℓ.le)
      have hO_eq : ∀ k, j ≤ k → cellInc ℓ (d'.outage s h) k = cellInc ℓ (d₂.outage s h) k :=
        fun k hk => by
          have : d'.outage s h = splicePath θ (d₁.outage s h) (d₂.outage s h) := by
            simp [d', Draw.spliceLinkAndHost, Draw.spliceHost, Draw.spliceLink]
          rw [this]
          exact cellInc_splicePath_of_ge hℓ (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hℓ.le)
      have hHC' : d' ∈ hostClearSet m f r θ := hostClearSet_splice_inv hs₁ hs₂ hHC₁
      have hfk : fireKindOf m f ℓ r d' j = some .outage := by
        unfold fireKindOf; dsimp only
        have hnotA : ¬ (0 < f.hostPauseRate s ∧ cellInc ℓ (d'.linkPaused s h) j = 0
            ∧ cellInc ℓ (d'.outage s h) j = 0 ∧ 0 < cellInc ℓ (d'.hostPaused s) j) := by
          rintro ⟨hpos, _, _, hHpos⟩
          linarith [cellInc_hostPaused_zero_of_hostClear hℓ hℓ_rtt j hd' hHC' hpos]
        have hnotB : ¬ (d' ∈ hostClearSet m f r θ
            ∧ 0 < cellInc ℓ (d'.linkPaused s h) j ∧ cellInc ℓ (d'.outage s h) j = 0) := by
          rw [hP_eq j le_rfl]; rintro ⟨_, hPpos, _⟩; linarith [hc.1]
        rw [ite_eq_right hnotA, ite_eq_right hnotB, hP_eq j le_rfl, hO_eq j le_rfl]
        exact ite_eq_left ⟨hHC', hc.1, hc.2⟩
      have hZ_eq : Z d' = Z d₂ := by
        unfold Z
        congr 1
        · unfold firstLinkSlowJumpAfter
          congr 1; funext k
          rw [hP_eq (j + k) (Nat.le_add_right j k), hO_eq (j + k) (Nat.le_add_right j k)]
        · exact firstHostJumpAfterRtt_splice hℓ M j d₁ d₂
      set δ := d'.split s h * Rtt
      have hcut : fireCutTime m f ℓ r d' j = θ + δ := by unfold fireCutTime; rw [hfk]
      have hav : fireAvailLen m f ℓ M r d' j
          = min (cellInc ℓ (d₂.outage s h) j) (((Z d₂ - 1 : ℕ) : ℝ) * ℓ - ℓ) := by
        unfold fireAvailLen; dsimp only; rw [hfk]; dsimp only; rw [hO_eq j le_rfl]
        exact congrArg (fun z => min _ (((z - 1 : ℕ) : ℝ) * ℓ - ℓ)) hZ_eq
      have hcap0 : d'.captureAt f (m.devBlockSize none - 1) < θ + ℓ := by
        have h1 := hA₁.1; rw [Draw.captureAtM_eq hr₁] at h1
        change d₁.captureAt f (m.devBlockSize none - 1) < θ + ℓ; push_cast at h1; linarith
      have hout0 : d'.outAt f r 0 < θ + δ := by
        have h1 := hA₁.2.1; rw [Draw.outAtM_eq hr₁] at h1; exact h1
      have hk1 : 1 ≤ linkCutSample m f ℓ r d₁ j := (outSampleFromM_bounds hr₁ r hout0).1
      have hδ_le : δ ≤ Rtt := by
        have := (hd'.split_mem s h).2; nlinarith [f.roundTrip_pos s h]
      have hprev : σ.plays (drawWorld m f hex d' hd') lookahead r (outSampleFromM m f d' r (θ + δ) - 1)
          = some (G r (linkCutSample m f ℓ r d₁ j - 1) d₁) := by
        have hk_lt : linkCutSample m f ℓ r d₁ j - 1 < outSampleFromM m f d₁ r (θ + δ) :=
          show linkCutSample m f ℓ r d₁ j - 1 < linkCutSample m f ℓ r d₁ j by omega
        have heq_spl := plays_eq_before_outSampleFromM_spliceLinkAndHost hex hr₁ hr₂
          (hs₁.jitterCount_monotone s h) σ lookahead (θ_L := θ) (θ_H := θ + Rtt) (T_cut := θ + δ)
          le_rfl (by linarith) hk_lt
        have heq1 := (hNok d₁ hr₁ hs₁ hN₁).1 r (linkCutSample m f ℓ r d₁ j - 1)
        have hS1 : d₁ ∈ S r (linkCutSample m f ℓ r d₁ j - 1) := hA₁.2.2
        change σ.plays (drawWorld m f hex d' hd') lookahead r (linkCutSample m f ℓ r d₁ j - 1) = _
        rw [heq_spl, heq1]; simp [playsSG, hS1]
      have hquiet : ∀ u' q a, θ + ℓ ≤ u' →
          (drawWorld m f hex d' hd').network.deliver s h u' q = some a →
          θ + cellInc ℓ (d'.outage s h) j + δ ≤ a := by
        intro u' q a hu' ha
        exact quiet_of_outage hex hd' hs' hout_tame hℓ j u' q a (by push_cast; linarith) ha
      have he_le : θ + δ + fireAvailLen m f ℓ M r d' j - 2 * Real.exp m.clockTolerance / m.rate
          ≤ θ + cellInc ℓ (d'.outage s h) j + δ := by
        have h1 : fireAvailLen m f ℓ M r d' j ≤ cellInc ℓ (d'.outage s h) j := by
          rw [hav, hO_eq j le_rfl]; exact min_le_left _ _
        have h2 : 0 < 2 * Real.exp m.clockTolerance / m.rate :=
          div_pos (mul_pos zero_lt_two (Real.exp_pos _)) m.rate_pos
        linarith
      have hoff : Real.exp m.clockTolerance * ℓ
            + (Real.exp m.clockTolerance - (1 - u) * Real.exp (-m.clockTolerance))
              * (θ + δ - (θ + δ)) ≤ off := by simp [off]
      have hst := eventStall_le_cellWindowCost hex hd' σ lookahead hframes hr hu0 hu1
        (hNok d' hd' hs' hNs).2 hwM hwD hℓ.le le_rfl hcap0 hout0 hquiet he_le hoff hprev
      dsimp only at hst
      have hbuf_eq : bufAtM m f d' r (outSampleFromM m f d' r (θ + δ) - 1)
          (G r (linkCutSample m f ℓ r d₁ j - 1) d₁) = bufLinkAt G m f ℓ r j d₁ := rfl
      rw [hbuf_eq, hav] at hst
      refine le_min (min_le_left _ _) ((min_le_right _ _).trans (hst.trans_eq ?_))
      unfold fireKindCostSG fireWindowCostSG
      rw [ite_eq_left hfk]
      have hplays_eq : σ.plays (drawWorld m f hex d' hd') lookahead r = playsSG S G d' r :=
        funext fun k => (hNok d' hd' hs' hNs).1 r k
      have hstart_eq : fireStartSample m f ℓ r d' j = outSampleFromM m f d' r (θ + δ) := by
        unfold fireStartSample; rw [hcut]
      have hend_eq : fireEndSample m f ℓ M r d' j
          = outSampleAfterM m f d' r (θ + δ + fireAvailLen m f ℓ M r d' j
              - 2 * Real.exp m.clockTolerance / m.rate) - 1 := rfl
      have hne_iff : (d'.outAt f r (outSampleFromM m f d' r (θ + δ))
            ≤ θ + δ + fireAvailLen m f ℓ M r d' j - 2 * Real.exp m.clockTolerance / m.rate)
          ↔ fireNonempty m f ℓ M r d' j := by
        unfold fireNonempty fireEndTime
        rw [hfk, hstart_eq, Draw.outAtM_eq hd']
        simp only [Option.isSome_some, true_and]
        exact ⟨fun hle => ⟨hk1, hle⟩, fun h => h.2⟩
      unfold cellWindowCost
      rw [hplays_eq, hstart_eq, hend_eq, ← hav]
      by_cases hne : d'.outAt f r (outSampleFromM m f d' r (θ + δ))
          ≤ θ + δ + fireAvailLen m f ℓ M r d' j - 2 * Real.exp m.clockTolerance / m.rate
      · rw [ite_eq_left hne, ite_eq_left (hne_iff.mp hne)]
      · rw [ite_eq_right hne, ite_eq_right (mt hne_iff.mpr hne)]
    · rw [show low d₁ d₂ = 0 from Set.indicator_of_notMem hc _]; exact zero_le
  have hspl := hD.spliceLinkAndHost_cell_lower (i₀ := s) (j₀ := h) (h₀ := s) hθ hθH
    (measurableSet_hostClearSet m f r θ)
    ((measurableSet_hostClearSet m f r θ).inter (measurableSet_readyLinkSet hSm m f ℓ r j))
    hN'm Set.inter_subset_left (fun _ _ hs₁ hs₂ h1 => hostClearSet_splice_inv hs₁ hs₂ h1) hN'0
    (measurable_const.min (measurable_fireKindCostSG m f ℓ M r wM wD hSm hGm .outage j))
    hlow_m hpath
  have hsub_all : ∫⁻ ω in D ⁻¹' hostClearSet m f r θ,
        min (ENNReal.ofReal C_cap) (fireKindCostSG m f ℓ M r wM wD S G .outage (D ω) j) ∂P
      ≤ ∫⁻ ω, min (ENNReal.ofReal C_cap) (fireKindCostSG m f ℓ M r wM wD S G .outage (D ω) j) ∂P :=
    setLIntegral_le_lintegral _ _
  refine (lintegral_mono fun ω => ?_).trans (hspl.trans hsub_all)
  exact hD.lintegral_outage_cell_ge hwM hwD hu1 hℓ hM r j (bufLinkAt_nonneg G m f ℓ r j (D ω))

theorem cell_spliced_linkSlow_lower [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+) {u wM wD C_cap ℓ : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hwM : 0 ≤ wM) (hwD : 0 ≤ wD)
    {M : ℕ} (hM : 1 ≤ M) {r : Fin R} (hr : m.host r ≠ m.sender)
    (hℓ : 0 < ℓ) (hℓ_rtt : ℓ ≤ f.roundTrip m.sender (m.host r)) (j : ℕ)
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ} {N : Set (Draw H R)}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (hNm : MeasurableSet N) (hN0 : P (D ⁻¹' N) = 0)
    (hNok : ∀ (d : Draw H R) (hd : d.Regular f), d.Shaped f → d ∉ N →
      (∀ r' k, σ.plays (drawWorld m f hex d hd) lookahead r' k = playsSG S G d r' k)
        ∧ σ.WithinStep (drawWorld m f hex d hd) lookahead u) :
    ∫⁻ ω in D ⁻¹' (hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j),
        ENNReal.ofReal ℓ * linkSlowCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j (D ω)) ∂P
      ≤ (∫⁻ ω, min (ENNReal.ofReal C_cap) (fireKindCostSG m f ℓ M r wM wD S G .linkPause (D ω) j) ∂P)
        + ∫⁻ ω, min (ENNReal.ofReal C_cap) (fireKindCostSG m f ℓ M r wM wD S G .outage (D ω) j) ∂P := by
  have h1 := cell_spliced_linkPause_lower (C_cap := C_cap) hex hD σ lookahead hu0 hu1 hwM hwD hM hr hℓ hℓ_rtt j
    hframes hSm hGm hNm hN0 hNok
  have h2 := cell_spliced_outage_lower (C_cap := C_cap) hex hD σ lookahead hu0 hu1 hwM hwD hM hr hℓ hℓ_rtt j
    hframes hSm hGm hNm hN0 hNok
  have hm_link : AEMeasurable (fun ω => bufLinkAt G m f ℓ r j (D ω))
      (P.restrict (D ⁻¹' (hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j))) :=
    ((measurable_bufLinkAt hGm m f ℓ r j).comp_aemeasurable hD.aemeasurable).restrict
  have hterm_m : ∀ (rate : ℝ) (F : Measure ℝ),
      AEMeasurable (fun ω => ENNReal.ofReal ℓ * (ENNReal.ofReal (rate * Real.exp (-3 * slowRate m f r * ℓ))
        * ∫⁻ L, expTruncate (slowRate m f r)
            (eventStallCap m wM wD u C_cap (bufLinkAt G m f ℓ r j (D ω))
              (Real.exp m.clockTolerance * ℓ))
            (min (L - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - 2 * ℓ)) ∂F))
        (P.restrict (D ⁻¹' (hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j))) := by
    intro rate F
    have hanti : Antitone fun B : ℝ =>
        ∫⁻ L, expTruncate (slowRate m f r)
          (eventStallCap m wM wD u C_cap B (Real.exp m.clockTolerance * ℓ))
          (min (L - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - 2 * ℓ)) ∂F := by
      intro B₁ B₂ hB
      refine lintegral_mono fun L => ?_
      unfold expTruncate
      split_ifs
      · exact le_rfl
      · have hcap : ∀ t, eventStallCap m wM wD u C_cap B₂ (Real.exp m.clockTolerance * ℓ) t
            ≤ eventStallCap m wM wD u C_cap B₁ (Real.exp m.clockTolerance * ℓ) t := fun t => by
          unfold eventStallCap eventStall
          refine min_le_min le_rfl (ENNReal.ofReal_le_ofReal (stallSampleCost_mono hwM hwD hu1 ?_))
          unfold eventExcess
          have := mul_le_mul_of_nonneg_left hB (Real.exp_pos m.clockTolerance).le
          nlinarith [m.rate_pos]
        exact add_le_add (mul_le_mul_right (hcap _) _)
          (setLIntegral_mono' measurableSet_Ioo fun t _ => mul_le_mul_right (hcap t) _)
    exact (measurable_const.mul (measurable_const.mul hanti.measurable)).comp_aemeasurable hm_link
  have hrew : ∀ ω, ENNReal.ofReal ℓ
        * linkSlowCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j (D ω))
      = ENNReal.ofReal ℓ
          * (ENNReal.ofReal (f.linkPauseRate m.sender (m.host r) * Real.exp (-3 * slowRate m f r * ℓ))
            * ∫⁻ L, expTruncate (slowRate m f r)
                (eventStallCap m wM wD u C_cap (bufLinkAt G m f ℓ r j (D ω))
                  (Real.exp m.clockTolerance * ℓ))
                (min (L - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - 2 * ℓ))
              ∂(f.linkPauseLength m.sender (m.host r)))
        + ENNReal.ofReal ℓ
          * (ENNReal.ofReal (f.outageRate m.sender (m.host r) * Real.exp (-3 * slowRate m f r * ℓ))
            * ∫⁻ L, expTruncate (slowRate m f r)
                (eventStallCap m wM wD u C_cap (bufLinkAt G m f ℓ r j (D ω))
                  (Real.exp m.clockTolerance * ℓ))
                (min (L - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ - 2 * ℓ))
              ∂(f.outageLength m.sender (m.host r))) := fun ω => by
    unfold linkSlowCurveDisc
    rw [ite_eq_right hr, mul_add]
  simp_rw [hrew]
  rw [lintegral_add_left' (hterm_m _ _)]
  exact add_le_add h1 h2

/-! ## 3. Spliced cell lower bound for redrawn link jitter -/

theorem cell_spliced_jitter_lower [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+) {u wM wD C_cap ℓ : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hwM : 0 ≤ wM) (hwD : 0 ≤ wD)
    {M : ℕ} (hM : 1 ≤ M) {r : Fin R} (hr : m.host r ≠ m.sender)
    (hℓ : 0 < ℓ) (hℓ_rtt : ℓ ≤ f.roundTrip m.sender (m.host r)) (j : ℕ)
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ} {N : Set (Draw H R)}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (hNm : MeasurableSet N) (hN0 : P (D ⁻¹' N) = 0)
    (hNok : ∀ (d : Draw H R) (hd : d.Regular f), d.Shaped f → d ∉ N →
      (∀ r' k, σ.plays (drawWorld m f hex d hd) lookahead r' k = playsSG S G d r' k)
        ∧ σ.WithinStep (drawWorld m f hex d hd) lookahead u) :
    ∫⁻ ω in D ⁻¹' (hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
          ∩ readyLinkSet S m f ℓ r j),
        ENNReal.ofReal ℓ * jitterCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j (D ω)) ∂P
      ≤ ∫⁻ ω, min (ENNReal.ofReal C_cap) (fireKindCostSG m f ℓ M r wM wD S G .jitter (D ω) j) ∂P := by
  classical
  have _ := hD.prob
  set s := m.sender
  set h := m.host r
  set θ : Time := (j : ℝ) * ℓ
  set Rtt := f.roundTrip s h
  set off := Real.exp m.clockTolerance * ℓ
  have hθ : 0 ≤ θ := mul_nonneg (Nat.cast_nonneg j) hℓ.le
  have hθH : 0 ≤ θ + Rtt := add_nonneg hθ (f.roundTrip_pos s h).le
  let evJ : Set (Draw H R) := {d | cellInc ℓ (d.linkPaused s h) j = 0
    ∧ cellInc ℓ (d.outage s h) j = 0 ∧ cellInc ℓ (d.jitterCount s h) j = 1}
  have hevJm : MeasurableSet evJ :=
    ((measurableSet_singleton 0).preimage ((measurable_cellInc_path ℓ j).comp
        ((measurable_pi_apply h).comp ((measurable_pi_apply s).comp measurable_draw_linkPaused)))).inter
      (((measurableSet_singleton 0).preimage ((measurable_cellInc_path ℓ j).comp
          ((measurable_pi_apply h).comp ((measurable_pi_apply s).comp measurable_draw_outage)))).inter
        ((measurableSet_singleton 1).preimage ((measurable_cellInc_path ℓ j).comp
          ((measurable_pi_apply h).comp ((measurable_pi_apply s).comp measurable_draw_jitterCount)))))
  let Z : Draw H R → ℕ := fun d =>
    min (firstLinkAllJumpAfter m ℓ M r d j) (firstHostJumpAfterRtt m f ℓ M r d j)
  have hZm : Measurable Z :=
    (measurable_firstLinkAllJumpAfter m ℓ M r j).min (measurable_firstHostJumpAfterRtt m f ℓ M r j)
  let low : Draw H R → Draw H R → ℝ≥0∞ := fun d₁ d₂ =>
    evJ.indicator (fun d => eventStallCap m wM wD u C_cap (bufLinkAt G m f ℓ r j d₁) off
      (min (d.jitterLevel s h 1) (((Z d - 1 : ℕ) : ℝ) * ℓ - ℓ))) d₂
  have hlow_m : Measurable fun p : Draw H R × Draw H R => low p.1 p.2 := by
    have hset : MeasurableSet (Set.univ ×ˢ evJ : Set (Draw H R × Draw H R)) :=
      MeasurableSet.univ.prod hevJm
    have hB : Measurable fun p : Draw H R × Draw H R => bufLinkAt G m f ℓ r j p.1 :=
      (measurable_bufLinkAt hGm m f ℓ r j).comp measurable_fst
    have hL : Measurable fun p : Draw H R × Draw H R =>
        min (p.2.jitterLevel s h 1) (((Z p.2 - 1 : ℕ) : ℝ) * ℓ - ℓ) :=
      (((measurable_pi_apply (1 : ℤ)).comp ((measurable_pi_apply h).comp
          ((measurable_pi_apply s).comp measurable_draw_jitterLevel))).comp measurable_snd).min
        ((((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
            ((hZm.comp measurable_snd).sub measurable_const)).mul
          measurable_const).sub measurable_const)
    have hval : Measurable fun p : Draw H R × Draw H R =>
        eventStallCap m wM wD u C_cap (bufLinkAt G m f ℓ r j p.1) off
          (min (p.2.jitterLevel s h 1) (((Z p.2 - 1 : ℕ) : ℝ) * ℓ - ℓ)) :=
      measurable_eventStallCap_comp m wM wD u C_cap off hB hL
    have hrew : (fun p : Draw H R × Draw H R => low p.1 p.2)
        = (Set.univ ×ˢ evJ).indicator (fun p => eventStallCap m wM wD u C_cap
            (bufLinkAt G m f ℓ r j p.1) off
            (min (p.2.jitterLevel s h 1) (((Z p.2 - 1 : ℕ) : ℝ) * ℓ - ℓ))) := by
      funext ⟨d₁, d₂⟩; by_cases hc : d₂ ∈ evJ <;> simp [low, hc]
    rw [hrew]; exact hval.indicator hset
  have hpath : ∀ d₁ d₂ : Draw H R,
      d₁.Regular f → d₂.Regular f → d₁.Shaped f → d₂.Shaped f →
      d₁ ∉ N → d₂ ∉ N → d₁.spliceLinkAndHost s h s θ (θ + Rtt) d₂ ∉ N →
      d₁ ∈ hostClearSet m f r θ ∩ linkIdleSet m r θ ∩ readyLinkSet S m f ℓ r j →
      low d₁ d₂ ≤ min (ENNReal.ofReal C_cap) (fireKindCostSG m f ℓ M r wM wD S G .jitter
        (d₁.spliceLinkAndHost s h s θ (θ + Rtt) d₂) j) := by
    intro d₁ d₂ hr₁ hr₂ hs₁ hs₂ hN₁ _ hNs ⟨⟨hHC₁, hLI₁⟩, hA₁⟩
    set d' := d₁.spliceLinkAndHost s h s θ (θ + Rtt) d₂
    have hd' : d'.Regular f := hr₁.spliceLinkAndHost hr₂ s h s θ (θ + Rtt)
    have hs' : d'.Shaped f := hs₁.spliceLinkAndHost hs₂ s h s hθ hθH
    by_cases hc : d₂ ∈ evJ
    · rw [show low d₁ d₂ = eventStallCap m wM wD u C_cap (bufLinkAt G m f ℓ r j d₁) off
          (min (d₂.jitterLevel s h 1) (((Z d₂ - 1 : ℕ) : ℝ) * ℓ - ℓ))
        from Set.indicator_of_mem hc _]
      have hP_eq : ∀ k, j ≤ k → cellInc ℓ (d'.linkPaused s h) k = cellInc ℓ (d₂.linkPaused s h) k :=
        fun k hk => by
          have : d'.linkPaused s h = splicePath θ (d₁.linkPaused s h) (d₂.linkPaused s h) := by
            simp [d', Draw.spliceLinkAndHost, Draw.spliceHost, Draw.spliceLink]
          rw [this]
          exact cellInc_splicePath_of_ge hℓ (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hℓ.le)
      have hO_eq : ∀ k, j ≤ k → cellInc ℓ (d'.outage s h) k = cellInc ℓ (d₂.outage s h) k :=
        fun k hk => by
          have : d'.outage s h = splicePath θ (d₁.outage s h) (d₂.outage s h) := by
            simp [d', Draw.spliceLinkAndHost, Draw.spliceHost, Draw.spliceLink]
          rw [this]
          exact cellInc_splicePath_of_ge hℓ (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hℓ.le)
      have hJ_eq : ∀ k, j ≤ k → cellInc ℓ (d'.jitterCount s h) k = cellInc ℓ (d₂.jitterCount s h) k :=
        fun k hk => by
          have : d'.jitterCount s h = splicePath θ (d₁.jitterCount s h) (d₂.jitterCount s h) := by
            simp [d', Draw.spliceLinkAndHost, Draw.spliceHost, Draw.spliceLink]
          rw [this]
          exact cellInc_splicePath_of_ge hℓ (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hℓ.le)
      have hHC' : d' ∈ hostClearSet m f r θ := hostClearSet_splice_inv hs₁ hs₂ hHC₁
      have hLI' : d' ∈ linkIdleSet m r θ := linkIdleSet_splice_inv hs₁ hs₂ hLI₁
      have hfk : fireKindOf m f ℓ r d' j = some .jitter := by
        unfold fireKindOf; dsimp only
        have hnotA : ¬ (0 < f.hostPauseRate s ∧ cellInc ℓ (d'.linkPaused s h) j = 0
            ∧ cellInc ℓ (d'.outage s h) j = 0 ∧ 0 < cellInc ℓ (d'.hostPaused s) j) := by
          rintro ⟨hpos, _, _, hHpos⟩
          linarith [cellInc_hostPaused_zero_of_hostClear hℓ hℓ_rtt j hd' hHC' hpos]
        have hnotB : ¬ (d' ∈ hostClearSet m f r θ
            ∧ 0 < cellInc ℓ (d'.linkPaused s h) j ∧ cellInc ℓ (d'.outage s h) j = 0) := by
          rw [hP_eq j le_rfl]; rintro ⟨_, hPpos, _⟩; linarith [hc.1]
        have hnotC : ¬ (d' ∈ hostClearSet m f r θ
            ∧ cellInc ℓ (d'.linkPaused s h) j = 0 ∧ 0 < cellInc ℓ (d'.outage s h) j) := by
          rw [hO_eq j le_rfl]; rintro ⟨_, _, hOpos⟩; linarith [hc.2.1]
        rw [ite_eq_right hnotA, ite_eq_right hnotB, ite_eq_right hnotC,
          hP_eq j le_rfl, hO_eq j le_rfl, hJ_eq j le_rfl]
        exact ite_eq_left ⟨hHC', hLI', hc.1, hc.2.1, hc.2.2⟩
      have hZ_eq : Z d' = Z d₂ := by
        unfold Z
        congr 1
        · unfold firstLinkAllJumpAfter
          congr 1; funext k
          rw [hP_eq (j + k) (Nat.le_add_right j k), hO_eq (j + k) (Nat.le_add_right j k),
            hJ_eq (j + k) (Nat.le_add_right j k)]
        · exact firstHostJumpAfterRtt_splice hℓ M j d₁ d₂
      -- Compute `d'.jitterLevel s h ⌊d'.jitterCount s h ((j+1)*ℓ)⌋ = d₂.jitterLevel s h 1`!
      have hjc_val : d'.jitterCount s h (((j + 1 : ℕ) : ℝ) * ℓ) = d₁.jitterCount s h θ + 1 := by
        have h1 : d'.jitterCount s h = splicePath θ (d₁.jitterCount s h) (d₂.jitterCount s h) := by
          simp [d', Draw.spliceLinkAndHost, Draw.spliceHost, Draw.spliceLink]
        rw [h1, splicePath_of_ge _ _ (by push_cast; linarith)]
        have hinc : d₂.jitterCount s h (((j + 1 : ℕ) : ℝ) * ℓ) - d₂.jitterCount s h θ = 1 := hc.2.2
        linarith
      have hfloor_val : ⌊d'.jitterCount s h (((j + 1 : ℕ) : ℝ) * ℓ)⌋ = ⌊d₁.jitterCount s h θ⌋ + 1 := by
        rw [hjc_val, Int.floor_add_one]
      have hJL_eq : d'.jitterLevel s h ⌊d'.jitterCount s h (((j + 1 : ℕ) : ℝ) * ℓ)⌋
          = d₂.jitterLevel s h 1 := by
        rw [hfloor_val]
        simp only [d', Draw.spliceLinkAndHost, Draw.spliceHost, Draw.spliceLink, and_self, ite_true]
        rw [ite_eq_right (by omega : ¬ (⌊d₁.jitterCount s h θ⌋ + 1 ≤ ⌊d₁.jitterCount s h θ⌋))]
        congr 1; omega
      set δ := d'.split s h * Rtt
      have hcut : fireCutTime m f ℓ r d' j = θ + δ := by unfold fireCutTime; rw [hfk]
      have hav : fireAvailLen m f ℓ M r d' j
          = min (d₂.jitterLevel s h 1) (((Z d₂ - 1 : ℕ) : ℝ) * ℓ - ℓ) := by
        unfold fireAvailLen; dsimp only; rw [hfk]; dsimp only; rw [hJL_eq]
        exact congrArg (fun z => min _ (((z - 1 : ℕ) : ℝ) * ℓ - ℓ)) hZ_eq
      -- Show `d'.jitterCount s h` is constant from `t₀ = θ + ℓ` through `t_end = θ + (Z d' - 1) * ℓ`!
      set t₀ : Time := ((j + 1 : ℕ) : ℝ) * ℓ
      set t_end : Time := max t₀ (θ + ((Z d' - 1 : ℕ) : ℝ) * ℓ)
      have hconst : d'.jitterCount s h t_end = d'.jitterCount s h t₀ := by
        by_cases hle : θ + ((Z d' - 1 : ℕ) : ℝ) * ℓ ≤ t₀
        · rw [show t_end = t₀ from max_eq_left hle]
        · have hgt : t₀ < θ + ((Z d' - 1 : ℕ) : ℝ) * ℓ := not_le.mp hle
          rw [show t_end = θ + ((Z d' - 1 : ℕ) : ℝ) * ℓ from max_eq_right hgt.le]
          -- Induction on `n` for `1 ≤ n < Z d'`: `cellInc ℓ (d'.jitterCount s h) (j + n) = 0`.
          have hstep0 : ∀ n : ℕ, 1 ≤ n → n < Z d' →
              d'.jitterCount s h (((j + n + 1 : ℕ) : ℝ) * ℓ)
                = d'.jitterCount s h (((j + n : ℕ) : ℝ) * ℓ) := fun n hn1 hnz => by
            have hlt_la : n < firstLinkAllJumpAfter m ℓ M r d' j :=
              lt_of_lt_of_le hnz (min_le_left _ _)
            have hnot := not_of_lt_firstJumpOffset hn1 hlt_la
            have h0 : ¬ (0 < cellInc ℓ (d'.jitterCount s h) (j + n)) := fun hpos =>
              hnot (Or.inr (Or.inr hpos))
            have hmono := hs'.jitterCount_monotone s h (a := ((j + n : ℕ) : ℝ) * ℓ)
              (b := ((j + n + 1 : ℕ) : ℝ) * ℓ) (by push_cast; linarith)
            unfold cellInc at h0; linarith
          have hind : ∀ n : ℕ, 1 ≤ n → n < Z d' →
              d'.jitterCount s h (((j + n : ℕ) : ℝ) * ℓ) = d'.jitterCount s h t₀ := by
            intro n
            induction n with
            | zero => intro h1; omega
            | succ n ih =>
              intro _ hn
              rcases eq_or_ne n 0 with rfl | hne
              · simp [t₀]
              · have h1 : 1 ≤ n := Nat.pos_of_ne_zero hne
                have h2 := hstep0 n h1 (Nat.lt_of_succ_lt hn)
                have h3 := ih h1 (Nat.lt_of_succ_lt hn)
                have hidx : j + n + 1 = j + (n + 1) := by omega
                rw [← hidx, h2, h3]
          have hZ2 : 2 ≤ Z d' := by
            have hcast : t₀ = θ + ℓ := by unfold t₀ θ; push_cast; ring
            have : (1 : ℝ) < ((Z d' - 1 : ℕ) : ℝ) := by nlinarith
            have hlt1 : 1 < Z d' - 1 := by exact_mod_cast this
            omega
          have hgoal := hind (Z d' - 1) (by omega) (by omega)
          have hteq : ((j + (Z d' - 1) : ℕ) : ℝ) * ℓ = θ + ((Z d' - 1 : ℕ) : ℝ) * ℓ := by
            unfold θ; push_cast; ring
          rwa [hteq] at hgoal
      have hcap0 : d'.captureAt f (m.devBlockSize none - 1) < θ + ℓ := by
        have h1 := hA₁.1; rw [Draw.captureAtM_eq hr₁] at h1
        change d₁.captureAt f (m.devBlockSize none - 1) < θ + ℓ; push_cast at h1; linarith
      have hout0 : d'.outAt f r 0 < θ + δ := by
        have h1 := hA₁.2.1; rw [Draw.outAtM_eq hr₁] at h1; exact h1
      have hk1 : 1 ≤ linkCutSample m f ℓ r d₁ j := (outSampleFromM_bounds hr₁ r hout0).1
      have hδ_le : δ ≤ Rtt := by
        have := (hd'.split_mem s h).2; nlinarith [f.roundTrip_pos s h]
      have hprev : σ.plays (drawWorld m f hex d' hd') lookahead r (outSampleFromM m f d' r (θ + δ) - 1)
          = some (G r (linkCutSample m f ℓ r d₁ j - 1) d₁) := by
        have hk_lt : linkCutSample m f ℓ r d₁ j - 1 < outSampleFromM m f d₁ r (θ + δ) :=
          show linkCutSample m f ℓ r d₁ j - 1 < linkCutSample m f ℓ r d₁ j by omega
        have heq_spl := plays_eq_before_outSampleFromM_spliceLinkAndHost hex hr₁ hr₂
          (hs₁.jitterCount_monotone s h) σ lookahead (θ_L := θ) (θ_H := θ + Rtt) (T_cut := θ + δ)
          le_rfl (by linarith) hk_lt
        have heq1 := (hNok d₁ hr₁ hs₁ hN₁).1 r (linkCutSample m f ℓ r d₁ j - 1)
        have hS1 : d₁ ∈ S r (linkCutSample m f ℓ r d₁ j - 1) := hA₁.2.2
        change σ.plays (drawWorld m f hex d' hd') lookahead r (linkCutSample m f ℓ r d₁ j - 1) = _
        rw [heq_spl, heq1]; simp [playsSG, hS1]
      have hquiet : ∀ u' q a, θ + ℓ ≤ u' →
          (drawWorld m f hex d' hd').network.deliver s h u' q = some a →
          min (t₀ + d'.jitterLevel s h ⌊d'.jitterCount s h t₀⌋) t_end + δ ≤ a := by
        intro u' q a hu' ha
        have hu1' : t₀ ≤ u' := by unfold t₀ θ at *; push_cast; linarith
        exact quiet_of_jitter hex hd' hs' hconst u' q a hu1' ha
      have he_le : θ + δ + fireAvailLen m f ℓ M r d' j - 2 * Real.exp m.clockTolerance / m.rate
          ≤ min (t₀ + d'.jitterLevel s h ⌊d'.jitterCount s h t₀⌋) t_end + δ := by
        have ht0_eq : t₀ = θ + ℓ := by unfold t₀ θ; push_cast; ring
        have h1 : θ + fireAvailLen m f ℓ M r d' j ≤ t₀ + d'.jitterLevel s h ⌊d'.jitterCount s h t₀⌋ := by
          rw [hav, hJL_eq, ht0_eq]
          have := min_le_left (d₂.jitterLevel s h 1) (((Z d₂ - 1 : ℕ) : ℝ) * ℓ - ℓ)
          linarith
        have h2 : θ + fireAvailLen m f ℓ M r d' j ≤ t_end := by
          rw [hav, ← hZ_eq]
          have := min_le_right (d₂.jitterLevel s h 1) (((Z d' - 1 : ℕ) : ℝ) * ℓ - ℓ)
          have hmax : θ + ((Z d' - 1 : ℕ) : ℝ) * ℓ ≤ t_end := le_max_right _ _
          linarith
        have h3 : 0 < 2 * Real.exp m.clockTolerance / m.rate :=
          div_pos (mul_pos zero_lt_two (Real.exp_pos _)) m.rate_pos
        linarith [le_min h1 h2]
      have hoff : Real.exp m.clockTolerance * ℓ
            + (Real.exp m.clockTolerance - (1 - u) * Real.exp (-m.clockTolerance))
              * (θ + δ - (θ + δ)) ≤ off := by simp [off]
      have hst := eventStall_le_cellWindowCost hex hd' σ lookahead hframes hr hu0 hu1
        (hNok d' hd' hs' hNs).2 hwM hwD hℓ.le le_rfl hcap0 hout0 hquiet he_le hoff hprev
      dsimp only at hst
      have hbuf_eq : bufAtM m f d' r (outSampleFromM m f d' r (θ + δ) - 1)
          (G r (linkCutSample m f ℓ r d₁ j - 1) d₁) = bufLinkAt G m f ℓ r j d₁ := rfl
      rw [hbuf_eq, hav] at hst
      refine le_min (min_le_left _ _) ((min_le_right _ _).trans (hst.trans_eq ?_))
      unfold fireKindCostSG fireWindowCostSG
      rw [ite_eq_left hfk]
      have hplays_eq : σ.plays (drawWorld m f hex d' hd') lookahead r = playsSG S G d' r :=
        funext fun k => (hNok d' hd' hs' hNs).1 r k
      have hstart_eq : fireStartSample m f ℓ r d' j = outSampleFromM m f d' r (θ + δ) := by
        unfold fireStartSample; rw [hcut]
      have hend_eq : fireEndSample m f ℓ M r d' j
          = outSampleAfterM m f d' r (θ + δ + fireAvailLen m f ℓ M r d' j
              - 2 * Real.exp m.clockTolerance / m.rate) - 1 := rfl
      have hne_iff : (d'.outAt f r (outSampleFromM m f d' r (θ + δ))
            ≤ θ + δ + fireAvailLen m f ℓ M r d' j - 2 * Real.exp m.clockTolerance / m.rate)
          ↔ fireNonempty m f ℓ M r d' j := by
        unfold fireNonempty fireEndTime
        rw [hfk, hstart_eq, Draw.outAtM_eq hd']
        simp only [Option.isSome_some, true_and]
        exact ⟨fun hle => ⟨hk1, hle⟩, fun h => h.2⟩
      unfold cellWindowCost
      rw [hplays_eq, hstart_eq, hend_eq, ← hav]
      by_cases hne : d'.outAt f r (outSampleFromM m f d' r (θ + δ))
          ≤ θ + δ + fireAvailLen m f ℓ M r d' j - 2 * Real.exp m.clockTolerance / m.rate
      · rw [ite_eq_left hne, ite_eq_left (hne_iff.mp hne)]
      · rw [ite_eq_right hne, ite_eq_right (mt hne_iff.mpr hne)]
    · rw [show low d₁ d₂ = 0 from Set.indicator_of_notMem hc _]; exact zero_le
  have hI_m : MeasurableSet (hostClearSet m f r θ ∩ linkIdleSet m r θ) :=
    (measurableSet_hostClearSet m f r θ).inter (measurableSet_linkIdleSet m r θ)
  have hspl := hD.spliceLinkAndHost_cell_lower (i₀ := s) (j₀ := h) (h₀ := s) hθ hθH
    hI_m (hI_m.inter (measurableSet_readyLinkSet hSm m f ℓ r j)) hNm Set.inter_subset_left
    (fun _ _ hs₁ hs₂ ⟨h1, h2⟩ => ⟨hostClearSet_splice_inv hs₁ hs₂ h1, linkIdleSet_splice_inv hs₁ hs₂ h2⟩)
    hN0 (measurable_const.min (measurable_fireKindCostSG m f ℓ M r wM wD hSm hGm .jitter j)) hlow_m hpath
  have hsub_all : ∫⁻ ω in D ⁻¹' (hostClearSet m f r θ ∩ linkIdleSet m r θ),
        min (ENNReal.ofReal C_cap) (fireKindCostSG m f ℓ M r wM wD S G .jitter (D ω) j) ∂P
      ≤ ∫⁻ ω, min (ENNReal.ofReal C_cap) (fireKindCostSG m f ℓ M r wM wD S G .jitter (D ω) j) ∂P :=
    setLIntegral_le_lintegral _ _
  refine (lintegral_mono fun ω => ?_).trans (hspl.trans hsub_all)
  exact hD.lintegral_jitter_cell_ge hwM hwD hu1 hℓ hM hr j (bufLinkAt_nonneg G m f ℓ r j (D ω))

/-! ## 4. Combined per-cell spliced lower bound -/

theorem cell_spliced_all_lower [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+) {u wM wD C_cap ℓ : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hwM : 0 ≤ wM) (hwD : 0 ≤ wD)
    {M : ℕ} (hM : 1 ≤ M) {r : Fin R} (hr : m.host r ≠ m.sender)
    (hℓ : 0 < ℓ) (hℓ_rtt : ℓ ≤ f.roundTrip m.sender (m.host r)) (j : ℕ)
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ} {N : Set (Draw H R)}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (hNm : MeasurableSet N) (hN0 : P (D ⁻¹' N) = 0)
    (hNok : ∀ (d : Draw H R) (hd : d.Regular f), d.Shaped f → d ∉ N →
      (∀ r' k, σ.plays (drawWorld m f hex d hd) lookahead r' k = playsSG S G d r' k)
        ∧ σ.WithinStep (drawWorld m f hex d hd) lookahead u) :
    (∫⁻ ω in D ⁻¹' readyHostSet S m f ℓ r j,
        ENNReal.ofReal ℓ * hostCurveDisc m f wM wD u C_cap ℓ M r (bufHostAt G m f ℓ r j (D ω)) ∂P)
      + (∫⁻ ω in D ⁻¹' (hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j),
          ENNReal.ofReal ℓ * linkSlowCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j (D ω)) ∂P)
      + (∫⁻ ω in D ⁻¹' (hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
            ∩ readyLinkSet S m f ℓ r j),
          ENNReal.ofReal ℓ * jitterCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j (D ω)) ∂P)
      ≤ ∫⁻ ω, min (ENNReal.ofReal C_cap) (fireWindowCostSG m f ℓ M r wM wD S G (D ω) j) ∂P := by
  have hH := cell_spliced_host_lower (C_cap := C_cap) hex hD σ lookahead hu0 hu1 hwM hwD hℓ hM hr j
    hframes hSm hGm hNm hN0 hNok
  have hLS := cell_spliced_linkSlow_lower (C_cap := C_cap) hex hD σ lookahead hu0 hu1 hwM hwD hM hr hℓ hℓ_rtt j
    hframes hSm hGm hNm hN0 hNok
  have hJ := cell_spliced_jitter_lower (C_cap := C_cap) hex hD σ lookahead hu0 hu1 hwM hwD hM hr hℓ hℓ_rtt j
    hframes hSm hGm hNm hN0 hNok
  have hsum_eq : ∫⁻ ω, min (ENNReal.ofReal C_cap) (fireWindowCostSG m f ℓ M r wM wD S G (D ω) j) ∂P
      = (∫⁻ ω, min (ENNReal.ofReal C_cap) (fireKindCostSG m f ℓ M r wM wD S G .hostPause (D ω) j) ∂P)
        + ((∫⁻ ω, min (ENNReal.ofReal C_cap) (fireKindCostSG m f ℓ M r wM wD S G .linkPause (D ω) j) ∂P)
          + (∫⁻ ω, min (ENNReal.ofReal C_cap) (fireKindCostSG m f ℓ M r wM wD S G .outage (D ω) j) ∂P))
        + ∫⁻ ω, min (ENNReal.ofReal C_cap) (fireKindCostSG m f ℓ M r wM wD S G .jitter (D ω) j) ∂P := by
    have hm := hD.aemeasurable
    have hfk_m : ∀ fk, AEMeasurable (fun ω =>
        min (ENNReal.ofReal C_cap) (fireKindCostSG m f ℓ M r wM wD S G fk (D ω) j)) P :=
      fun fk => (measurable_const.min (measurable_fireKindCostSG m f ℓ M r wM wD hSm hGm fk j)).comp_aemeasurable hm
    have hpt : ∀ ω, min (ENNReal.ofReal C_cap) (fireWindowCostSG m f ℓ M r wM wD S G (D ω) j)
        = min (ENNReal.ofReal C_cap) (fireKindCostSG m f ℓ M r wM wD S G .hostPause (D ω) j)
          + (min (ENNReal.ofReal C_cap) (fireKindCostSG m f ℓ M r wM wD S G .linkPause (D ω) j)
            + min (ENNReal.ofReal C_cap) (fireKindCostSG m f ℓ M r wM wD S G .outage (D ω) j))
          + min (ENNReal.ofReal C_cap) (fireKindCostSG m f ℓ M r wM wD S G .jitter (D ω) j) := fun ω => by
      unfold fireKindCostSG
      cases hfk : fireKindOf m f ℓ r (D ω) j with
      | none =>
        have hfw0 : fireWindowCostSG m f ℓ M r wM wD S G (D ω) j = 0 := by
          unfold fireWindowCostSG cellWindowCost fireNonempty
          rw [hfk]; simp
        simp [hfw0]
      | some fk =>
        cases fk <;> simp
    simp_rw [hpt]
    have h123 : AEMeasurable (fun ω =>
          min (ENNReal.ofReal C_cap) (fireKindCostSG m f ℓ M r wM wD S G .hostPause (D ω) j)
            + (min (ENNReal.ofReal C_cap) (fireKindCostSG m f ℓ M r wM wD S G .linkPause (D ω) j)
              + min (ENNReal.ofReal C_cap) (fireKindCostSG m f ℓ M r wM wD S G .outage (D ω) j))) P :=
      (hfk_m .hostPause).add ((hfk_m .linkPause).add (hfk_m .outage))
    rw [lintegral_add_left' h123, lintegral_add_left' (hfk_m .hostPause),
      lintegral_add_left' (hfk_m .linkPause)]
  rw [hsum_eq]
  exact add_le_add (add_le_add hH hLS) hJ

end Unisono.Spec.StreamingWorld
