/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainWiredProb

/-!
# Wired ARQ Probabilistic Specifications & Non-Outage Budget Closure

Bundled probabilistic specs (`WiredArqSpecs`), per-tier tuning parameters (`WiredArqProbBudget`),
a.e. zero-storm verification (`ae_wiredPairClean`), and uniform `(outF.load + loss)`-factored
bounds on every non-outage clause of `WiredArqGood` (`measure_wiredArqTrig_inter_nonOut_le`).

* **Section 1 — A.e. `WiredPairClean`, `WiredArqSpecs`, and `wiredArqTrig` Primitives:**
  - `ae_backlog_zero_of_rate_zero`, `ae_wiredPairClean`.
  - Uniform `wiredArqTrig` intersection wrappers for `backlogM`, increments, `redrawnSupSet`
    (`txJitter`, `jitter`, `rxJitter`), and `CanSendSoon`.
* **Section 2 — Per-Clause Non-Outage Bounds (`WiredArqProbBudget`):**
  - Closed-form real-valued non-outage failure probability `wiredArqNonOutProb` covering all 10
    non-outage clauses of `WiredArqGood` (`can_trig`, `hp0_zero`, `lp0j_zero`, `hpj_zero`,
    `rev_lp_out`, `trig_ok`, `retx_b_ok`, `retx_mid_ok`, `rev_ok`, `prev_rev_ok` at `m' = 0` and
    geometric sum over `m' = n + 1`, and the non-outage clauses of `old_ok`).
  - Measurable bad event `wiredArqNonOutBad` and `measure_wiredArqTrig_inter_nonOut_le`. -/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — A.e. `WiredPairClean`, `WiredArqSpecs`, and `wiredArqTrig` Primitives -/

section WiredSpecsAndPrims

variable {H : Type} {R : ℕ}

/-- Any episode process with rate `0` has `GenerativeWorld.backlog (X ω) t = 0` for all `t`
almost surely. -/
theorem ae_backlog_zero_of_rate_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {X : Ω → Time → ℝ} (hX : EpisodeProcess 0 μ X P) :
    ∀ᵐ ω ∂P, ∀ t : Time, GenerativeWorld.backlog (X ω) t = 0 := by
  have _ := hX.prob
  have hk : ∀ k : ℤ, ∀ᵐ ω ∂P, X ω ((k : ℝ) + 1) = X ω (k : ℝ) := fun k => by
    have h0 : P {ω | 0 < X ω ((k : ℝ) + 1) - X ω (k : ℝ)} = 0 := by
      have hle := measure_increment_pos_le hX (k : ℝ) zero_le_one
      simp only [zero_mul, neg_zero, Real.exp_zero, sub_self, ENNReal.ofReal_zero] at hle
      exact le_antisymm hle bot_le
    have hae : ∀ᵐ ω ∂P, ¬ (0 < X ω ((k : ℝ) + 1) - X ω (k : ℝ)) := by
      rw [ae_iff]; simpa only [Classical.not_not] using h0
    filter_upwards [hae] with ω hnot
    have hge := hX.monotone ω (show (k : ℝ) ≤ (k : ℝ) + 1 by linarith)
    linarith
  filter_upwards [ae_all_iff.2 hk] with ω hconst t
  have hstep : ∀ (a : ℤ) (n : ℕ), X ω ((a + (n : ℤ) : ℤ) : ℝ) = X ω (a : ℝ) := fun a n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have heq : (((a + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)) = (((a + (n : ℤ) : ℤ) : ℝ)) + 1 := by
        push_cast; ring
      rw [heq, hconst (a + (n : ℤ)), ih]
  have hflat : ∀ s u : Time, s ≤ u → X ω u = X ω s := fun s u hsu => by
    set a : ℤ := ⌊s⌋
    set c : ℤ := ⌈u⌉
    have ha : (a : ℝ) ≤ s := Int.floor_le s
    have hc : u ≤ (c : ℝ) := Int.le_ceil u
    have hac : a ≤ c := by exact_mod_cast (by linarith : (a : ℝ) ≤ (c : ℝ))
    obtain ⟨n, hn⟩ := Int.exists_add_of_le hac
    have h_eq : X ω (c : ℝ) = X ω (a : ℝ) := by rw [hn]; exact hstep a n
    have h1 := hX.monotone ω ha
    have h2 := hX.monotone ω hsu
    have h3 := hX.monotone ω hc
    linarith
  have hbm : backlogM (X ω) t = 0 := by
    rw [backlogM_eq_iSup (hX.rightContinuous ω) t]
    have : Nonempty {q : ℚ // 0 ≤ q} := ⟨⟨0, le_rfl⟩⟩
    refine le_antisymm (ciSup_le fun q => ?_) ?_
    · have hq0 : (0 : ℝ) ≤ (q : ℚ) := by exact_mod_cast q.2
      rw [hflat (t - (q : ℚ)) t (by linarith)]; linarith
    · have hbdd : BddAbove (Set.range fun q : {q : ℚ // 0 ≤ q} =>
          X ω t - X ω (t - (q : ℚ)) - (q : ℚ)) :=
        ⟨0, by rintro _ ⟨q, rfl⟩; have hq0 : (0 : ℝ) ≤ (q : ℚ) := by exact_mod_cast q.2
               rw [hflat (t - (q : ℚ)) t (by linarith)]; linarith⟩
      have h0 := le_ciSup hbdd ⟨0, le_rfl⟩
      simpa using h0
  rwa [backlog_eq_backlogM (hX.monotone ω) (hX.rightContinuous ω)]

/-- Under `Prior m f P D` with zero storm couplings/jitter/loss rates on both `(m.sender, j)` and
`(j, m.sender)`, `WiredPairClean f j (D ω)` holds almost surely. -/
theorem ae_wiredPairClean [DecidableEq H] {m : Told H R} {f : Member m}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {j : H}
    (hscF : f.stormCoupling m.sender j = 0) (hccF : f.channelCoupling m.sender j = 0)
    (hsjfF : f.stormJitterFactor m.sender j = 0) (hcjfF : f.channelJitterFactor m.sender j = 0)
    (hsrF : f.stormLossRate m.sender j = 0)
    (hscR : f.stormCoupling j m.sender = 0) (hccR : f.channelCoupling j m.sender = 0)
    (hsjfR : f.stormJitterFactor j m.sender = 0) (hcjfR : f.channelJitterFactor j m.sender = 0)
    (hsrR : f.stormLossRate j m.sender = 0) :
    ∀ᵐ ω ∂P, WiredPairClean f j (D ω) := by
  have _ := hD.prob
  have hslF : ∀ᵐ ω ∂P, ∀ t, GenerativeWorld.backlog ((D ω).stormLoss m.sender j) t = 0 := by
    have hX := episodeProcess_of_isEpisodePath (f.stormLossRate_nonneg m.sender j)
      (hD.stormLoss_law m.sender j)
    rw [hsrF] at hX
    exact ae_backlog_zero_of_rate_zero hX
  have hslR : ∀ᵐ ω ∂P, ∀ t, GenerativeWorld.backlog ((D ω).stormLoss j m.sender) t = 0 := by
    have hX := episodeProcess_of_isEpisodePath (f.stormLossRate_nonneg j m.sender)
      (hD.stormLoss_law j m.sender)
    rw [hsrR] at hX
    exact ae_backlog_zero_of_rate_zero hX
  filter_upwards [hslF, hslR] with ω hF hR
  exact ⟨hscF, hccF, hsjfF, hcjfF, hF, hscR, hccR, hsjfR, hcjfR, hR,
    fun t => hD.txJitterLevel_nonneg ω m.sender _, fun t => hD.txJitterLevel_nonneg ω j _,
    fun t => hD.jitterLevel_nonneg ω m.sender j _, fun t => hD.jitterLevel_nonneg ω j m.sender _,
    fun q => hD.pktJitter_nonneg ω m.sender j q, fun q => hD.pktJitter_nonneg ω j m.sender q,
    fun t => hD.rxJitterLevel_nonneg ω m.sender _, fun t => hD.rxJitterLevel_nonneg ω j _⟩

/-- Bundled wired host/link episode, jitter, and device-tail specifications for a remote host `j`.
Shared cleanly across both 1-tier and 2-tier wired ARQ theorems. -/
structure WiredArqSpecs (m : Told H R) (f : Member m) (j : H) where
  hne : j ≠ m.sender
  hscF : f.stormCoupling m.sender j = 0
  hccF : f.channelCoupling m.sender j = 0
  hsjfF : f.stormJitterFactor m.sender j = 0
  hcjfF : f.channelJitterFactor m.sender j = 0
  hsrF : f.stormLossRate m.sender j = 0
  hscR : f.stormCoupling j m.sender = 0
  hccR : f.channelCoupling j m.sender = 0
  hsjfR : f.stormJitterFactor j m.sender = 0
  hcjfR : f.channelJitterFactor j m.sender = 0
  hsrR : f.stormLossRate j m.sender = 0
  epF : DelayEpisodeSpecs m f m.sender j
  outF : TwoPhaseEpisodes
  houtF : outF.Valid
  houtF_r : outF.rate = f.outageRate m.sender j
  houtF_l : outF.law = f.outageLength m.sender j
  lpR : TwoPhaseEpisodes
  hlpR : lpR.Valid
  hlpR_r : lpR.rate = f.linkPauseRate j m.sender
  hlpR_l : lpR.law = f.linkPauseLength j m.sender
  outR : TwoPhaseEpisodes
  houtR : outR.Valid
  houtR_r : outR.rate = f.outageRate j m.sender
  houtR_l : outR.law = f.outageLength j m.sender
  jbF : JitterTailBounds m f m.sender j
  jbR : JitterTailBounds m f j m.sender
  txR_exp : ExpTailSpec (f.txJitterLaw j)
  ownR_exp : ExpTailSpec (f.jitterLaw j m.sender)
  pktR_exp : ExpTailSpec (f.pktJitterLaw j m.sender)
  rx0_exp : ExpTailSpec (f.rxJitterLaw m.sender)
  θd : ℝ
  Md : ℝ
  hsubD : SubExpLaw (f.deviceJitterLaw none) θd Md
  E : ℝ → ℝ
  Ep : ℝ → ℝ
  hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z

section IndepHelpers

variable [Fintype H] [DecidableEq H]
  {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}

/-- Independence of any `clockDevParts`-measurable time `τ` from `hostPaused h`. -/
theorem indepFun_clockDev_hostPaused (hD : Prior m f P D) (h : H)
    {τ : Draw H R → Time} (hτ : Measurable τ)
    (hτ_cd : ∀ d, τ (keepDraw (clockDevParts H R) d) = τ d) :
    IndepFun (fun ω => τ (D ω)) (fun ω => (D ω).hostPaused h) P := by
  have hdis : Disjoint (clockDevParts H R) ({Part.hostPaused h} : Set (Part H R)) := by
    rw [Set.disjoint_singleton_right]; simp [clockDevParts]
  exact ((indepFun_keepDraw_of_disjoint hD hdis).comp hτ
    ((measurable_pi_apply h).comp measurable_draw_hostPaused)).congr
    (ae_of_all _ fun ω => hτ_cd (D ω))
    (ae_of_all _ fun ω => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])

/-- Independence of any `clockDevParts`-measurable time `τ` from `linkPaused i₀ j₀`. -/
theorem indepFun_clockDev_linkPaused (hD : Prior m f P D) (i₀ j₀ : H)
    {τ : Draw H R → Time} (hτ : Measurable τ)
    (hτ_cd : ∀ d, τ (keepDraw (clockDevParts H R) d) = τ d) :
    IndepFun (fun ω => τ (D ω)) (fun ω => (D ω).linkPaused i₀ j₀) P := by
  have hdis : Disjoint (clockDevParts H R) ({Part.linkPaused i₀ j₀} : Set (Part H R)) := by
    rw [Set.disjoint_singleton_right]; simp [clockDevParts]
  exact ((indepFun_keepDraw_of_disjoint hD hdis).comp hτ
    ((measurable_pi_apply j₀).comp ((measurable_pi_apply i₀).comp
      measurable_draw_linkPaused))).congr
    (ae_of_all _ fun ω => hτ_cd (D ω))
    (ae_of_all _ fun ω => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])

/-- Independence of any `clockDevParts`-measurable time `τ` from `outage i₀ j₀`. -/
theorem indepFun_clockDev_outage (hD : Prior m f P D) (i₀ j₀ : H)
    {τ : Draw H R → Time} (hτ : Measurable τ)
    (hτ_cd : ∀ d, τ (keepDraw (clockDevParts H R) d) = τ d) :
    IndepFun (fun ω => τ (D ω)) (fun ω => (D ω).outage i₀ j₀) P := by
  have hdis : Disjoint (clockDevParts H R) ({Part.outage i₀ j₀} : Set (Part H R)) := by
    rw [Set.disjoint_singleton_right]; simp [clockDevParts]
  exact ((indepFun_keepDraw_of_disjoint hD hdis).comp hτ
    ((measurable_pi_apply j₀).comp ((measurable_pi_apply i₀).comp
      measurable_draw_outage))).congr
    (ae_of_all _ fun ω => hτ_cd (D ω))
    (ae_of_all _ fun ω => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])

/-- Independence helpers for `txJitter`, `jitter`, and `rxJitter` against `clockDevParts`. -/
theorem indepFun_txJitter_parts (hD : Prior m f P D) (h : H)
    {τ : Draw H R → Time} (hτ : Measurable τ)
    (hτ_cd : ∀ d, τ (keepDraw (clockDevParts H R) d) = τ d) :
    IndepFun (fun ω => (D ω).txJitterCount h) (fun ω => (D ω).txJitterLevel h) P
      ∧ IndepFun (fun ω => τ (D ω))
          (fun ω => ((D ω).txJitterCount h, (D ω).txJitterLevel h)) P := by
  have hmc : Measurable fun d : Draw H R => d.txJitterCount h :=
    (measurable_pi_apply h).comp measurable_draw_txJitterCount
  have hml : Measurable fun d : Draw H R => d.txJitterLevel h :=
    (measurable_pi_apply h).comp measurable_draw_txJitterLevel
  refine ⟨?_, ?_⟩
  · exact ((indepFun_keepDraw_of_disjoint hD (S := {.txJitterCount h}) (T := {.txJitterLevel h})
      (Set.disjoint_singleton.2 (by simp))).comp hmc hml).congr
      (ae_of_all _ fun ω => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (ae_of_all _ fun ω => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
  · have hdis : Disjoint (clockDevParts H R) ({.txJitterCount h, .txJitterLevel h} : Set _) := by
      rw [Set.disjoint_left]; intro pt h1 h2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
      rcases h2 with rfl | rfl <;> simp [clockDevParts] at h1
    exact ((indepFun_keepDraw_of_disjoint hD hdis).comp hτ (hmc.prodMk hml)).congr
      (ae_of_all _ fun ω => hτ_cd (D ω))
      (ae_of_all _ fun ω => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])

theorem indepFun_ownJitter_parts (hD : Prior m f P D) (i₀ j₀ : H)
    {τ : Draw H R → Time} (hτ : Measurable τ)
    (hτ_cd : ∀ d, τ (keepDraw (clockDevParts H R) d) = τ d) :
    IndepFun (fun ω => (D ω).jitterCount i₀ j₀) (fun ω => (D ω).jitterLevel i₀ j₀) P
      ∧ IndepFun (fun ω => τ (D ω))
          (fun ω => ((D ω).jitterCount i₀ j₀, (D ω).jitterLevel i₀ j₀)) P := by
  have hmc : Measurable fun d : Draw H R => d.jitterCount i₀ j₀ :=
    (measurable_pi_apply j₀).comp ((measurable_pi_apply i₀).comp measurable_draw_jitterCount)
  have hml : Measurable fun d : Draw H R => d.jitterLevel i₀ j₀ :=
    (measurable_pi_apply j₀).comp ((measurable_pi_apply i₀).comp measurable_draw_jitterLevel)
  refine ⟨?_, ?_⟩
  · exact ((indepFun_keepDraw_of_disjoint hD (S := {.jitterCount i₀ j₀})
      (T := {.jitterLevel i₀ j₀}) (Set.disjoint_singleton.2 (by simp))).comp hmc hml).congr
      (ae_of_all _ fun ω => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (ae_of_all _ fun ω => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
  · have hdis : Disjoint (clockDevParts H R)
        ({.jitterCount i₀ j₀, .jitterLevel i₀ j₀} : Set _) := by
      rw [Set.disjoint_left]; intro pt h1 h2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
      rcases h2 with rfl | rfl <;> simp [clockDevParts] at h1
    exact ((indepFun_keepDraw_of_disjoint hD hdis).comp hτ (hmc.prodMk hml)).congr
      (ae_of_all _ fun ω => hτ_cd (D ω))
      (ae_of_all _ fun ω => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])

theorem indepFun_rxJitter_parts (hD : Prior m f P D) (h : H)
    {τ : Draw H R → Time} (hτ : Measurable τ)
    (hτ_cd : ∀ d, τ (keepDraw (clockDevParts H R) d) = τ d) :
    IndepFun (fun ω => (D ω).rxJitterCount h) (fun ω => (D ω).rxJitterLevel h) P
      ∧ IndepFun (fun ω => τ (D ω))
          (fun ω => ((D ω).rxJitterCount h, (D ω).rxJitterLevel h)) P := by
  have hmc : Measurable fun d : Draw H R => d.rxJitterCount h :=
    (measurable_pi_apply h).comp measurable_draw_rxJitterCount
  have hml : Measurable fun d : Draw H R => d.rxJitterLevel h :=
    (measurable_pi_apply h).comp measurable_draw_rxJitterLevel
  refine ⟨?_, ?_⟩
  · exact ((indepFun_keepDraw_of_disjoint hD (S := {.rxJitterCount h}) (T := {.rxJitterLevel h})
      (Set.disjoint_singleton.2 (by simp))).comp hmc hml).congr
      (ae_of_all _ fun ω => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (ae_of_all _ fun ω => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
  · have hdis : Disjoint (clockDevParts H R) ({.rxJitterCount h, .rxJitterLevel h} : Set _) := by
      rw [Set.disjoint_left]; intro pt h1 h2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
      rcases h2 with rfl | rfl <;> simp [clockDevParts] at h1
    exact ((indepFun_keepDraw_of_disjoint hD hdis).comp hτ (hmc.prodMk hml)).congr
      (ae_of_all _ fun ω => hτ_cd (D ω))
      (ae_of_all _ fun ω => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])

end IndepHelpers

section PrimHelpers

variable [Fintype H] [DecidableEq H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
  {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}

/-- Generic `wiredArqTrig` intersection bound for `a < backlogM (X (D ω)) (τ (D ω))` when `X` is an
episode path independent of `clockDevParts` and invariant under `maskDraw` and
`eraseOutage m.sender j`. -/
theorem measure_wiredArqTrig_inter_epBacklog_gt_le (hD : Prior m f P D) (p : ProtocolParams ℝ)
    (la : ℕ+) {j : H} (b : ℕ) (sp : WiredArqSpecs m f j)
    {e : TwoPhaseEpisodes} (hv : e.Valid) {E' : ℝ → ℝ}
    (hE' : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E' z) {X : Draw H R → Time → ℝ}
    (hXm : Measurable X) (hX : EpisodeProcess e.rate e.law (fun ω => X (D ω)) P)
    (hX_mask : ∀ c d, X (maskDraw c d) = X d)
    (hX_er : ∀ d, X (eraseOutage m.sender j d) = X d)
    {τ : Draw H R → Time} (hτ : Measurable τ)
    (hτ_cd : ∀ d, τ (keepDraw (clockDevParts H R) d) = τ d)
    (hind : IndepFun (fun ω => τ (D ω)) (fun ω => X (D ω)) P)
    {a : ℝ} (ha : 0 ≤ a) :
    P {ω | D ω ∈ wiredArqTrig f p la j b ∧ a < backlogM (X (D ω)) (τ (D ω))}
      ≤ (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
        * ENNReal.ofReal (e.longer E' a) := by
  have _ := hD.prob
  let E : Set (Draw H R) := {d | a < backlogM (X d) (τ d)}
  have hE_m : MaskInvariant E := by
    refine ⟨measurableSet_Ioi.preimage (measurable_backlogM_comp hXm hτ), fun c d => ?_⟩
    have hτm : τ (maskDraw c d) = τ d := by
      rw [← hτ_cd (maskDraw c d), keepDraw_maskDraw (fun _ _ h => h) (fun _ _ _ h => h), hτ_cd]
    simp only [E, Set.mem_ofPred_eq, hX_mask, hτm]
  have hE_er : ∀ d, eraseOutage m.sender j d ∈ E ↔ d ∈ E := fun d => by
    have hτe : τ (eraseOutage m.sender j d) = τ d := by
      rw [← hτ_cd (eraseOutage m.sender j d), keepDraw_clockDev_eraseOutage, hτ_cd]
    simp only [E, Set.mem_ofPred_eq, hX_er, hτe]
  refine (measure_wiredArqTrig_inter_inv_le hD p la j b sp.houtF sp.houtF_r
    sp.houtF_l hE_m hE_er).trans (mul_le_mul' le_rfl ?_)
  have hSm : MeasurableSet {q : Time × (Time → ℝ) | a < backlogM q.2 q.1} :=
    measurableSet_Ioi.preimage (measurable_backlogM_comp measurable_snd measurable_fst)
  exact measure_mem_le_of_indepFun (hτ.comp_aemeasurable hD.aemeasurable)
    (hXm.comp_aemeasurable hD.aemeasurable) hind hSm fun t => hv.measure_gt_le hE' hX t ha

/-- Same as `measure_wiredArqTrig_inter_epBacklog_gt_le` for `0 < backlogM (X (D ω)) (τ (D ω))`
using `e.load` instead of `e.longer`. -/
theorem measure_wiredArqTrig_inter_epBacklog_pos_le (hD : Prior m f P D) (p : ProtocolParams ℝ)
    (la : ℕ+) {j : H} (b : ℕ) (sp : WiredArqSpecs m f j)
    {e : TwoPhaseEpisodes} (hv : e.Valid) {X : Draw H R → Time → ℝ}
    (hXm : Measurable X) (hX : EpisodeProcess e.rate e.law (fun ω => X (D ω)) P)
    (hX_mask : ∀ c d, X (maskDraw c d) = X d)
    (hX_er : ∀ d, X (eraseOutage m.sender j d) = X d)
    {τ : Draw H R → Time} (hτ : Measurable τ)
    (hτ_cd : ∀ d, τ (keepDraw (clockDevParts H R) d) = τ d)
    (hind : IndepFun (fun ω => τ (D ω)) (fun ω => X (D ω)) P) :
    P {ω | D ω ∈ wiredArqTrig f p la j b ∧ 0 < backlogM (X (D ω)) (τ (D ω))}
      ≤ (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
        * ENNReal.ofReal e.load := by
  have _ := hD.prob
  let E : Set (Draw H R) := {d | 0 < backlogM (X d) (τ d)}
  have hE_m : MaskInvariant E := by
    refine ⟨measurableSet_Ioi.preimage (measurable_backlogM_comp hXm hτ), fun c d => ?_⟩
    have hτm : τ (maskDraw c d) = τ d := by
      rw [← hτ_cd (maskDraw c d), keepDraw_maskDraw (fun _ _ h => h) (fun _ _ _ h => h), hτ_cd]
    simp only [E, Set.mem_ofPred_eq, hX_mask, hτm]
  have hE_er : ∀ d, eraseOutage m.sender j d ∈ E ↔ d ∈ E := fun d => by
    have hτe : τ (eraseOutage m.sender j d) = τ d := by
      rw [← hτ_cd (eraseOutage m.sender j d), keepDraw_clockDev_eraseOutage, hτ_cd]
    simp only [E, Set.mem_ofPred_eq, hX_er, hτe]
  refine (measure_wiredArqTrig_inter_inv_le hD p la j b sp.houtF sp.houtF_r
    sp.houtF_l hE_m hE_er).trans (mul_le_mul' le_rfl ?_)
  have hSm : MeasurableSet {q : Time × (Time → ℝ) | 0 < backlogM q.2 q.1} :=
    measurableSet_Ioi.preimage (measurable_backlogM_comp measurable_snd measurable_fst)
  exact measure_mem_le_of_indepFun (hτ.comp_aemeasurable hD.aemeasurable)
    (hXm.comp_aemeasurable hD.aemeasurable) hind hSm fun t => hv.measure_pos_le hX t

/-- Generic `wiredArqTrig` intersection bound for a positive increment
`0 < valueAfter (X (D ω)) (τ (D ω) + W) - valueAfter (X (D ω)) (τ (D ω))` (`≤ e.rate * W`). -/
theorem measure_wiredArqTrig_inter_epInc_pos_le (hD : Prior m f P D) (p : ProtocolParams ℝ)
    (la : ℕ+) {j : H} (b : ℕ) (sp : WiredArqSpecs m f j)
    {e : TwoPhaseEpisodes} (_hv : e.Valid) {X : Draw H R → Time → ℝ}
    (hXm : Measurable X) (hX : EpisodeProcess e.rate e.law (fun ω => X (D ω)) P)
    (hX_mask : ∀ c d, X (maskDraw c d) = X d)
    (hX_er : ∀ d, X (eraseOutage m.sender j d) = X d)
    {τ : Draw H R → Time} (hτ : Measurable τ)
    (hτ_cd : ∀ d, τ (keepDraw (clockDevParts H R) d) = τ d)
    (hind : IndepFun (fun ω => τ (D ω)) (fun ω => X (D ω)) P)
    {W : ℝ} (hW : 0 ≤ W) :
    P {ω | D ω ∈ wiredArqTrig f p la j b
        ∧ 0 < valueAfter (X (D ω)) (τ (D ω) + W) - valueAfter (X (D ω)) (τ (D ω))}
      ≤ (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
        * ENNReal.ofReal (e.rate * W) := by
  have _ := hD.prob
  let E : Set (Draw H R) := {d | 0 < valueAfter (X d) (τ d + W) - valueAfter (X d) (τ d)}
  have hE_m : MaskInvariant E := by
    refine ⟨measurableSet_Ioi.preimage ((measurable_valueAfter_comp hXm (hτ.add_const W)).sub
      (measurable_valueAfter_comp hXm hτ)), fun c d => ?_⟩
    have hτm : τ (maskDraw c d) = τ d := by
      rw [← hτ_cd (maskDraw c d), keepDraw_maskDraw (fun _ _ h => h) (fun _ _ _ h => h), hτ_cd]
    simp only [E, Set.mem_ofPred_eq, hX_mask, hτm]
  have hE_er : ∀ d, eraseOutage m.sender j d ∈ E ↔ d ∈ E := fun d => by
    have hτe : τ (eraseOutage m.sender j d) = τ d := by
      rw [← hτ_cd (eraseOutage m.sender j d), keepDraw_clockDev_eraseOutage, hτ_cd]
    simp only [E, Set.mem_ofPred_eq, hX_er, hτe]
  refine (measure_wiredArqTrig_inter_inv_le hD p la j b sp.houtF sp.houtF_r
    sp.houtF_l hE_m hE_er).trans (mul_le_mul' le_rfl ?_)
  have hSm : MeasurableSet {q : Time × (Time → ℝ) |
      0 < valueAfter q.2 (q.1 + W) - valueAfter q.2 q.1} :=
    measurableSet_Ioi.preimage ((measurable_valueAfter_comp measurable_snd
      (measurable_fst.add_const W)).sub (measurable_valueAfter_comp measurable_snd measurable_fst))
  refine measure_mem_le_of_indepFun (hτ.comp_aemeasurable hD.aemeasurable)
    (hXm.comp_aemeasurable hD.aemeasurable) hind hSm fun t => ?_
  have hEq : {ω | (t, X (D ω)) ∈ {q : Time × (Time → ℝ) |
        0 < valueAfter q.2 (q.1 + W) - valueAfter q.2 q.1}}
      = {ω | 0 < X (D ω) (t + W) - X (D ω) t} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    rw [valueAfter_eq (hX.rightContinuous ω _), valueAfter_eq (hX.rightContinuous ω _)]
  change P {ω | (t, X (D ω)) ∈ {q : Time × (Time → ℝ) |
      0 < valueAfter q.2 (q.1 + W) - valueAfter q.2 q.1}} ≤ _
  rw [hEq]
  refine (measure_increment_pos_le hX t hW).trans (ENNReal.ofReal_le_ofReal ?_)
  linarith [Real.add_one_le_exp (-(e.rate * W))]

/-- Generic `wiredArqTrig` intersection bound for an episode increment exceeding `a ≥ 0`,
using the exact `exp (-·)` / `Real.exp` version of `epIncTail` (for geometric series summation). -/
theorem measure_wiredArqTrig_inter_epInc_gt_exact_le (hD : Prior m f P D) (p : ProtocolParams ℝ)
    (la : ℕ+) {j : H} (b : ℕ) (sp : WiredArqSpecs m f j)
    {e : TwoPhaseEpisodes} (hv : e.Valid) {X : Draw H R → Time → ℝ}
    (hXm : Measurable X) (hX : EpisodeProcess e.rate e.law (fun ω => X (D ω)) P)
    (hX_mask : ∀ c d, X (maskDraw c d) = X d)
    (hX_er : ∀ d, X (eraseOutage m.sender j d) = X d)
    {τ : Draw H R → Time} (hτ : Measurable τ)
    (hτ_cd : ∀ d, τ (keepDraw (clockDevParts H R) d) = τ d)
    (hind : IndepFun (fun ω => τ (D ω)) (fun ω => X (D ω)) P)
    {W a : ℝ} (hW : 0 ≤ W) (ha : 0 ≤ a) :
    P {ω | D ω ∈ wiredArqTrig f p la j b
        ∧ a < valueAfter (X (D ω)) (τ (D ω) + W) - valueAfter (X (D ω)) (τ (D ω))}
      ≤ (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
        * ENNReal.ofReal (epIncTail e (fun z => Real.exp (-z)) Real.exp W a) := by
  have _ := hD.prob
  let E : Set (Draw H R) := {d | a < valueAfter (X d) (τ d + W) - valueAfter (X d) (τ d)}
  have hE_m : MaskInvariant E := by
    refine ⟨measurableSet_Ioi.preimage ((measurable_valueAfter_comp hXm (hτ.add_const W)).sub
      (measurable_valueAfter_comp hXm hτ)), fun c d => ?_⟩
    have hτm : τ (maskDraw c d) = τ d := by
      rw [← hτ_cd (maskDraw c d), keepDraw_maskDraw (fun _ _ h => h) (fun _ _ _ h => h), hτ_cd]
    simp only [E, Set.mem_ofPred_eq, hX_mask, hτm]
  have hE_er : ∀ d, eraseOutage m.sender j d ∈ E ↔ d ∈ E := fun d => by
    have hτe : τ (eraseOutage m.sender j d) = τ d := by
      rw [← hτ_cd (eraseOutage m.sender j d), keepDraw_clockDev_eraseOutage, hτ_cd]
    simp only [E, Set.mem_ofPred_eq, hX_er, hτe]
  refine (measure_wiredArqTrig_inter_inv_le hD p la j b sp.houtF sp.houtF_r
    sp.houtF_l hE_m hE_er).trans (mul_le_mul' le_rfl ?_)
  have hSm : MeasurableSet {q : Time × (Time → ℝ) |
      a < valueAfter q.2 (q.1 + W) - valueAfter q.2 q.1} :=
    measurableSet_Ioi.preimage ((measurable_valueAfter_comp measurable_snd
      (measurable_fst.add_const W)).sub (measurable_valueAfter_comp measurable_snd measurable_fst))
  refine measure_mem_le_of_indepFun (hτ.comp_aemeasurable hD.aemeasurable)
    (hXm.comp_aemeasurable hD.aemeasurable) hind hSm fun t => ?_
  have hEq : {ω | (t, X (D ω)) ∈ {q : Time × (Time → ℝ) |
        a < valueAfter q.2 (q.1 + W) - valueAfter q.2 q.1}}
      = {ω | a < X (D ω) (t + W) - X (D ω) t} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    rw [valueAfter_eq (hX.rightContinuous ω _), valueAfter_eq (hX.rightContinuous ω _)]
  change P {ω | (t, X (D ω)) ∈ {q : Time × (Time → ℝ) |
      a < valueAfter q.2 (q.1 + W) - valueAfter q.2 q.1}} ≤ _
  rw [hEq]
  exact measure_epInc_gt_le hv (fun _ _ => le_rfl) hX t hW ha le_rfl

/-- Generic `wiredArqTrig` intersection bound for a `redrawnSupSet` event over `[τ d, τ d + W]`. -/
theorem measure_wiredArqTrig_inter_redrawnSup_le (hD : Prior m f P D) (p : ProtocolParams ℝ)
    (la : ℕ+) {j : H} (b : ℕ) (sp : WiredArqSpecs m f j)
    {rate : ℝ} (hrate : 0 ≤ rate) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {C : Draw H R → Time → ℝ} {L : Draw H R → ℤ → ℝ}
    (hCm : Measurable C) (hLm : Measurable L)
    (hC : EpisodeProcess rate (Measure.dirac (1 : ℝ)) (fun ω => C (D ω)) P)
    (hL : HasLaw (fun ω => L (D ω)) (Measure.infinitePi fun _ : ℤ => μ) P)
    (hindCL : IndepFun (fun ω => C (D ω)) (fun ω => L (D ω)) P)
    (hC_mask : ∀ c d, C (maskDraw c d) = C d) (hL_mask : ∀ c d, L (maskDraw c d) = L d)
    (hC_er : ∀ d, C (eraseOutage m.sender j d) = C d)
    (hL_er : ∀ d, L (eraseOutage m.sender j d) = L d)
    {τ : Draw H R → Time} (hτ : Measurable τ)
    (hτ_cd : ∀ d, τ (keepDraw (clockDevParts H R) d) = τ d)
    (hindτ : IndepFun (fun ω => τ (D ω)) (fun ω => (C (D ω), L (D ω))) P)
    {W B tail : ℝ} (hW : 0 ≤ W) (htail : μ (Set.Ioi B) ≤ ENNReal.ofReal tail) :
    P {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ redrawnSupSet C L τ W B}
      ≤ (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
        * ENNReal.ofReal ((1 + rate * W) * tail) := by
  have _ := hD.prob
  let E : Set (Draw H R) := redrawnSupSet C L τ W B
  have hE_m : MaskInvariant E := by
    refine ⟨measurableSet_redrawnSupSet hCm hLm hτ W B, fun c d => ?_⟩
    have hτm : τ (maskDraw c d) = τ d := by
      rw [← hτ_cd (maskDraw c d), keepDraw_maskDraw (fun _ _ h => h) (fun _ _ _ h => h), hτ_cd]
    simp only [E, redrawnSupSet, Set.mem_ofPred_eq, hC_mask, hL_mask, hτm]
  have hE_er : ∀ d, eraseOutage m.sender j d ∈ E ↔ d ∈ E := fun d => by
    have hτe : τ (eraseOutage m.sender j d) = τ d := by
      rw [← hτ_cd (eraseOutage m.sender j d), keepDraw_clockDev_eraseOutage, hτ_cd]
    simp only [E, redrawnSupSet, Set.mem_ofPred_eq, hC_er, hL_er, hτe]
  refine (measure_wiredArqTrig_inter_inv_le hD p la j b sp.houtF sp.houtF_r
    sp.houtF_l hE_m hE_er).trans (mul_le_mul' le_rfl ?_)
  have hsub : {ω | D ω ∈ E}
      ⊆ {ω | ∃ t ∈ Set.Icc ((τ ∘ D) ω) ((τ ∘ D) ω + W), B < redrawn (C (D ω)) (L (D ω)) t} := by
    intro ω hω
    exact (mem_redrawnSupSet_iff hW (hC.monotone ω) (hC.rightContinuous ω)).1 hω
  refine (measure_mono hsub).trans ?_
  have hsup := measure_redrawn_sup_gt_le hW hC (hCm.comp_aemeasurable hD.aemeasurable) hL hindCL
    (hτ.comp_aemeasurable hD.aemeasurable) hindτ B
  refine hsup.trans ?_
  have h1r : 0 ≤ 1 + rate * W := add_nonneg zero_le_one (mul_nonneg hrate hW)
  rw [ENNReal.ofReal_mul h1r, ENNReal.ofReal_add zero_le_one (mul_nonneg hrate hW),
    ENNReal.ofReal_one]
  exact mul_le_mul' le_rfl htail

/-- Measurable `CanSendSoon` sufficient-condition failure event at block `s`: either `readyAtM`
exceeds `captureAtM + τ`, or `hostPaused m.sender` backlog + increment on `[cap, cap + τ]` exceeds
`Bp`. -/
def canSendSoonBad (f : Member m) (τ Bp : ℝ) (s : ℕ) : Set (Draw H R) :=
  let cap : Draw H R → Time := fun d => d.captureAtM f ((s + 1) * m.devBlockSize none - 1)
  {d | cap d + τ < readyAtM f s d}
    ∪ {d | Bp < backlogM (d.hostPaused m.sender) (cap d)
        + (valueAfter (d.hostPaused m.sender) (cap d + τ)
          - valueAfter (d.hostPaused m.sender) (cap d))}

omit [Fintype H] [MeasurableSpace H] [DiscreteMeasurableSpace H] in
theorem canSendSoonBad_inv (j : H) (τ Bp : ℝ) (s : ℕ) :
    MaskInvariant (canSendSoonBad f τ Bp s)
      ∧ ∀ d, eraseOutage m.sender j d ∈ canSendSoonBad f τ Bp s
          ↔ d ∈ canSendSoonBad f τ Bp s := by
  let cap : Draw H R → Time := fun d => d.captureAtM f ((s + 1) * m.devBlockSize none - 1)
  have hcap_m : Measurable cap := measurable_captureAtM f _
  have hhp_m : Measurable fun d : Draw H R => d.hostPaused m.sender :=
    (measurable_pi_apply m.sender).comp measurable_draw_hostPaused
  have hmeas : MeasurableSet (canSendSoonBad f τ Bp s) := by
    have h1 : MeasurableSet {d : Draw H R | cap d + τ < readyAtM f s d} := by
      have heq : {d : Draw H R | cap d + τ < readyAtM f s d}
          = (fun d => readyAtM f s d - (cap d + τ)) ⁻¹' Set.Ioi 0 := by
        ext d; simp [sub_pos]
      rw [heq]
      exact measurableSet_Ioi.preimage ((measurable_readyAtM f s).sub (hcap_m.add_const τ))
    have h2 : MeasurableSet {d : Draw H R | Bp < backlogM (d.hostPaused m.sender) (cap d)
          + (valueAfter (d.hostPaused m.sender) (cap d + τ)
            - valueAfter (d.hostPaused m.sender) (cap d))} :=
      measurableSet_Ioi.preimage ((measurable_backlogM_comp hhp_m hcap_m).add
        ((measurable_valueAfter_comp hhp_m (hcap_m.add_const τ)).sub
          (measurable_valueAfter_comp hhp_m hcap_m)))
    exact h1.union h2
  have hcap_cd : ∀ d, cap (keepDraw (clockDevParts H R) d) = cap d :=
    fun d => keepDraw_clockDev_captureAtM f d _
  refine ⟨⟨hmeas, fun c d => ?_⟩, fun d => ?_⟩
  · have hcm : cap (maskDraw c d) = cap d := by
      rw [← hcap_cd (maskDraw c d), keepDraw_maskDraw (fun _ _ h => h) (fun _ _ _ h => h), hcap_cd]
    dsimp only [cap] at hcm
    have hrm : readyAtM f s (maskDraw c d) = readyAtM f s d := by
      rw [← keepDraw_clockDev_readyAtM f s (maskDraw c d),
        keepDraw_maskDraw (fun _ _ h => h) (fun _ _ _ h => h), keepDraw_clockDev_readyAtM]
    simp only [canSendSoonBad, Set.mem_union, Set.mem_ofPred_eq, hcm, hrm, maskDraw_hostPaused]
  · have hce : cap (eraseOutage m.sender j d) = cap d := by
      rw [← hcap_cd (eraseOutage m.sender j d), keepDraw_clockDev_eraseOutage, hcap_cd]
    dsimp only [cap] at hce
    have hre : readyAtM f s (eraseOutage m.sender j d) = readyAtM f s d := by
      rw [← keepDraw_clockDev_readyAtM f s (eraseOutage m.sender j d),
        keepDraw_clockDev_eraseOutage, keepDraw_clockDev_readyAtM]
    simp only [canSendSoonBad, Set.mem_union, Set.mem_ofPred_eq, hce, hre, eraseOutage_hostPaused]

omit [MeasurableSpace H] [DiscreteMeasurableSpace H] in
/-- Tight load-prefactor probability bound on `canSendSoonBad f τ Bp s`:
`readyAtTail m sp.θd sp.Md τ + canPauseTail sp.epF.hostTx sp.E sp.Ep τ Bp`. -/
theorem measure_canSendSoonBad_le (hD : Prior m f P D) {j : H} (sp : WiredArqSpecs m f j)
    {τ Bp : ℝ} (hτ : 0 ≤ τ) (hBp : 0 ≤ Bp)
    (hEp : Real.exp (sp.epF.hostTx.rate * τ * (sp.epF.hostTx.mgf - 1))
      ≤ sp.Ep (sp.epF.hostTx.rate * τ * (sp.epF.hostTx.mgf - 1))) (s : ℕ) :
    P {ω | D ω ∈ canSendSoonBad f τ Bp s}
      ≤ ENNReal.ofReal (readyAtTail m sp.θd sp.Md τ
          + canPauseTail sp.epF.hostTx sp.E sp.Ep τ Bp) := by
  have _ := hD.prob
  let cap : Draw H R → Time := fun d => d.captureAtM f ((s + 1) * m.devBlockSize none - 1)
  have h1 : P {ω | cap (D ω) + τ < readyAtM f s (D ω)}
      ≤ ENNReal.ofReal (readyAtTail m sp.θd sp.Md τ) := by
    have hsub : {ω | cap (D ω) + τ < readyAtM f s (D ω)}
        ≤ᵐ[P] {ω | (D ω).captureAt f ((s + 1) * m.devBlockSize none - 1) + τ
            < readyAtM f s (D ω)} := by
      filter_upwards [hD.ae_regular] with ω hd hlt
      change cap (D ω) + τ < readyAtM f s (D ω) at hlt
      dsimp only [cap] at hlt; rwa [Draw.captureAtM_eq hd] at hlt
    exact (measure_mono_ae hsub).trans (measure_readyAtM_gt_le hD sp.hsubD s τ)
  have h2 : P {ω | Bp < backlogM ((D ω).hostPaused m.sender) (cap (D ω))
        + (valueAfter ((D ω).hostPaused m.sender) (cap (D ω) + τ)
          - valueAfter ((D ω).hostPaused m.sender) (cap (D ω)))}
      ≤ ENNReal.ofReal (canPauseTail sp.epF.hostTx sp.E sp.Ep τ Bp) := by
    have hX := episodeProcess_hostPaused hD m.sender
    rw [← sp.epF.hostTx_rate, ← sp.epF.hostTx_law] at hX
    have hsub : {ω | Bp < backlogM ((D ω).hostPaused m.sender) (cap (D ω))
          + (valueAfter ((D ω).hostPaused m.sender) (cap (D ω) + τ)
            - valueAfter ((D ω).hostPaused m.sender) (cap (D ω)))}
        ⊆ {ω | Bp < backlogM ((D ω).hostPaused m.sender) (cap (D ω))
          + ((D ω).hostPaused m.sender (cap (D ω) + τ)
            - (D ω).hostPaused m.sender (cap (D ω)))} := by
      intro ω hω
      change Bp < _ at hω ⊢
      rwa [valueAfter_eq (hX.rightContinuous ω _), valueAfter_eq (hX.rightContinuous ω _)] at hω
    refine (measure_mono hsub).trans (measure_canPause_gt_le sp.epF.hostTx_valid sp.hE hX
      (((measurable_pi_apply m.sender).comp measurable_draw_hostPaused).comp_aemeasurable
        hD.aemeasurable)
      ((measurable_captureAtM f _).comp_aemeasurable hD.aemeasurable)
      (indepFun_clockDev_hostPaused hD m.sender (measurable_captureAtM f _)
        (fun d => keepDraw_clockDev_captureAtM f d _))
      hτ hBp hEp)
  have hr_nn : 0 ≤ readyAtTail m sp.θd sp.Md τ :=
    readyAtTail_nonneg m sp.hsubD.θ_pos (by linarith [sp.hsubD.one_le_M])
  rw [ENNReal.ofReal_add hr_nn (canPauseTail_nonneg sp.epF.hostTx_valid sp.hE hτ hBp hEp)]
  exact (measure_union_le _ _).trans (add_le_add h1 h2)

/-- Triggered `wiredArqTrig` intersection bound for `canSendSoonBad f τ Bp s`. -/
theorem measure_wiredArqTrig_inter_canSendSoonBad_le (hD : Prior m f P D) (p : ProtocolParams ℝ)
    (la : ℕ+) {j : H} (b : ℕ) (sp : WiredArqSpecs m f j)
    {τ Bp : ℝ} (hτ : 0 ≤ τ) (hBp : 0 ≤ Bp)
    (hEp : Real.exp (sp.epF.hostTx.rate * τ * (sp.epF.hostTx.mgf - 1))
      ≤ sp.Ep (sp.epF.hostTx.rate * τ * (sp.epF.hostTx.mgf - 1))) (s : ℕ) :
    P {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ canSendSoonBad f τ Bp s}
      ≤ (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
        * ENNReal.ofReal (readyAtTail m sp.θd sp.Md τ
            + canPauseTail sp.epF.hostTx sp.E sp.Ep τ Bp) :=
  (measure_wiredArqTrig_inter_inv_le hD p la j b sp.houtF sp.houtF_r
    sp.houtF_l (canSendSoonBad_inv j τ Bp s).1 (canSendSoonBad_inv j τ Bp s).2).trans
    (mul_le_mul' le_rfl (measure_canSendSoonBad_le hD sp hτ hBp hEp s))

end PrimHelpers

end WiredSpecsAndPrims

/-! ## Section 2 — `WiredArqProbBudget` & Non-Outage Failure Probability Closure -/

section WiredNonOutBudget

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- Complete per-tier probabilistic tuning parameters for a `WiredArqPlan`. -/
structure WiredArqProbBudget {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WiredArqPlan m f p j L) (sp : WiredArqSpecs m f j) where
  N_can : ℕ
  Bp_can : ℝ
  hBp_can : 0 ≤ Bp_can
  hmsg_can : (m.captureBuffer + N_can)
    + p.fecParities * ((m.captureBuffer + N_can) / (p.fecK : ℕ) + 1)
    + (p.fecParities + 1) ≤ p.freshMsgs
  hfr_can : p.freshMsgs * (ToldConfig.ofTold m).capBlock ≤ p.freshFrames
  hkeep_fit : pl.τ + Bp_can < Real.exp (-m.clockTolerance)
    * ((((m.captureBuffer - 1) * m.devBlockSize none + 1 : ℕ) : ℝ) / m.rate)
  hN_can : Real.exp m.clockTolerance * (ToldConfig.ofTold m).rateBound
    ≤ Real.exp (-m.clockTolerance) * ((((N_can + 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate)
  hEp_can : Real.exp (sp.epF.hostTx.rate * pl.τ * (sp.epF.hostTx.mgf - 1))
    ≤ sp.Ep (sp.epF.hostTx.rate * pl.τ * (sp.epF.hostTx.mgf - 1))
  hM_lt_cache : pl.M_abs + 1 ≤ p.cacheCap - 1
  hL_nn : 0 ≤ L
  ht_retx_nn : 0 ≤ pl.t_retx_hi_off
  hΔ_trig_nn :
    0 ≤ Real.exp (-m.clockTolerance) * (((pl.k_trig * m.devBlockSize none : ℕ) : ℝ) / m.rate) - pl.τ
  -- Trigger packet jitter split (`trig_ok`)
  b_tx_tr : ℝ
  b_op_tr : ℝ
  b_rx_tr : ℝ
  m_op_tr : ℕ
  hb_tx_tr : 0 ≤ b_tx_tr
  hb_op_tr : 0 ≤ b_op_tr
  hb_rx_tr : 0 ≤ b_rx_tr
  hm_op_tr : 0 < m_op_tr
  hsum_tr : b_tx_tr + b_op_tr + b_rx_tr ≤ pl.B_trig_jit
  -- Retransmission jitter split (`retx_b_ok` and `retx_mid_ok`)
  b_tx_rx : ℝ
  b_own_rx : ℝ
  b_pkt_rx : ℝ
  b_rx_rx : ℝ
  hb_tx_rx : 0 ≤ b_tx_rx
  hb_own_rx : 0 ≤ b_own_rx
  hb_pkt_rx : 0 ≤ b_pkt_rx
  hb_rx_rx : 0 ≤ b_rx_rx
  hsum_rx : b_tx_rx + b_own_rx + b_pkt_rx + b_rx_rx ≤ pl.B_retx_jit
  -- Reverse feedback jitter split (`rev_ok`)
  b_tx_rev : ℝ
  b_op_rev : ℝ
  b_rx_rev : ℝ
  m_op_rev : ℕ
  hb_tx_rev : 0 ≤ b_tx_rev
  hb_op_rev : 0 ≤ b_op_rev
  hb_rx_rev : 0 ≤ b_rx_rev
  hm_op_rev : 0 < m_op_rev
  hsum_rev : b_tx_rev + b_op_rev + b_rx_rev ≤ pl.B_rev_jit
  -- Earlier reverse tick `m' = 0` split (`prev_rev_ok 0`)
  b_tx_p0 : ℝ
  b_op_p0 : ℝ
  b_rx_p0 : ℝ
  m_p0_op : ℕ
  hb_tx_p0 : 0 ≤ b_tx_p0
  hb_op_p0 : 0 ≤ b_op_p0
  hb_rx_p0 : 0 ≤ b_rx_p0
  hm_p0_op : 0 < m_p0_op
  hsum_p0 : b_tx_p0 + b_op_p0 + b_rx_p0 ≤ pl.prevRevSlack 0
  -- Earlier reverse ticks `m' = n + 1` affine budget shares (`prev_rev_ok (n + 1)`)
  c_hpj : ℝ
  c_lp : ℝ
  c_out : ℝ
  c_tx : ℝ
  c_own : ℝ
  c_pkt : ℝ
  c_rx : ℝ
  c_hp0 : ℝ
  hc_hpj : 0 < c_hpj
  hc_lp : 0 < c_lp
  hc_out : 0 < c_out
  hc_tx : 0 < c_tx
  hc_own : 0 < c_own
  hc_pkt : 0 < c_pkt
  hc_rx : 0 < c_rx
  hc_hp0 : 0 < c_hp0
  hc_sum : c_hpj + c_lp + c_out + c_tx + c_own + c_pkt + c_rx + c_hp0 ≤ 1
  hD1_nn : 0 ≤ pl.prevRevSlack 1
  -- Convergence witnesses for geometric series over `n : ℕ` (`tk := exp(-tol) * tick`)
  htk_pos : 0 < Real.exp (-m.clockTolerance) * p.tick
  hcv_hpj_1 : sp.E (sp.epF.hostRx.rate₁ * (c_hpj * (Real.exp (-m.clockTolerance) * p.tick))) < 1
  hcv_hpj_2 : sp.E (sp.epF.hostRx.rate₂ * (c_hpj * (Real.exp (-m.clockTolerance) * p.tick))) < 1
  hcv_hpj_3 : sp.E (sp.epF.hostRx.tilt * (c_hpj * (Real.exp (-m.clockTolerance) * p.tick))) < 1
  hcv_lp_l1 : sp.E (sp.lpR.rate₁ * ((c_lp / 2) * (Real.exp (-m.clockTolerance) * p.tick))) < 1
  hcv_lp_l2 : sp.E (sp.lpR.rate₂ * ((c_lp / 2) * (Real.exp (-m.clockTolerance) * p.tick))) < 1
  hcv_lp_l3 : sp.E (sp.lpR.tilt * ((c_lp / 2) * (Real.exp (-m.clockTolerance) * p.tick))) < 1
  hcv_lp_γ0 : 0 ≤ sp.lpR.tilt * ((c_lp / 2) * pl.prevRevSlack 1)
    - sp.lpR.rate * (c_hpj * pl.prevRevSlack 1) * (sp.lpR.mgf - 1)
  hcv_lp_β3 : 0 < sp.lpR.tilt * ((c_lp / 2) * (Real.exp (-m.clockTolerance) * p.tick))
    - sp.lpR.rate * (c_hpj * (Real.exp (-m.clockTolerance) * p.tick)) * (sp.lpR.mgf - 1)
  hcv_lp_i1 : sp.E (sp.lpR.rate₁ * ((c_lp / 2) * (Real.exp (-m.clockTolerance) * p.tick)) / 2) < 1
  hcv_lp_i2 : sp.E (sp.lpR.rate₂ * ((c_lp / 2) * (Real.exp (-m.clockTolerance) * p.tick)) / 2) < 1
  hcv_lp_i3 : sp.E ((sp.lpR.tilt * ((c_lp / 2) * (Real.exp (-m.clockTolerance) * p.tick))
    - sp.lpR.rate * (c_hpj * (Real.exp (-m.clockTolerance) * p.tick)) * (sp.lpR.mgf - 1)) / 2) < 1
  hcv_out_l1 : sp.E (sp.outR.rate₁ * ((c_out / 2) * (Real.exp (-m.clockTolerance) * p.tick))) < 1
  hcv_out_l2 : sp.E (sp.outR.rate₂ * ((c_out / 2) * (Real.exp (-m.clockTolerance) * p.tick))) < 1
  hcv_out_l3 : sp.E (sp.outR.tilt * ((c_out / 2) * (Real.exp (-m.clockTolerance) * p.tick))) < 1
  hcv_out_γ0 : 0 ≤ sp.outR.tilt * ((c_out / 2) * pl.prevRevSlack 1)
    - sp.outR.rate * ((c_hpj + c_lp) * pl.prevRevSlack 1) * (sp.outR.mgf - 1)
  hcv_out_β3 : 0 < sp.outR.tilt * ((c_out / 2) * (Real.exp (-m.clockTolerance) * p.tick))
    - sp.outR.rate * ((c_hpj + c_lp) * (Real.exp (-m.clockTolerance) * p.tick)) * (sp.outR.mgf - 1)
  hcv_out_i1 : sp.E (sp.outR.rate₁
    * ((c_out / 2) * (Real.exp (-m.clockTolerance) * p.tick)) / 2) < 1
  hcv_out_i2 : sp.E (sp.outR.rate₂
    * ((c_out / 2) * (Real.exp (-m.clockTolerance) * p.tick)) / 2) < 1
  hcv_out_i3 : sp.E ((sp.outR.tilt * ((c_out / 2) * (Real.exp (-m.clockTolerance) * p.tick))
    - sp.outR.rate * ((c_hpj + c_lp) * (Real.exp (-m.clockTolerance) * p.tick))
      * (sp.outR.mgf - 1)) / 2) < 1
  hcv_hp0_l1 : sp.E (sp.epF.hostTx.rate₁
    * ((c_hp0 / 2) * (Real.exp (-m.clockTolerance) * p.tick))) < 1
  hcv_hp0_l2 : sp.E (sp.epF.hostTx.rate₂
    * ((c_hp0 / 2) * (Real.exp (-m.clockTolerance) * p.tick))) < 1
  hcv_hp0_l3 : sp.E (sp.epF.hostTx.tilt
    * ((c_hp0 / 2) * (Real.exp (-m.clockTolerance) * p.tick))) < 1
  hcv_hp0_γ0 : 0 ≤ sp.epF.hostTx.tilt * ((c_hp0 / 2) * pl.prevRevSlack 1)
    - sp.epF.hostTx.rate
      * (f.roundTrip j m.sender + (c_hpj + c_lp + c_out + c_tx + c_own + c_pkt + c_rx)
        * pl.prevRevSlack 1) * (sp.epF.hostTx.mgf - 1)
  hcv_hp0_β3 : 0 < sp.epF.hostTx.tilt * ((c_hp0 / 2) * (Real.exp (-m.clockTolerance) * p.tick))
    - sp.epF.hostTx.rate
      * ((c_hpj + c_lp + c_out + c_tx + c_own + c_pkt + c_rx)
        * (Real.exp (-m.clockTolerance) * p.tick)) * (sp.epF.hostTx.mgf - 1)
  hcv_hp0_i1 :
    sp.E (sp.epF.hostTx.rate₁ * ((c_hp0 / 2) * (Real.exp (-m.clockTolerance) * p.tick)) / 2) < 1
  hcv_hp0_i2 :
    sp.E (sp.epF.hostTx.rate₂ * ((c_hp0 / 2) * (Real.exp (-m.clockTolerance) * p.tick)) / 2) < 1
  hcv_hp0_i3 :
    sp.E ((sp.epF.hostTx.tilt * ((c_hp0 / 2) * (Real.exp (-m.clockTolerance) * p.tick))
      - sp.epF.hostTx.rate
        * ((c_hpj + c_lp + c_out + c_tx + c_own + c_pkt + c_rx)
          * (Real.exp (-m.clockTolerance) * p.tick)) * (sp.epF.hostTx.mgf - 1)) / 2) < 1
  hcv_tx : sp.E (sp.txR_exp.θ * (c_tx * (Real.exp (-m.clockTolerance) * p.tick)) / 2) < 1
  hcv_own : sp.E (sp.ownR_exp.θ * (c_own * (Real.exp (-m.clockTolerance) * p.tick)) / 2) < 1
  hcv_pkt : sp.E (sp.pktR_exp.θ * (c_pkt * (Real.exp (-m.clockTolerance) * p.tick)) / 2) < 1
  hcv_rx : sp.E (sp.rx0_exp.θ * (c_rx * (Real.exp (-m.clockTolerance) * p.tick)) / 2) < 1
  -- Old-block jitter split (`old_ok`)
  b_tx_old : ℝ
  b_own_old : ℝ
  b_pkt_old : ℝ
  b_rx_old : ℝ
  hb_tx_old : 0 ≤ b_tx_old
  hb_own_old : 0 ≤ b_own_old
  hb_pkt_old : 0 ≤ b_pkt_old
  hb_rx_old : 0 ≤ b_rx_old
  hsum_old : b_tx_old + b_own_old + b_pkt_old + b_rx_old ≤ pl.B_old_jit

/-- Closed-form conditional bound on `prev_rev_ok (n + 1)` summed over all `n : ℕ`. -/
def wiredPrevRevSuccBound {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WiredArqPlan m f p j L} {sp : WiredArqSpecs m f j}
    (bud : WiredArqProbBudget pl sp) : ℝ :=
  let D1 := pl.prevRevSlack 1
  let tk := Real.exp (-m.clockTolerance) * p.tick
  let c2 := bud.c_hpj + bud.c_lp
  let c6 := bud.c_hpj + bud.c_lp + bud.c_out + bud.c_tx + bud.c_own + bud.c_pkt
  let c7 := c6 + bud.c_rx
  let rttR := f.roundTrip j m.sender
  longerGeomBound sp.epF.hostRx sp.E (bud.c_hpj * D1) (bud.c_hpj * tk)
  + (longerGeomBound sp.lpR sp.E ((bud.c_lp / 2) * D1) ((bud.c_lp / 2) * tk)
    + epIncGeomBound sp.lpR sp.E (bud.c_hpj * D1) (bud.c_hpj * tk)
        ((bud.c_lp / 2) * D1) ((bud.c_lp / 2) * tk))
  + (longerGeomBound sp.outR sp.E ((bud.c_out / 2) * D1) ((bud.c_out / 2) * tk)
    + epIncGeomBound sp.outR sp.E (c2 * D1) (c2 * tk)
        ((bud.c_out / 2) * D1) ((bud.c_out / 2) * tk))
  + (longerGeomBound sp.epF.hostTx sp.E ((bud.c_hp0 / 2) * D1) ((bud.c_hp0 / 2) * tk)
    + epIncGeomBound sp.epF.hostTx sp.E (rttR + c7 * D1) (c7 * tk)
        ((bud.c_hp0 / 2) * D1) ((bud.c_hp0 / 2) * tk))
  + ((sp.txR_exp.C * (1 + f.txJitterRate j * (bud.c_hpj * D1))
        + 2 * (sp.txR_exp.C * f.txJitterRate j * (bud.c_hpj * tk))
          / (sp.txR_exp.θ * (bud.c_tx * tk)))
      * sp.E (sp.txR_exp.θ * (bud.c_tx * D1))
      / (1 - sp.E (sp.txR_exp.θ * (bud.c_tx * tk) / 2)))
  + ((sp.ownR_exp.C * (1 + f.jitterRate j m.sender * (c2 * D1))
        + 2 * (sp.ownR_exp.C * f.jitterRate j m.sender * (c2 * tk))
          / (sp.ownR_exp.θ * (bud.c_own * tk)))
      * sp.E (sp.ownR_exp.θ * (bud.c_own * D1))
      / (1 - sp.E (sp.ownR_exp.θ * (bud.c_own * tk) / 2)))
  + (sp.pktR_exp.C * sp.E (sp.pktR_exp.θ * (bud.c_pkt * D1))
      / (1 - sp.E (sp.pktR_exp.θ * (bud.c_pkt * tk) / 2)))
  + ((sp.rx0_exp.C * (1 + f.rxJitterRate m.sender * (rttR + c6 * D1))
        + 2 * (sp.rx0_exp.C * f.rxJitterRate m.sender * (c6 * tk))
          / (sp.rx0_exp.θ * (bud.c_rx * tk)))
      * sp.E (sp.rx0_exp.θ * (bud.c_rx * D1))
      / (1 - sp.E (sp.rx0_exp.θ * (bud.c_rx * tk) / 2)))

/-- Closed-form conditional bound on ALL non-outage clauses of `WiredArqGood` under `wiredArqTrig`,
multiplied by `p_trig := sp.epF.outage.load + f.lossProbability m.sender j` (plus the refined
`loss * (hp0.load + lp0j.load)` term for zero-backlog on `wiredDrop0`). -/
def wiredArqNonOutCond {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WiredArqPlan m f p j L} {sp : WiredArqSpecs m f j}
    (bud : WiredArqProbBudget pl sp) : ℝ :=
  let canFail := readyAtTail m sp.θd sp.Md pl.τ
    + canPauseTail sp.epF.hostTx sp.E sp.Ep pl.τ bud.Bp_can
  let W_rx_tr := f.roundTrip m.sender j + bud.b_tx_tr + bud.b_op_tr
  let W_rx_rev := f.roundTrip j m.sender + bud.b_tx_rev + bud.b_op_rev
  let W_rx_p0 := f.roundTrip j m.sender + bud.b_tx_p0 + bud.b_op_p0
  let C_old : ℕ := p.cacheCap - 1 - pl.M_abs
  let n_mid : ℕ := if 3 ≤ pl.N_t then pl.M_abs else 0
  -- (C1) `can_trig`
  canFail
  -- (C2-C5) `hp0_zero` inc, `lp0j_zero` inc, `hpj_zero`, `rev_lp_out`
  + sp.epF.hostTx.rate * pl.t_retx_hi_off
  + sp.epF.linkPause.rate * pl.t_retx_hi_off
  + (sp.epF.hostRx.load + sp.epF.hostRx.rate * L)
  + (pl.N_t : ℝ) * (sp.lpR.load + sp.outR.load)
  -- (C6) `trig_ok`
  + (f.lossProbability m.sender j + sp.jbF.txTail bud.b_tx_tr
    + staircaseStep bud.m_op_tr sp.jbF.ownTail sp.jbF.pktTail bud.b_op_tr
    + (1 + f.rxJitterRate j * W_rx_tr) * sp.jbF.rxTail bud.b_rx_tr)
  -- (C7-C8) `retx_b_ok` + `retx_mid_ok`
  + ((1 + (n_mid : ℝ)) * (f.lossProbability m.sender j + sp.jbF.pktTail bud.b_pkt_rx)
    + (1 + f.txJitterRate m.sender * pl.t_retx_hi_off) * sp.jbF.txTail bud.b_tx_rx
    + (1 + f.jitterRate m.sender j * pl.t_retx_hi_off) * sp.jbF.ownTail bud.b_own_rx
    + (1 + f.rxJitterRate j * L) * sp.jbF.rxTail bud.b_rx_rx)
  -- (C9) `rev_ok`
  + (pl.N_t : ℝ) * (f.lossProbability j m.sender + sp.jbR.txTail bud.b_tx_rev
    + staircaseStep bud.m_op_rev sp.jbR.ownTail sp.jbR.pktTail bud.b_op_rev
    + (1 + f.rxJitterRate m.sender * W_rx_rev) * sp.jbR.rxTail bud.b_rx_rev)
  -- (C10a) `prev_rev_ok 0`
  + (sp.epF.hostRx.load + sp.lpR.load + sp.outR.load
    + sp.epF.hostTx.load + sp.epF.hostTx.rate * (f.roundTrip j m.sender + pl.prevRevSlack 0)
    + sp.jbR.txTail bud.b_tx_p0
    + staircaseStep bud.m_p0_op sp.jbR.ownTail sp.jbR.pktTail bud.b_op_p0
    + (1 + f.rxJitterRate m.sender * W_rx_p0) * sp.jbR.rxTail bud.b_rx_p0)
  -- (C10b) `prev_rev_ok (n + 1)`
  + wiredPrevRevSuccBound bud
  -- (C11) `old_ok` non-outage
  + (sp.epF.hostTx.load + sp.epF.linkPause.load
    + (C_old : ℝ) * (canFail + f.lossProbability m.sender j + sp.jbF.pktTail bud.b_pkt_old)
    + (1 + f.txJitterRate m.sender * pl.gHiOld) * sp.jbF.txTail bud.b_tx_old
    + (1 + f.jitterRate m.sender j * pl.gHiOld) * sp.jbF.ownTail bud.b_own_old
    + (1 + f.rxJitterRate j * pl.gHiOld) * sp.jbF.rxTail bud.b_rx_old)

/-- Total probability contribution of all non-outage clauses of `WiredArqGood` under `wiredArqTrig`.
-/
def wiredArqNonOutProb {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WiredArqPlan m f p j L} {sp : WiredArqSpecs m f j}
    (bud : WiredArqProbBudget pl sp) : ℝ :=
  f.lossProbability m.sender j * (sp.epF.hostTx.load + sp.epF.linkPause.load)
  + (sp.outF.load + f.lossProbability m.sender j) * wiredArqNonOutCond bud

/-- Shared `retxBlockRule` for block `b` on `[t0, t0 + t_retx_hi_off]`. -/
def wiredRetxBRule {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WiredArqPlan m f p j L) (b : ℕ) : SendRule H R (Msg H R ℝ) :=
  retxBlockRule p (ToldConfig.ofTold m).capBlock m.sender j b
    (fun d' => d'.readingAtM f m.sender (readyAtM f b d') - 1)
    (fun d' => d'.readingAtM f m.sender (readyAtM f b d' + pl.t_retx_hi_off) + 1)

theorem wiredRetxBRule_decided [MeasurableSpace H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} (pl : WiredArqPlan m f p j L) (b : ℕ) :
    (wiredRetxBRule pl b).Decided :=
  retxBlockRule_decided p (ToldConfig.ofTold m).capBlock m.sender j b
    ((measurable_readingAtM f m.sender (measurable_readyAtM f b)).sub_const 1)
    ((measurable_readingAtM f m.sender ((measurable_readyAtM f b).add_const _)).add_const 1)
    (fun c d => by
      have hr : readyAtM f b (maskDraw c d) = readyAtM f b d := by
        rw [← keepDraw_clockDev_readyAtM f b (maskDraw c d),
          keepDraw_maskDraw (fun _ _ h => h) (fun _ _ _ h => h), keepDraw_clockDev_readyAtM]
      have h1 : (maskDraw c d).readingAtM f m.sender (readyAtM f b d)
          = d.readingAtM f m.sender (readyAtM f b d) := by
        rw [← keepDraw_clockDev_readingAtM f (maskDraw c d) m.sender _,
          keepDraw_maskDraw (fun _ _ h => h) (fun _ _ _ h => h), keepDraw_clockDev_readingAtM]
      rw [hr, h1])
    (fun c d => by
      have hr : readyAtM f b (maskDraw c d) = readyAtM f b d := by
        rw [← keepDraw_clockDev_readyAtM f b (maskDraw c d),
          keepDraw_maskDraw (fun _ _ h => h) (fun _ _ _ h => h), keepDraw_clockDev_readyAtM]
      have h1 : (maskDraw c d).readingAtM f m.sender (readyAtM f b d + pl.t_retx_hi_off)
          = d.readingAtM f m.sender (readyAtM f b d + pl.t_retx_hi_off) := by
        rw [← keepDraw_clockDev_readingAtM f (maskDraw c d) m.sender _,
          keepDraw_maskDraw (fun _ _ h => h) (fun _ _ _ h => h), keepDraw_clockDev_readingAtM]
      rw [hr, h1])

/-- Shared `retxBlockRule` for an older block `s` on `[u0, t0 + t_retx_hi_off]`. -/
def wiredRetxMidRule {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WiredArqPlan m f p j L) (b s : ℕ) : SendRule H R (Msg H R ℝ) :=
  retxBlockRule p (ToldConfig.ofTold m).capBlock m.sender j s
    (fun d' => d'.readingAtM f m.sender (pl.gridTime b 0 d'))
    (fun d' => d'.readingAtM f m.sender (readyAtM f b d' + pl.t_retx_hi_off) + 1)

theorem wiredRetxMidRule_decided [MeasurableSpace H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} (pl : WiredArqPlan m f p j L) (b s : ℕ) :
    (wiredRetxMidRule pl b s).Decided :=
  retxBlockRule_decided p (ToldConfig.ofTold m).capBlock m.sender j s
    (measurable_readingAtM f m.sender (pl.measurable_gridTime b 0))
    ((measurable_readingAtM f m.sender ((measurable_readyAtM f b).add_const _)).add_const 1)
    (fun c d => by
      have hg : pl.gridTime b 0 (maskDraw c d) = pl.gridTime b 0 d := by
        rw [← pl.gridTime_keepDraw_clockDev b 0 (maskDraw c d),
          keepDraw_maskDraw (fun _ _ h => h) (fun _ _ _ h => h), pl.gridTime_keepDraw_clockDev]
      have h1 : (maskDraw c d).readingAtM f m.sender (pl.gridTime b 0 d)
          = d.readingAtM f m.sender (pl.gridTime b 0 d) := by
        rw [← keepDraw_clockDev_readingAtM f (maskDraw c d) m.sender _,
          keepDraw_maskDraw (fun _ _ h => h) (fun _ _ _ h => h), keepDraw_clockDev_readingAtM]
      rw [hg, h1])
    (fun c d => by
      have hr : readyAtM f b (maskDraw c d) = readyAtM f b d := by
        rw [← keepDraw_clockDev_readyAtM f b (maskDraw c d),
          keepDraw_maskDraw (fun _ _ h => h) (fun _ _ _ h => h), keepDraw_clockDev_readyAtM]
      have h1 : (maskDraw c d).readingAtM f m.sender (readyAtM f b d + pl.t_retx_hi_off)
          = d.readingAtM f m.sender (readyAtM f b d + pl.t_retx_hi_off) := by
        rw [← keepDraw_clockDev_readingAtM f (maskDraw c d) m.sender _,
          keepDraw_maskDraw (fun _ _ h => h) (fun _ _ _ h => h), keepDraw_clockDev_readingAtM]
      rw [hr, h1])

/-- Named sub-components of the non-outage bad set for a `WiredArqPlan`. -/
def wiredBadDropBacklog {m : Told H R} (f : Member m) (j : H) (b : ℕ) : Set (Draw H R) :=
  {d | 0 < backlogM (d.hostPaused m.sender) (readyAtM f b d)
      ∨ 0 < backlogM (d.linkPaused m.sender j) (readyAtM f b d)}

def wiredBadEpClauses {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WiredArqPlan m f p j L) (b : ℕ) : Set (Draw H R) :=
  {d | 0 < valueAfter (d.hostPaused m.sender) (readyAtM f b d + pl.t_retx_hi_off)
        - valueAfter (d.hostPaused m.sender) (readyAtM f b d)}
  ∪ {d | 0 < valueAfter (d.linkPaused m.sender j) (readyAtM f b d + pl.t_retx_hi_off)
        - valueAfter (d.linkPaused m.sender j) (readyAtM f b d)}
  ∪ ({d | 0 < backlogM (d.hostPaused j) (readyAtM f b d)}
    ∪ {d | 0 < valueAfter (d.hostPaused j) (readyAtM f b d + L)
          - valueAfter (d.hostPaused j) (readyAtM f b d)})
  ∪ ⋃ k : Fin pl.N_t,
      ({d | 0 < backlogM (d.linkPaused j m.sender) (pl.gridTime b (k.val : ℤ) d)}
      ∪ {d | 0 < backlogM (d.outage j m.sender) (pl.gridTime b (k.val : ℤ) d)})

def wiredBadTrigOk [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WiredArqPlan m f p j L) (sp : WiredArqSpecs m f j) (bud : WiredArqProbBudget pl sp)
    (la : ℕ+) (b : ℕ) : Set (Draw H R) :=
  let cfg := ToldConfig.ofTold m
  let hσ := adaptiveCodedSolution_codedMeasurable cfg p
  let tTr : Draw H R → Time := readyAtM f (b + pl.k_trig)
  let W_rx_tr := f.roundTrip m.sender j + bud.b_tx_tr + bud.b_op_tr
  let rTr := handoverRule f p j (b + pl.k_trig)
  (rTr.message hσ m f la (handoverRule_decided f p j (b + pl.k_trig))).sentIn Set.univ
      {z : ℝ × Bool | z.2 = true}
  ∪ redrawnSupSet (fun d => d.txJitterCount m.sender) (fun d => d.txJitterLevel m.sender)
      tTr 0 bud.b_tx_tr
  ∪ {d | (∃ t, d ∈ rTr.firstAt (adaptiveCodedSolution cfg p) m f la t)
      ∧ bud.b_op_tr < d.jitter m.sender j (tTr d)
          + d.pktJitter m.sender j (rTr.number (adaptiveCodedSolution cfg p) m f la d)}
  ∪ redrawnSupSet (fun d => d.rxJitterCount j) (fun d => d.rxJitterLevel j) tTr W_rx_tr bud.b_rx_tr

def wiredBadRetxOk [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WiredArqPlan m f p j L) (sp : WiredArqSpecs m f j) (bud : WiredArqProbBudget pl sp)
    (la : ℕ+) (b : ℕ) : Set (Draw H R) :=
  let cfg := ToldConfig.ofTold m
  let hσ := adaptiveCodedSolution_codedMeasurable cfg p
  let t0 : Draw H R → Time := readyAtM f b
  ((wiredRetxBRule pl b).message hσ m f la (wiredRetxBRule_decided pl b)).sentIn Set.univ
      {z : ℝ × Bool | z.2 = true ∨ bud.b_pkt_rx < z.1}
  ∪ (if 3 ≤ pl.N_t then
      ⋃ s ∈ Finset.Ico (b - pl.M_abs) b,
        ((wiredRetxMidRule pl b s).message hσ m f la (wiredRetxMidRule_decided pl b s)).sentIn
          Set.univ {z : ℝ × Bool | z.2 = true ∨ bud.b_pkt_rx < z.1}
    else ∅)
  ∪ redrawnSupSet (fun d => d.txJitterCount m.sender) (fun d => d.txJitterLevel m.sender)
      t0 pl.t_retx_hi_off bud.b_tx_rx
  ∪ redrawnSupSet (fun d => d.jitterCount m.sender j) (fun d => d.jitterLevel m.sender j)
      t0 pl.t_retx_hi_off bud.b_own_rx
  ∪ redrawnSupSet (fun d => d.rxJitterCount j) (fun d => d.rxJitterLevel j) t0 L bud.b_rx_rx

def wiredBadRevOk [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WiredArqPlan m f p j L) (sp : WiredArqSpecs m f j) (bud : WiredArqProbBudget pl sp)
    (la : ℕ+) (b : ℕ) : Set (Draw H R) :=
  let cfg := ToldConfig.ofTold m
  let hσ := adaptiveCodedSolution_codedMeasurable cfg p
  let W_rx_rev := f.roundTrip j m.sender + bud.b_tx_rev + bud.b_op_rev
  ⋃ k : Fin pl.N_t,
    let r := gridFbRule (m := m) p j (fun d' => pl.z0 b d' + (k.val : ℤ))
    let uk : Draw H R → Time := pl.gridTime b (k.val : ℤ)
    (r.message hσ m f la (gridFbRule_decided p j ((pl.measurable_z0 b).add_const _)
        (fun c d => by simp only [pl.z0_maskDraw]))).sentIn Set.univ {z : ℝ × Bool | z.2 = true}
    ∪ redrawnSupSet (fun d => d.txJitterCount j) (fun d => d.txJitterLevel j) uk 0 bud.b_tx_rev
    ∪ {d | (∃ t, d ∈ r.firstAt (adaptiveCodedSolution cfg p) m f la t)
        ∧ bud.b_op_rev < d.jitter j m.sender (uk d)
            + d.pktJitter j m.sender (r.number (adaptiveCodedSolution cfg p) m f la d)}
    ∪ redrawnSupSet (fun d => d.rxJitterCount m.sender) (fun d => d.rxJitterLevel m.sender)
        uk W_rx_rev bud.b_rx_rev

def wiredBadPrevRev0 [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WiredArqPlan m f p j L) (sp : WiredArqSpecs m f j) (bud : WiredArqProbBudget pl sp)
    (la : ℕ+) (b : ℕ) : Set (Draw H R) :=
  let cfg := ToldConfig.ofTold m
  let u0 : Draw H R → Time := pl.gridTime b (-1)
  let r0 := gridFbRule (m := m) p j (fun d' => pl.z0 b d' + (-1))
  let W_rx_p0 := f.roundTrip j m.sender + bud.b_tx_p0 + bud.b_op_p0
  {d | 0 < backlogM (d.hostPaused j) (u0 d)}
  ∪ {d | 0 < backlogM (d.linkPaused j m.sender) (u0 d)}
  ∪ {d | 0 < backlogM (d.outage j m.sender) (u0 d)}
  ∪ {d | 0 < backlogM (d.hostPaused m.sender) (u0 d)}
  ∪ {d | 0 < valueAfter (d.hostPaused m.sender)
         (u0 d + (f.roundTrip j m.sender + pl.prevRevSlack 0))
       - valueAfter (d.hostPaused m.sender) (u0 d)}
  ∪ redrawnSupSet (fun d => d.txJitterCount j) (fun d => d.txJitterLevel j) u0 0 bud.b_tx_p0
  ∪ {d | (∃ t, d ∈ r0.firstAt (adaptiveCodedSolution cfg p) m f la t)
       ∧ bud.b_op_p0 < d.jitter j m.sender (u0 d)
           + d.pktJitter j m.sender (r0.number (adaptiveCodedSolution cfg p) m f la d)}
  ∪ redrawnSupSet (fun d => d.rxJitterCount m.sender) (fun d => d.rxJitterLevel m.sender)
       u0 W_rx_p0 bud.b_rx_p0

def wiredBadPrevRevSucc [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WiredArqPlan m f p j L) (sp : WiredArqSpecs m f j) (bud : WiredArqProbBudget pl sp)
    (la : ℕ+) (b : ℕ) : Set (Draw H R) :=
  let cfg := ToldConfig.ofTold m
  let hσ := adaptiveCodedSolution_codedMeasurable cfg p
  let D1 := pl.prevRevSlack 1
  let tk := Real.exp (-m.clockTolerance) * p.tick
  let c2 := bud.c_hpj + bud.c_lp
  let c6 := bud.c_hpj + bud.c_lp + bud.c_out + bud.c_tx + bud.c_own + bud.c_pkt
  let c7 := c6 + bud.c_rx
  ⋃ n : ℕ,
    let r := gridFbRule (m := m) p j (fun d' => pl.z0 b d' + (-((n + 2 : ℕ) : ℤ)))
    let un : Draw H R → Time := pl.gridTime b (-((n + 2 : ℕ) : ℤ))
    let Dn : ℝ := D1 + tk * (n : ℝ)
    {d | bud.c_hpj * Dn < backlogM (d.hostPaused j) (un d)}
    ∪ ({d | (bud.c_lp / 2) * Dn < backlogM (d.linkPaused j m.sender) (un d)}
      ∪ {d | (bud.c_lp / 2) * Dn
          < valueAfter (d.linkPaused j m.sender) (un d + bud.c_hpj * Dn)
            - valueAfter (d.linkPaused j m.sender) (un d)})
    ∪ ({d | (bud.c_out / 2) * Dn < backlogM (d.outage j m.sender) (un d)}
      ∪ {d | (bud.c_out / 2) * Dn
          < valueAfter (d.outage j m.sender) (un d + c2 * Dn)
            - valueAfter (d.outage j m.sender) (un d)})
    ∪ ({d | (bud.c_hp0 / 2) * Dn < backlogM (d.hostPaused m.sender) (un d)}
      ∪ {d | (bud.c_hp0 / 2) * Dn
          < valueAfter (d.hostPaused m.sender) (un d + (f.roundTrip j m.sender + c7 * Dn))
            - valueAfter (d.hostPaused m.sender) (un d)})
    ∪ redrawnSupSet (fun d => d.txJitterCount j) (fun d => d.txJitterLevel j)
        un (bud.c_hpj * Dn) (bud.c_tx * Dn)
    ∪ redrawnSupSet (fun d => d.jitterCount j m.sender) (fun d => d.jitterLevel j m.sender)
        un (c2 * Dn) (bud.c_own * Dn)
    ∪ (r.message hσ m f la (gridFbRule_decided p j ((pl.measurable_z0 b).add_const _)
        (fun c d => by simp only [pl.z0_maskDraw]))).sentIn Set.univ
        {z : ℝ × Bool | bud.c_pkt * Dn < z.1}
    ∪ redrawnSupSet (fun d => d.rxJitterCount m.sender) (fun d => d.rxJitterLevel m.sender)
        un (f.roundTrip j m.sender + c6 * Dn) (bud.c_rx * Dn)

def wiredBadOldNonOut [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WiredArqPlan m f p j L) (sp : WiredArqSpecs m f j) (bud : WiredArqProbBudget pl sp)
    (la : ℕ+) (b : ℕ) : Set (Draw H R) :=
  let cfg := ToldConfig.ofTold m
  let hσ := adaptiveCodedSolution_codedMeasurable cfg p
  let t0 : Draw H R → Time := readyAtM f b
  if pl.M_abs < b then
    {d | 0 < backlogM (d.hostPaused m.sender) (pl.oldCut b d)}
    ∪ {d | 0 < backlogM (d.linkPaused m.sender j) (pl.oldCut b d)}
    ∪ (⋃ s ∈ Finset.Ico (b - (p.cacheCap - 1)) (b - pl.M_abs),
        canSendSoonBad f pl.τ bud.Bp_can s
        ∪ ((handoverRule f p j s).message hσ m f la (handoverRule_decided f p j s)).sentIn
            Set.univ {z : ℝ × Bool | z.2 = true ∨ bud.b_pkt_old < z.1})
    ∪ redrawnSupSet (fun d => d.txJitterCount m.sender) (fun d => d.txJitterLevel m.sender)
        (fun d => t0 d - pl.gHiOld) pl.gHiOld bud.b_tx_old
    ∪ redrawnSupSet (fun d => d.jitterCount m.sender j) (fun d => d.jitterLevel m.sender j)
        (fun d => t0 d - pl.gHiOld) pl.gHiOld bud.b_own_old
    ∪ redrawnSupSet (fun d => d.rxJitterCount j) (fun d => d.rxJitterLevel j)
        (fun d => t0 d - pl.gHiOld) pl.gHiOld bud.b_rx_old
  else ∅

/-- Explicit draw-level bad set for all non-outage clauses of `WiredArqGood`. -/
def wiredArqNonOutBad [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WiredArqPlan m f p j L) (sp : WiredArqSpecs m f j) (bud : WiredArqProbBudget pl sp)
    (la : ℕ+) (b : ℕ) : Set (Draw H R) :=
  wiredBadDropBacklog f j b
  ∪ canSendSoonBad f pl.τ bud.Bp_can (b + pl.k_trig)
  ∪ wiredBadEpClauses pl b
  ∪ wiredBadTrigOk pl sp bud la b
  ∪ wiredBadRetxOk pl sp bud la b
  ∪ wiredBadRevOk pl sp bud la b
  ∪ wiredBadPrevRev0 pl sp bud la b
  ∪ wiredBadPrevRevSucc pl sp bud la b
  ∪ wiredBadOldNonOut pl sp bud la b

/-! ### Section 2b — Per-Clause Non-Outage Probability Bounds -/

section NonOutProofs

variable [Fintype H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
  {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}

omit [DecidableEq H] [Fintype H] [MeasurableSpace H] [DiscreteMeasurableSpace H] in
private theorem drawLaw_drop_or_pkt_le (i₀ j₀ : H) {B tail : ℝ}
    (ht : (f.pktJitterLaw i₀ j₀) (Set.Ioi B) ≤ ENNReal.ofReal tail) (ht0 : 0 ≤ tail) :
    drawLaw f (i₀, j₀) {z : ℝ × Bool | z.2 = true ∨ B < z.1}
      ≤ ENNReal.ofReal (f.lossProbability i₀ j₀ + tail) := by
  have _ := dropLaw_prob (f.lossProbability_nonneg i₀ j₀) (f.lossProbability_lt_one i₀ j₀).le
  have hsub : {z : ℝ × Bool | z.2 = true ∨ B < z.1}
      = {z : ℝ × Bool | z.2 = true} ∪ (Set.Ioi B ×ˢ (Set.univ : Set Bool)) := by
    ext ⟨x, b⟩; simp
  rw [hsub, ENNReal.ofReal_add (f.lossProbability_nonneg i₀ j₀) ht0]
  refine (measure_union_le _ _).trans (add_le_add (drawLaw_dropped f (i₀, j₀)).le ?_)
  rw [drawLaw, Measure.prod_prod, measure_univ, mul_one]; exact ht

private theorem measure_wiredArqTrig_inter_txSup_le (hD : Prior m f P D) (p : ProtocolParams ℝ)
    (la : ℕ+) {j : H} (b : ℕ) (sp : WiredArqSpecs m f j) (h : H)
    {τ : Draw H R → Time} (hτ : Measurable τ)
    (hτ_cd : ∀ d, τ (keepDraw (clockDevParts H R) d) = τ d)
    {W B tail : ℝ} (hW : 0 ≤ W) (htail : (f.txJitterLaw h) (Set.Ioi B) ≤ ENNReal.ofReal tail) :
    P {ω | D ω ∈ wiredArqTrig f p la j b
        ∧ D ω ∈ redrawnSupSet (fun d => d.txJitterCount h) (fun d => d.txJitterLevel h) τ W B}
      ≤ (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
        * ENNReal.ofReal ((1 + f.txJitterRate h * W) * tail) := by
  have _ := hD.prob; have _ := f.txJitterLaw_prob h
  have hind := indepFun_txJitter_parts hD h hτ hτ_cd
  exact measure_wiredArqTrig_inter_redrawnSup_le hD p la b sp (f.txJitterRate_nonneg h)
    ((measurable_pi_apply h).comp measurable_draw_txJitterCount)
    ((measurable_pi_apply h).comp measurable_draw_txJitterLevel)
    (episodeProcess_of_isEpisodePath (f.txJitterRate_nonneg h) (hD.txJitterCount_law h))
    (hD.txJitterLevel_law h) hind.1 (fun c d => maskDraw_txJitterCount c d h)
    (fun c d => maskDraw_txJitterLevel c d h) (fun d => eraseOutage_txJitterCount m.sender j h d)
    (fun d => eraseOutage_txJitterLevel m.sender j h d) hτ hτ_cd hind.2 hW htail

private theorem measure_wiredArqTrig_inter_ownSup_le (hD : Prior m f P D) (p : ProtocolParams ℝ)
    (la : ℕ+) {j : H} (b : ℕ) (sp : WiredArqSpecs m f j) (i₀ j₀ : H)
    {τ : Draw H R → Time} (hτ : Measurable τ)
    (hτ_cd : ∀ d, τ (keepDraw (clockDevParts H R) d) = τ d)
    {W B tail : ℝ} (hW : 0 ≤ W)
    (htail : (f.jitterLaw i₀ j₀) (Set.Ioi B) ≤ ENNReal.ofReal tail) :
    P {ω | D ω ∈ wiredArqTrig f p la j b
        ∧ D ω ∈ redrawnSupSet (fun d => d.jitterCount i₀ j₀) (fun d => d.jitterLevel i₀ j₀) τ W B}
      ≤ (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
        * ENNReal.ofReal ((1 + f.jitterRate i₀ j₀ * W) * tail) := by
  have _ := hD.prob; have _ := f.jitterLaw_prob i₀ j₀
  have hind := indepFun_ownJitter_parts hD i₀ j₀ hτ hτ_cd
  exact measure_wiredArqTrig_inter_redrawnSup_le hD p la b sp (f.jitterRate_pos i₀ j₀).le
    ((measurable_pi_apply j₀).comp ((measurable_pi_apply i₀).comp measurable_draw_jitterCount))
    ((measurable_pi_apply j₀).comp ((measurable_pi_apply i₀).comp measurable_draw_jitterLevel))
    (episodeProcess_of_isEpisodePath (f.jitterRate_pos i₀ j₀).le (hD.jitterCount_law i₀ j₀))
    (hD.jitterLevel_law i₀ j₀) hind.1 (fun c d => maskDraw_jitterCount c d i₀ j₀)
    (fun c d => maskDraw_jitterLevel c d i₀ j₀)
    (fun d => eraseOutage_jitterCount m.sender j i₀ j₀ d)
    (fun d => eraseOutage_jitterLevel m.sender j i₀ j₀ d) hτ hτ_cd hind.2 hW htail

private theorem measure_wiredArqTrig_inter_rxSup_le (hD : Prior m f P D) (p : ProtocolParams ℝ)
    (la : ℕ+) {j : H} (b : ℕ) (sp : WiredArqSpecs m f j) (h : H)
    {τ : Draw H R → Time} (hτ : Measurable τ)
    (hτ_cd : ∀ d, τ (keepDraw (clockDevParts H R) d) = τ d)
    {W B tail : ℝ} (hW : 0 ≤ W) (htail : (f.rxJitterLaw h) (Set.Ioi B) ≤ ENNReal.ofReal tail) :
    P {ω | D ω ∈ wiredArqTrig f p la j b
        ∧ D ω ∈ redrawnSupSet (fun d => d.rxJitterCount h) (fun d => d.rxJitterLevel h) τ W B}
      ≤ (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
        * ENNReal.ofReal ((1 + f.rxJitterRate h * W) * tail) := by
  have _ := hD.prob; have _ := f.rxJitterLaw_prob h
  have hind := indepFun_rxJitter_parts hD h hτ hτ_cd
  exact measure_wiredArqTrig_inter_redrawnSup_le hD p la b sp (f.rxJitterRate_nonneg h)
    ((measurable_pi_apply h).comp measurable_draw_rxJitterCount)
    ((measurable_pi_apply h).comp measurable_draw_rxJitterLevel)
    (episodeProcess_of_isEpisodePath (f.rxJitterRate_nonneg h) (hD.rxJitterCount_law h))
    (hD.rxJitterLevel_law h) hind.1 (fun c d => maskDraw_rxJitterCount c d h)
    (fun c d => maskDraw_rxJitterLevel c d h) (fun d => eraseOutage_rxJitterCount m.sender j h d)
    (fun d => eraseOutage_rxJitterLevel m.sender j h d) hτ hτ_cd hind.2 hW htail

private theorem measure_wiredBadDropBacklog_le (hD : Prior m f P D) (p : ProtocolParams ℝ)
    (la : ℕ+) {j : H} (b : ℕ) (sp : WiredArqSpecs m f j) :
    P {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ wiredBadDropBacklog f j b}
      ≤ ENNReal.ofReal (f.lossProbability m.sender j
          * (sp.epF.hostTx.load + sp.epF.linkPause.load)) := by
  have _ := hD.prob
  have _ : Countable (Lex (ℕ × ℕ)) := inferInstanceAs (Countable (ℕ × ℕ))
  let hσ := adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p
  let x₀ := (handoverRule f p j b).message hσ m f la (handoverRule_decided f p j b)
  have hcov : {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ wiredBadDropBacklog f j b}
      ⊆ {ω | D ω ∈ wiredBadDropBacklog f j b
          ∧ D ω ∈ x₀.sentIn Set.univ {z : ℝ × Bool | z.2 = true}} := by
    rintro ω ⟨h1 | h1, h2 | h2⟩
    · exact absurd h1.1 (ne_of_gt h2)
    · exact absurd h1.2.1 (ne_of_gt h2)
    · exact ⟨Or.inl h2, h1⟩
    · exact ⟨Or.inr h2, h1⟩
  have hE_m : MaskInvariant (wiredBadDropBacklog f j b) := by
    have hm1 := measurable_backlogM_comp
      ((measurable_pi_apply m.sender).comp measurable_draw_hostPaused) (measurable_readyAtM f b)
    have hm2 := measurable_backlogM_comp ((measurable_pi_apply j).comp
      ((measurable_pi_apply m.sender).comp measurable_draw_linkPaused)) (measurable_readyAtM f b)
    refine ⟨(measurableSet_Ioi.preimage hm1).union (measurableSet_Ioi.preimage hm2), fun c d => ?_⟩
    have hr : readyAtM f b (maskDraw c d) = readyAtM f b d := by
      rw [← keepDraw_clockDev_readyAtM f b (maskDraw c d),
        keepDraw_maskDraw (fun _ _ h => h) (fun _ _ _ h => h), keepDraw_clockDev_readyAtM]
    simp only [wiredBadDropBacklog, Set.mem_ofPred_eq, hr, maskDraw_hostPaused,
      maskDraw_linkPaused]
  have hA : MeasurableSet {z : ℝ × Bool | z.2 = true} :=
    (measurableSet_singleton true).preimage measurable_snd
  have hp : drawLaw f x₀.link {z : ℝ × Bool | z.2 = true}
      ≤ ENNReal.ofReal (f.lossProbability m.sender j) := (drawLaw_dropped f x₀.link).le
  have h1 := measure_chosen_one_upper_le (S := Set.univ) hD (knownAt_sentBefore _ m f la)
    (measurable_sentBefore hσ) x₀ hA hp hE_m.1
    (fun t _ => hE_m.knownAt (knownAt_sentBefore _ m f la t))
  have hhp : P {ω | 0 < backlogM ((D ω).hostPaused m.sender) (readyAtM f b (D ω))}
      ≤ ENNReal.ofReal sp.epF.hostTx.load := by
    have hX := episodeProcess_hostPaused hD m.sender
    rw [← sp.epF.hostTx_rate, ← sp.epF.hostTx_law] at hX
    have hSm : MeasurableSet {q : Time × (Time → ℝ) | 0 < backlogM q.2 q.1} :=
      measurableSet_Ioi.preimage (measurable_backlogM_comp measurable_snd measurable_fst)
    exact measure_mem_le_of_indepFun ((measurable_readyAtM f b).comp_aemeasurable hD.aemeasurable)
      (((measurable_pi_apply m.sender).comp measurable_draw_hostPaused).comp_aemeasurable
        hD.aemeasurable)
      (indepFun_clockDev_hostPaused hD m.sender (measurable_readyAtM f b)
        (keepDraw_clockDev_readyAtM f b)) hSm fun t => sp.epF.hostTx_valid.measure_pos_le hX t
  have hlp : P {ω | 0 < backlogM ((D ω).linkPaused m.sender j) (readyAtM f b (D ω))}
      ≤ ENNReal.ofReal sp.epF.linkPause.load := by
    have hX := episodeProcess_linkPaused hD m.sender j
    rw [← sp.epF.linkPause_rate, ← sp.epF.linkPause_law] at hX
    have hSm : MeasurableSet {q : Time × (Time → ℝ) | 0 < backlogM q.2 q.1} :=
      measurableSet_Ioi.preimage (measurable_backlogM_comp measurable_snd measurable_fst)
    exact measure_mem_le_of_indepFun ((measurable_readyAtM f b).comp_aemeasurable hD.aemeasurable)
      (((measurable_pi_apply j).comp ((measurable_pi_apply m.sender).comp
        measurable_draw_linkPaused)).comp_aemeasurable hD.aemeasurable)
      (indepFun_clockDev_linkPaused hD m.sender j (measurable_readyAtM f b)
        (keepDraw_clockDev_readyAtM f b)) hSm fun t => sp.epF.linkPause_valid.measure_pos_le hX t
  have hE_le : P {ω | D ω ∈ wiredBadDropBacklog f j b}
      ≤ ENNReal.ofReal (sp.epF.hostTx.load + sp.epF.linkPause.load) := by
    rw [ENNReal.ofReal_add sp.epF.hostTx_valid.load_nonneg sp.epF.linkPause_valid.load_nonneg]
    exact (measure_union_le _ _).trans (add_le_add hhp hlp)
  refine (measure_mono hcov).trans (h1.trans ((mul_le_mul' hE_le le_rfl).trans_eq ?_))
  rw [mul_comm, ← ENNReal.ofReal_mul (f.lossProbability_nonneg m.sender j)]

private theorem measure_wiredBadEpClauses_le (hD : Prior m f P D) (p : ProtocolParams ℝ)
    (la : ℕ+) {j : H} {L : ℝ} (b : ℕ) (pl : WiredArqPlan m f p j L)
    (sp : WiredArqSpecs m f j) (bud : WiredArqProbBudget pl sp) :
    P {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ wiredBadEpClauses pl b}
      ≤ (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
        * ENNReal.ofReal (sp.epF.hostTx.rate * pl.t_retx_hi_off
          + sp.epF.linkPause.rate * pl.t_retx_hi_off
          + (sp.epF.hostRx.load + sp.epF.hostRx.rate * L)
          + (pl.N_t : ℝ) * (sp.lpR.load + sp.outR.load)) := by
  have _ := hD.prob
  have hX_hp0 := episodeProcess_hostPaused hD m.sender
  rw [← sp.epF.hostTx_rate, ← sp.epF.hostTx_law] at hX_hp0
  have hX_lp0 := episodeProcess_linkPaused hD m.sender j
  rw [← sp.epF.linkPause_rate, ← sp.epF.linkPause_law] at hX_lp0
  have hX_hpj := episodeProcess_hostPaused hD j
  rw [← sp.epF.hostRx_rate, ← sp.epF.hostRx_law] at hX_hpj
  have hX_lpR := episodeProcess_linkPaused hD j m.sender
  rw [← sp.hlpR_r, ← sp.hlpR_l] at hX_lpR
  have hX_outR := episodeProcess_outage hD j m.sender
  rw [← sp.houtR_r, ← sp.houtR_l] at hX_outR
  have ht1 := measure_wiredArqTrig_inter_epInc_pos_le hD p la b sp sp.epF.hostTx_valid
    ((measurable_pi_apply m.sender).comp measurable_draw_hostPaused) hX_hp0
    (fun c d => maskDraw_hostPaused c d m.sender) (fun d => eraseOutage_hostPaused m.sender j _ d)
    (measurable_readyAtM f b) (keepDraw_clockDev_readyAtM f b)
    (indepFun_clockDev_hostPaused hD m.sender (measurable_readyAtM f b)
      (keepDraw_clockDev_readyAtM f b)) bud.ht_retx_nn
  have ht2 := measure_wiredArqTrig_inter_epInc_pos_le hD p la b sp sp.epF.linkPause_valid
    ((measurable_pi_apply j).comp ((measurable_pi_apply m.sender).comp measurable_draw_linkPaused))
    hX_lp0 (fun c d => maskDraw_linkPaused c d m.sender j)
    (fun d => eraseOutage_linkPaused m.sender j m.sender j d) (measurable_readyAtM f b)
    (keepDraw_clockDev_readyAtM f b)
    (indepFun_clockDev_linkPaused hD m.sender j (measurable_readyAtM f b)
      (keepDraw_clockDev_readyAtM f b)) bud.ht_retx_nn
  have ht3a := measure_wiredArqTrig_inter_epBacklog_pos_le hD p la b sp sp.epF.hostRx_valid
    ((measurable_pi_apply j).comp measurable_draw_hostPaused) hX_hpj
    (fun c d => maskDraw_hostPaused c d j) (fun d => eraseOutage_hostPaused m.sender j j d)
    (measurable_readyAtM f b) (keepDraw_clockDev_readyAtM f b)
    (indepFun_clockDev_hostPaused hD j (measurable_readyAtM f b) (keepDraw_clockDev_readyAtM f b))
  have ht3b := measure_wiredArqTrig_inter_epInc_pos_le hD p la b sp sp.epF.hostRx_valid
    ((measurable_pi_apply j).comp measurable_draw_hostPaused) hX_hpj
    (fun c d => maskDraw_hostPaused c d j) (fun d => eraseOutage_hostPaused m.sender j j d)
    (measurable_readyAtM f b) (keepDraw_clockDev_readyAtM f b)
    (indepFun_clockDev_hostPaused hD j (measurable_readyAtM f b) (keepDraw_clockDev_readyAtM f b))
    bud.hL_nn
  have ht4 : ∀ k : Fin pl.N_t,
      P {ω | D ω ∈ wiredArqTrig f p la j b
          ∧ (0 < backlogM ((D ω).linkPaused j m.sender) (pl.gridTime b (k.val : ℤ) (D ω))
            ∨ 0 < backlogM ((D ω).outage j m.sender) (pl.gridTime b (k.val : ℤ) (D ω)))}
        ≤ (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
          * ENNReal.ofReal (sp.lpR.load + sp.outR.load) := fun k => by
    have h4a := measure_wiredArqTrig_inter_epBacklog_pos_le hD p la b sp sp.hlpR
      ((measurable_pi_apply m.sender).comp ((measurable_pi_apply j).comp
        measurable_draw_linkPaused)) hX_lpR
      (fun c d => maskDraw_linkPaused c d j m.sender)
      (fun d => eraseOutage_linkPaused m.sender j j m.sender d)
      (pl.measurable_gridTime b (k.val : ℤ)) (pl.gridTime_keepDraw_clockDev b (k.val : ℤ))
      (indepFun_clockDev_linkPaused hD j m.sender (pl.measurable_gridTime b (k.val : ℤ))
        (pl.gridTime_keepDraw_clockDev b (k.val : ℤ)))
    have h4b := measure_wiredArqTrig_inter_epBacklog_pos_le hD p la b sp sp.houtR
      ((measurable_pi_apply m.sender).comp ((measurable_pi_apply j).comp measurable_draw_outage))
      hX_outR (fun c d => maskDraw_outage c d j m.sender)
      (fun d => eraseOutage_outage_ne m.sender j j m.sender (Or.inl sp.hne) d)
      (pl.measurable_gridTime b (k.val : ℤ)) (pl.gridTime_keepDraw_clockDev b (k.val : ℤ))
      (indepFun_clockDev_outage hD j m.sender (pl.measurable_gridTime b (k.val : ℤ))
        (pl.gridTime_keepDraw_clockDev b (k.val : ℤ)))
    have hsub : {ω | D ω ∈ wiredArqTrig f p la j b
          ∧ (0 < backlogM ((D ω).linkPaused j m.sender) (pl.gridTime b (k.val : ℤ) (D ω))
            ∨ 0 < backlogM ((D ω).outage j m.sender) (pl.gridTime b (k.val : ℤ) (D ω)))}
        ⊆ {ω | D ω ∈ wiredArqTrig f p la j b
            ∧ 0 < backlogM ((D ω).linkPaused j m.sender) (pl.gridTime b (k.val : ℤ) (D ω))}
          ∪ {ω | D ω ∈ wiredArqTrig f p la j b
            ∧ 0 < backlogM ((D ω).outage j m.sender) (pl.gridTime b (k.val : ℤ) (D ω))} := by
      rintro ω ⟨h, h' | h'⟩; exact Or.inl ⟨h, h'⟩; exact Or.inr ⟨h, h'⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add h4a h4b).trans ?_))
    rw [← mul_add, ← ENNReal.ofReal_add sp.hlpR.load_nonneg sp.houtR.load_nonneg]
  have hsub : {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ wiredBadEpClauses pl b}
      ⊆ ({ω | D ω ∈ wiredArqTrig f p la j b
            ∧ 0 < valueAfter ((D ω).hostPaused m.sender) (readyAtM f b (D ω) + pl.t_retx_hi_off)
              - valueAfter ((D ω).hostPaused m.sender) (readyAtM f b (D ω))}
        ∪ {ω | D ω ∈ wiredArqTrig f p la j b
            ∧ 0 < valueAfter ((D ω).linkPaused m.sender j) (readyAtM f b (D ω) + pl.t_retx_hi_off)
              - valueAfter ((D ω).linkPaused m.sender j) (readyAtM f b (D ω))})
        ∪ ({ω | D ω ∈ wiredArqTrig f p la j b
              ∧ 0 < backlogM ((D ω).hostPaused j) (readyAtM f b (D ω))}
          ∪ {ω | D ω ∈ wiredArqTrig f p la j b
              ∧ 0 < valueAfter ((D ω).hostPaused j) (readyAtM f b (D ω) + L)
                - valueAfter ((D ω).hostPaused j) (readyAtM f b (D ω))})
        ∪ ⋃ k : Fin pl.N_t, {ω | D ω ∈ wiredArqTrig f p la j b
            ∧ (0 < backlogM ((D ω).linkPaused j m.sender) (pl.gridTime b (k.val : ℤ) (D ω))
              ∨ 0 < backlogM ((D ω).outage j m.sender) (pl.gridTime b (k.val : ℤ) (D ω)))} := by
    rintro ω ⟨htr, ((h | h) | (h | h)) | h⟩
    · exact Or.inl (Or.inl (Or.inl ⟨htr, h⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨htr, h⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨htr, h⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨htr, h⟩))
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 h; exact Or.inr (Set.mem_iUnion.2 ⟨k, htr, hk⟩)
  have ht4_sum : P (⋃ k : Fin pl.N_t, {ω | D ω ∈ wiredArqTrig f p la j b
        ∧ (0 < backlogM ((D ω).linkPaused j m.sender) (pl.gridTime b (k.val : ℤ) (D ω))
          ∨ 0 < backlogM ((D ω).outage j m.sender) (pl.gridTime b (k.val : ℤ) (D ω)))})
      ≤ (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
        * ENNReal.ofReal ((pl.N_t : ℝ) * (sp.lpR.load + sp.outR.load)) := by
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun k _ => ht4 k).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm]
    refine mul_le_mul' le_rfl ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hn1 : 0 ≤ sp.epF.hostTx.rate * pl.t_retx_hi_off :=
    mul_nonneg sp.epF.hostTx_valid.rate_nonneg bud.ht_retx_nn
  have hn2 : 0 ≤ sp.epF.linkPause.rate * pl.t_retx_hi_off :=
    mul_nonneg sp.epF.linkPause_valid.rate_nonneg bud.ht_retx_nn
  have hn3 : 0 ≤ sp.epF.hostRx.load + sp.epF.hostRx.rate * L :=
    add_nonneg sp.epF.hostRx_valid.load_nonneg
      (mul_nonneg sp.epF.hostRx_valid.rate_nonneg bud.hL_nn)
  have hn4 : 0 ≤ (pl.N_t : ℝ) * (sp.lpR.load + sp.outR.load) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg sp.hlpR.load_nonneg sp.houtR.load_nonneg)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add ht1 ht2))
      ((measure_union_le _ _).trans (add_le_add ht3a ht3b)))) ht4_sum |>.trans_eq ?_))
  rw [← mul_add, ← mul_add, ← mul_add, ← mul_add,
    ← ENNReal.ofReal_add hn1 hn2,
    ← ENNReal.ofReal_add sp.epF.hostRx_valid.load_nonneg
      (mul_nonneg sp.epF.hostRx_valid.rate_nonneg bud.hL_nn),
    ← ENNReal.ofReal_add (add_nonneg hn1 hn2) hn3,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg hn1 hn2) hn3) hn4]

private theorem measure_wiredBadTrigOk_le (hD : Prior m f P D) (p : ProtocolParams ℝ)
    (la : ℕ+) {j : H} {L : ℝ} (b : ℕ) (pl : WiredArqPlan m f p j L)
    (sp : WiredArqSpecs m f j) (bud : WiredArqProbBudget pl sp) :
    P {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ wiredBadTrigOk pl sp bud la b}
      ≤ (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
        * ENNReal.ofReal (f.lossProbability m.sender j + sp.jbF.txTail bud.b_tx_tr
          + staircaseStep bud.m_op_tr sp.jbF.ownTail sp.jbF.pktTail bud.b_op_tr
          + (1 + f.rxJitterRate j * (f.roundTrip m.sender j + bud.b_tx_tr + bud.b_op_tr))
              * sp.jbF.rxTail bud.b_rx_tr) := by
  have _ := hD.prob
  let tTr := readyAtM f (b + pl.k_trig)
  let rTr := handoverRule f p j (b + pl.k_trig)
  let W_rx := f.roundTrip m.sender j + bud.b_tx_tr + bud.b_op_tr
  have hW_nn : 0 ≤ W_rx := by
    have := (f.roundTrip_pos m.sender j).le; linarith [bud.hb_tx_tr, bud.hb_op_tr]
  have hdis : (handoverRule f p j b).host ≠ rTr.host ∨ (handoverRule f p j b).dest ≠ rTr.dest
      ∨ Disjoint (handoverRule f p j b).content rTr.content := by
    right; right; refine Set.disjoint_left.2 fun x h1 h2 => ?_
    obtain ⟨⟨_, _, _, _, h1'⟩, -⟩ := h1; obtain ⟨⟨_, _, _, _, h2'⟩, -⟩ := h2
    rw [h1'] at h2'; injection h2' with hb_eq; have := pl.hk_trig; omega
  have h1 : P {ω | D ω ∈ wiredArqTrig f p la j b
        ∧ D ω ∈ (rTr.message (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p)
            m f la (handoverRule_decided f p j (b + pl.k_trig))).sentIn Set.univ
              {z : ℝ × Bool | z.2 = true}}
      ≤ (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
        * ENNReal.ofReal (f.lossProbability m.sender j) := by
    have h := measure_wiredArqTrig_inter_rule_le hD p la j b sp.houtF sp.houtF_r sp.houtF_l
      (E := Set.univ) ⟨MeasurableSet.univ, fun _ _ => Iff.rfl⟩ (fun _ => Iff.rfl)
      rTr (handoverRule_decided f p j (b + pl.k_trig)) hdis
      (A := {z : ℝ × Bool | z.2 = true}) ((measurableSet_singleton true).preimage measurable_snd)
      (drawLaw_dropped f (rTr.host, rTr.dest)).le
    simpa only [rTr, handoverRule, freshOwnRule, Set.mem_univ, true_and, Set.ofPred_true,
      measure_univ, one_mul] using h
  have h2 := measure_wiredArqTrig_inter_txSup_le hD p la b sp m.sender
    (measurable_readyAtM f (b + pl.k_trig)) (keepDraw_clockDev_readyAtM f (b + pl.k_trig))
    le_rfl (sp.jbF.tx_le _ bud.hb_tx_tr)
  simp only [mul_zero, add_zero, one_mul] at h2
  have h3 := measure_wiredArqTrig_inter_own_pkt_staircase_le hD p la j b sp.houtF sp.houtF_r
    sp.houtF_l (measurable_readyAtM f (b + pl.k_trig))
    (keepDraw_clockDev_readyAtM f (b + pl.k_trig)) rTr ⟨rfl, rfl⟩
    (handoverRule_decided f p j (b + pl.k_trig)) hdis sp.jbF bud.hm_op_tr bud.hb_op_tr
  have h4 := measure_wiredArqTrig_inter_rxSup_le hD p la b sp j
    (measurable_readyAtM f (b + pl.k_trig)) (keepDraw_clockDev_readyAtM f (b + pl.k_trig))
    hW_nn (sp.jbF.rx_le _ bud.hb_rx_tr)
  have hsub : {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ wiredBadTrigOk pl sp bud la b}
      ⊆ ({ω | D ω ∈ wiredArqTrig f p la j b
            ∧ D ω ∈ (rTr.message (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p)
                m f la (handoverRule_decided f p j (b + pl.k_trig))).sentIn Set.univ
                  {z : ℝ × Bool | z.2 = true}}
        ∪ {ω | D ω ∈ wiredArqTrig f p la j b
            ∧ D ω ∈ redrawnSupSet (fun d => d.txJitterCount m.sender)
                (fun d => d.txJitterLevel m.sender) tTr 0 bud.b_tx_tr})
        ∪ ({ω | D ω ∈ wiredArqTrig f p la j b
            ∧ (∃ t, D ω ∈ rTr.firstAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t)
            ∧ bud.b_op_tr < (D ω).jitter m.sender j (tTr (D ω))
                + (D ω).pktJitter m.sender j
                    (rTr.number (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la (D ω))}
        ∪ {ω | D ω ∈ wiredArqTrig f p la j b
            ∧ D ω ∈ redrawnSupSet (fun d => d.rxJitterCount j)
                (fun d => d.rxJitterLevel j) tTr W_rx bud.b_rx_tr}) := by
    rintro ω ⟨htr, ((h | h) | h) | h⟩
    · exact Or.inl (Or.inl ⟨htr, h⟩)
    · exact Or.inl (Or.inr ⟨htr, h⟩)
    · exact Or.inr (Or.inl ⟨htr, h.1, h.2⟩)
    · exact Or.inr (Or.inr ⟨htr, h⟩)
  have hn1 := f.lossProbability_nonneg m.sender j
  have hn2 := sp.jbF.tx_nonneg _ bud.hb_tx_tr
  have hn3 := staircaseStep_nonneg (m := bud.m_op_tr) bud.hb_op_tr
    (fun _ hx => sp.jbF.own_nonneg _ hx) (fun _ hy => sp.jbF.pkt_nonneg _ hy)
  have hn4 : 0 ≤ (1 + f.rxJitterRate j * W_rx) * sp.jbF.rxTail bud.b_rx_tr :=
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg (f.rxJitterRate_nonneg j) hW_nn))
      (sp.jbF.rx_nonneg _ bud.hb_rx_tr)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add h1 h2))
    ((measure_union_le _ _).trans (add_le_add h3 h4)) |>.trans_eq ?_))
  rw [← mul_add, ← mul_add, ← mul_add, ← ENNReal.ofReal_add hn1 hn2,
    ← ENNReal.ofReal_add hn3 hn4, ← ENNReal.ofReal_add (add_nonneg hn1 hn2) (add_nonneg hn3 hn4)]
  congr 2; ring

private theorem measure_wiredBadRetxOk_le (hD : Prior m f P D) (p : ProtocolParams ℝ)
    (la : ℕ+) {j : H} {L : ℝ} (b : ℕ) (pl : WiredArqPlan m f p j L)
    (sp : WiredArqSpecs m f j) (bud : WiredArqProbBudget pl sp) :
    let n_mid : ℕ := if 3 ≤ pl.N_t then pl.M_abs else 0
    P {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ wiredBadRetxOk pl sp bud la b}
      ≤ (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
        * ENNReal.ofReal ((1 + (n_mid : ℝ))
              * (f.lossProbability m.sender j + sp.jbF.pktTail bud.b_pkt_rx)
          + (1 + f.txJitterRate m.sender * pl.t_retx_hi_off) * sp.jbF.txTail bud.b_tx_rx
          + (1 + f.jitterRate m.sender j * pl.t_retx_hi_off) * sp.jbF.ownTail bud.b_own_rx
          + (1 + f.rxJitterRate j * L) * sp.jbF.rxTail bud.b_rx_rx) := by
  have _ := hD.prob
  intro n_mid
  let A : Set (ℝ × Bool) := {z : ℝ × Bool | z.2 = true ∨ bud.b_pkt_rx < z.1}
  have hAm : MeasurableSet A :=
    ((measurableSet_singleton true).preimage measurable_snd).union
      (measurableSet_Ioi.preimage measurable_fst)
  have hAp : drawLaw f (m.sender, j) A
      ≤ ENNReal.ofReal (f.lossProbability m.sender j + sp.jbF.pktTail bud.b_pkt_rx) :=
    drawLaw_drop_or_pkt_le m.sender j (sp.jbF.pkt_le _ bud.hb_pkt_rx)
      (sp.jbF.pkt_nonneg _ bud.hb_pkt_rx)
  have hdis_retx : ∀ (s : ℕ) (t1 t2 : Draw H R → ℝ),
      (handoverRule f p j b).host
        ≠ (retxBlockRule p (ToldConfig.ofTold m).capBlock m.sender j s t1 t2).host
      ∨ (handoverRule f p j b).dest
        ≠ (retxBlockRule p (ToldConfig.ofTold m).capBlock m.sender j s t1 t2).dest
      ∨ Disjoint (handoverRule f p j b).content
          (retxBlockRule p (ToldConfig.ofTold m).capBlock m.sender j s t1 t2).content := by
    intro s t1 t2; right; right; refine Set.disjoint_left.2 fun x h1 h2 => ?_
    obtain ⟨⟨_, _, _, _, h1'⟩, -⟩ := h1; obtain ⟨⟨_, _, _, _, h2'⟩, -⟩ := h2
    rw [h1'] at h2'; injection h2' with _ _ _ _ htf; exact Bool.noConfusion htf
  have h1 : P {ω | D ω ∈ wiredArqTrig f p la j b
        ∧ D ω ∈ ((wiredRetxBRule pl b).message
            (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p)
            m f la (wiredRetxBRule_decided pl b)).sentIn Set.univ A}
      ≤ (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
        * ENNReal.ofReal (f.lossProbability m.sender j + sp.jbF.pktTail bud.b_pkt_rx) := by
    have h := measure_wiredArqTrig_inter_rule_le hD p la j b sp.houtF sp.houtF_r sp.houtF_l
      (E := Set.univ) ⟨MeasurableSet.univ, fun _ _ => Iff.rfl⟩ (fun _ => Iff.rfl)
      (wiredRetxBRule pl b) (wiredRetxBRule_decided pl b) (hdis_retx b _ _) hAm hAp
    simpa only [Set.mem_univ, true_and, Set.ofPred_true, measure_univ, one_mul] using h
  have h2 : P {ω | D ω ∈ wiredArqTrig f p la j b
        ∧ D ω ∈ (if 3 ≤ pl.N_t then
          ⋃ s ∈ Finset.Ico (b - pl.M_abs) b,
            ((wiredRetxMidRule pl b s).message
              (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p)
              m f la (wiredRetxMidRule_decided pl b s)).sentIn Set.univ A
        else ∅)}
      ≤ (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
        * ENNReal.ofReal ((n_mid : ℝ)
            * (f.lossProbability m.sender j + sp.jbF.pktTail bud.b_pkt_rx)) := by
    by_cases h3 : 3 ≤ pl.N_t
    · simp only [n_mid, h3, ↓reduceIte]
      have hsub_u : {ω | D ω ∈ wiredArqTrig f p la j b
            ∧ D ω ∈ ⋃ s ∈ Finset.Ico (b - pl.M_abs) b,
              ((wiredRetxMidRule pl b s).message
                (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p)
                m f la (wiredRetxMidRule_decided pl b s)).sentIn Set.univ A}
          ⊆ ⋃ s ∈ Finset.Ico (b - pl.M_abs) b, {ω | D ω ∈ wiredArqTrig f p la j b
              ∧ D ω ∈ ((wiredRetxMidRule pl b s).message
                (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p)
                m f la (wiredRetxMidRule_decided pl b s)).sentIn Set.univ A} := by
        rintro ω ⟨htr, hmem⟩
        obtain ⟨s, hs, hms⟩ := Set.mem_iUnion₂.1 hmem
        exact Set.mem_iUnion₂.2 ⟨s, hs, htr, hms⟩
      refine (measure_mono hsub_u).trans ((measure_biUnion_finset_le _ _).trans ?_)
      have heach : ∀ s ∈ Finset.Ico (b - pl.M_abs) b,
          P {ω | D ω ∈ wiredArqTrig f p la j b
              ∧ D ω ∈ ((wiredRetxMidRule pl b s).message
                (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p)
                m f la (wiredRetxMidRule_decided pl b s)).sentIn Set.univ A}
            ≤ (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
              * ENNReal.ofReal (f.lossProbability m.sender j + sp.jbF.pktTail bud.b_pkt_rx) := by
        intro s _
        have h := measure_wiredArqTrig_inter_rule_le hD p la j b sp.houtF sp.houtF_r sp.houtF_l
          (E := Set.univ) ⟨MeasurableSet.univ, fun _ _ => Iff.rfl⟩ (fun _ => Iff.rfl)
          (wiredRetxMidRule pl b s) (wiredRetxMidRule_decided pl b s) (hdis_retx s _ _) hAm hAp
        simpa only [Set.mem_univ, true_and, Set.ofPred_true, measure_univ, one_mul] using h
      refine (Finset.sum_le_sum heach).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm]
      refine mul_le_mul' le_rfl ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_
        (add_nonneg (f.lossProbability_nonneg m.sender j) (sp.jbF.pkt_nonneg _ bud.hb_pkt_rx)))
      rw [Nat.card_Ico]; exact_mod_cast (show b - (b - pl.M_abs) ≤ pl.M_abs by omega)
    · simp only [n_mid, h3, ↓reduceIte, Set.mem_empty_iff_false, and_false, Set.ofPred_false,
        measure_empty]
      exact bot_le
  have h3 := measure_wiredArqTrig_inter_txSup_le hD p la b sp m.sender (measurable_readyAtM f b)
    (keepDraw_clockDev_readyAtM f b) bud.ht_retx_nn (sp.jbF.tx_le _ bud.hb_tx_rx)
  have h4 := measure_wiredArqTrig_inter_ownSup_le hD p la b sp m.sender j (measurable_readyAtM f b)
    (keepDraw_clockDev_readyAtM f b) bud.ht_retx_nn (sp.jbF.own_le _ bud.hb_own_rx)
  have h5 := measure_wiredArqTrig_inter_rxSup_le hD p la b sp j (measurable_readyAtM f b)
    (keepDraw_clockDev_readyAtM f b) bud.hL_nn (sp.jbF.rx_le _ bud.hb_rx_rx)
  have hsub : {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ wiredBadRetxOk pl sp bud la b}
      ⊆ ({ω | D ω ∈ wiredArqTrig f p la j b
            ∧ D ω ∈ ((wiredRetxBRule pl b).message
                (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p)
                m f la (wiredRetxBRule_decided pl b)).sentIn Set.univ A}
        ∪ {ω | D ω ∈ wiredArqTrig f p la j b
            ∧ D ω ∈ (if 3 ≤ pl.N_t then
              ⋃ s ∈ Finset.Ico (b - pl.M_abs) b,
                ((wiredRetxMidRule pl b s).message
                  (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p)
                  m f la (wiredRetxMidRule_decided pl b s)).sentIn Set.univ A
            else ∅)})
        ∪ ({ω | D ω ∈ wiredArqTrig f p la j b
            ∧ D ω ∈ redrawnSupSet (fun d => d.txJitterCount m.sender)
                (fun d => d.txJitterLevel m.sender) (readyAtM f b) pl.t_retx_hi_off bud.b_tx_rx}
        ∪ ({ω | D ω ∈ wiredArqTrig f p la j b
            ∧ D ω ∈ redrawnSupSet (fun d => d.jitterCount m.sender j)
                (fun d => d.jitterLevel m.sender j) (readyAtM f b) pl.t_retx_hi_off bud.b_own_rx}
        ∪ {ω | D ω ∈ wiredArqTrig f p la j b
            ∧ D ω ∈ redrawnSupSet (fun d => d.rxJitterCount j)
                (fun d => d.rxJitterLevel j) (readyAtM f b) L bud.b_rx_rx})) := by
    rintro ω ⟨htr, (((h | h) | h) | h) | h⟩
    · exact Or.inl (Or.inl ⟨htr, h⟩)
    · exact Or.inl (Or.inr ⟨htr, h⟩)
    · exact Or.inr (Or.inl ⟨htr, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨htr, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨htr, h⟩))
  have hnA : 0 ≤ f.lossProbability m.sender j + sp.jbF.pktTail bud.b_pkt_rx :=
    add_nonneg (f.lossProbability_nonneg m.sender j) (sp.jbF.pkt_nonneg _ bud.hb_pkt_rx)
  have hn12 : 0 ≤ (1 + (n_mid : ℝ))
      * (f.lossProbability m.sender j + sp.jbF.pktTail bud.b_pkt_rx) :=
    mul_nonneg (by positivity) hnA
  have hn3 : 0 ≤ (1 + f.txJitterRate m.sender * pl.t_retx_hi_off) * sp.jbF.txTail bud.b_tx_rx :=
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg (f.txJitterRate_nonneg _) bud.ht_retx_nn))
      (sp.jbF.tx_nonneg _ bud.hb_tx_rx)
  have hn4 : 0 ≤ (1 + f.jitterRate m.sender j * pl.t_retx_hi_off) * sp.jbF.ownTail bud.b_own_rx :=
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg (f.jitterRate_pos _ _).le bud.ht_retx_nn))
      (sp.jbF.own_nonneg _ bud.hb_own_rx)
  have hn5 : 0 ≤ (1 + f.rxJitterRate j * L) * sp.jbF.rxTail bud.b_rx_rx :=
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg (f.rxJitterRate_nonneg _) bud.hL_nn))
      (sp.jbF.rx_nonneg _ bud.hb_rx_rx)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add h1 h2))
    ((measure_union_le _ _).trans (add_le_add h3 ((measure_union_le _ _).trans
      (add_le_add h4 h5)))) |>.trans_eq ?_))
  rw [← mul_add, ← mul_add, ← mul_add, ← mul_add,
    ← ENNReal.ofReal_add hnA (mul_nonneg (Nat.cast_nonneg _) hnA),
    show (f.lossProbability m.sender j + sp.jbF.pktTail bud.b_pkt_rx)
        + (n_mid : ℝ) * (f.lossProbability m.sender j + sp.jbF.pktTail bud.b_pkt_rx)
      = (1 + (n_mid : ℝ)) * (f.lossProbability m.sender j + sp.jbF.pktTail bud.b_pkt_rx) by ring,
    ← ENNReal.ofReal_add hn4 hn5, ← ENNReal.ofReal_add hn3 (add_nonneg hn4 hn5),
    ← ENNReal.ofReal_add hn12 (add_nonneg hn3 (add_nonneg hn4 hn5))]
  congr 2; ring

private theorem measure_wiredBadRevOk_le (hD : Prior m f P D) (p : ProtocolParams ℝ)
    (la : ℕ+) {j : H} {L : ℝ} (b : ℕ) (pl : WiredArqPlan m f p j L)
    (sp : WiredArqSpecs m f j) (bud : WiredArqProbBudget pl sp) :
    P {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ wiredBadRevOk pl sp bud la b}
      ≤ (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
        * ENNReal.ofReal ((pl.N_t : ℝ) * (f.lossProbability j m.sender + sp.jbR.txTail bud.b_tx_rev
          + staircaseStep bud.m_op_rev sp.jbR.ownTail sp.jbR.pktTail bud.b_op_rev
          + (1 + f.rxJitterRate m.sender * (f.roundTrip j m.sender + bud.b_tx_rev + bud.b_op_rev))
              * sp.jbR.rxTail bud.b_rx_rev)) := by
  have _ := hD.prob
  let W_rx := f.roundTrip j m.sender + bud.b_tx_rev + bud.b_op_rev
  have hW_nn : 0 ≤ W_rx := by
    have := (f.roundTrip_pos j m.sender).le; linarith [bud.hb_tx_rev, bud.hb_op_rev]
  have heach : ∀ k : Fin pl.N_t,
      P {ω | D ω ∈ wiredArqTrig f p la j b
          ∧ let r := gridFbRule (m := m) p j (fun d' => pl.z0 b d' + (k.val : ℤ))
            let uk := pl.gridTime b (k.val : ℤ)
            D ω ∈ (r.message (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p)
                m f la (gridFbRule_decided p j ((pl.measurable_z0 b).add_const _)
                  (fun c d => by simp only [pl.z0_maskDraw]))).sentIn Set.univ
                    {z : ℝ × Bool | z.2 = true}
              ∪ redrawnSupSet (fun d => d.txJitterCount j) (fun d => d.txJitterLevel j)
                  uk 0 bud.b_tx_rev
              ∪ {d | (∃ t, d ∈ r.firstAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t)
                  ∧ bud.b_op_rev < d.jitter j m.sender (uk d)
                      + d.pktJitter j m.sender
                          (r.number (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la d)}
              ∪ redrawnSupSet (fun d => d.rxJitterCount m.sender)
                  (fun d => d.rxJitterLevel m.sender) uk W_rx bud.b_rx_rev}
        ≤ (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
          * ENNReal.ofReal (f.lossProbability j m.sender + sp.jbR.txTail bud.b_tx_rev
            + staircaseStep bud.m_op_rev sp.jbR.ownTail sp.jbR.pktTail bud.b_op_rev
            + (1 + f.rxJitterRate m.sender * W_rx) * sp.jbR.rxTail bud.b_rx_rev) := fun k => by
    let r := gridFbRule (m := m) p j (fun d' => pl.z0 b d' + (k.val : ℤ))
    let uk := pl.gridTime b (k.val : ℤ)
    have hr_dec := gridFbRule_decided (m := m) p j ((pl.measurable_z0 b).add_const (k.val : ℤ))
      (fun c d => by simp only [pl.z0_maskDraw])
    have hdis : (handoverRule f p j b).host ≠ r.host ∨ (handoverRule f p j b).dest ≠ r.dest
        ∨ Disjoint (handoverRule f p j b).content r.content := Or.inl sp.hne.symm
    have h1 : P {ω | D ω ∈ wiredArqTrig f p la j b
          ∧ D ω ∈ (r.message (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p)
              m f la hr_dec).sentIn Set.univ {z : ℝ × Bool | z.2 = true}}
        ≤ (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
          * ENNReal.ofReal (f.lossProbability j m.sender) := by
      have h := measure_wiredArqTrig_inter_rule_le hD p la j b sp.houtF sp.houtF_r sp.houtF_l
        (E := Set.univ) ⟨MeasurableSet.univ, fun _ _ => Iff.rfl⟩ (fun _ => Iff.rfl) r hr_dec hdis
        (A := {z : ℝ × Bool | z.2 = true}) ((measurableSet_singleton true).preimage measurable_snd)
        (drawLaw_dropped f (r.host, r.dest)).le
      simpa only [r, gridFbRule, feedbackTickRule, Set.mem_univ, true_and, Set.ofPred_true,
        measure_univ, one_mul] using h
    have h2 := measure_wiredArqTrig_inter_txSup_le hD p la b sp j
      (pl.measurable_gridTime b (k.val : ℤ)) (pl.gridTime_keepDraw_clockDev b (k.val : ℤ))
      le_rfl (sp.jbR.tx_le _ bud.hb_tx_rev)
    simp only [mul_zero, add_zero, one_mul] at h2
    have h3 := measure_wiredArqTrig_inter_own_pkt_staircase_le hD p la j b sp.houtF sp.houtF_r
      sp.houtF_l (pl.measurable_gridTime b (k.val : ℤ))
      (pl.gridTime_keepDraw_clockDev b (k.val : ℤ)) r ⟨rfl, rfl⟩
      hr_dec hdis sp.jbR bud.hm_op_rev bud.hb_op_rev
    have h4 := measure_wiredArqTrig_inter_rxSup_le hD p la b sp m.sender
      (pl.measurable_gridTime b (k.val : ℤ)) (pl.gridTime_keepDraw_clockDev b (k.val : ℤ)) hW_nn
      (sp.jbR.rx_le _ bud.hb_rx_rev)
    have hsub : {ω | D ω ∈ wiredArqTrig f p la j b
          ∧ D ω ∈ (r.message (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p)
              m f la hr_dec).sentIn Set.univ {z : ℝ × Bool | z.2 = true}
            ∪ redrawnSupSet (fun d => d.txJitterCount j) (fun d => d.txJitterLevel j)
                uk 0 bud.b_tx_rev
            ∪ {d | (∃ t, d ∈ r.firstAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t)
                ∧ bud.b_op_rev < d.jitter j m.sender (uk d)
                    + d.pktJitter j m.sender
                        (r.number (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la d)}
            ∪ redrawnSupSet (fun d => d.rxJitterCount m.sender)
                (fun d => d.rxJitterLevel m.sender) uk W_rx bud.b_rx_rev}
        ⊆ ({ω | D ω ∈ wiredArqTrig f p la j b
              ∧ D ω ∈ (r.message (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p)
                  m f la hr_dec).sentIn Set.univ {z : ℝ × Bool | z.2 = true}}
          ∪ {ω | D ω ∈ wiredArqTrig f p la j b
              ∧ D ω ∈ redrawnSupSet (fun d => d.txJitterCount j) (fun d => d.txJitterLevel j)
                  uk 0 bud.b_tx_rev})
          ∪ ({ω | D ω ∈ wiredArqTrig f p la j b
              ∧ (∃ t, D ω ∈ r.firstAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t)
              ∧ bud.b_op_rev < (D ω).jitter j m.sender (uk (D ω))
                  + (D ω).pktJitter j m.sender
                      (r.number (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la (D ω))}
          ∪ {ω | D ω ∈ wiredArqTrig f p la j b
              ∧ D ω ∈ redrawnSupSet (fun d => d.rxJitterCount m.sender)
                  (fun d => d.rxJitterLevel m.sender) uk W_rx bud.b_rx_rev}) := by
      rintro ω ⟨htr, ((h | h) | h) | h⟩
      · exact Or.inl (Or.inl ⟨htr, h⟩)
      · exact Or.inl (Or.inr ⟨htr, h⟩)
      · exact Or.inr (Or.inl ⟨htr, h.1, h.2⟩)
      · exact Or.inr (Or.inr ⟨htr, h⟩)
    have hn1 := f.lossProbability_nonneg j m.sender
    have hn2 := sp.jbR.tx_nonneg _ bud.hb_tx_rev
    have hn3 := staircaseStep_nonneg (m := bud.m_op_rev) bud.hb_op_rev
      (fun _ hx => sp.jbR.own_nonneg _ hx) (fun _ hy => sp.jbR.pkt_nonneg _ hy)
    have hn4 : 0 ≤ (1 + f.rxJitterRate m.sender * W_rx) * sp.jbR.rxTail bud.b_rx_rev :=
      mul_nonneg (add_nonneg zero_le_one (mul_nonneg (f.rxJitterRate_nonneg _) hW_nn))
        (sp.jbR.rx_nonneg _ bud.hb_rx_rev)
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add h1 h2))
      ((measure_union_le _ _).trans (add_le_add h3 h4)) |>.trans_eq ?_))
    rw [← mul_add, ← mul_add, ← mul_add, ← ENNReal.ofReal_add hn1 hn2,
      ← ENNReal.ofReal_add hn3 hn4, ← ENNReal.ofReal_add (add_nonneg hn1 hn2) (add_nonneg hn3 hn4)]
    congr 2; ring
  have hsub : {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ wiredBadRevOk pl sp bud la b}
      ⊆ ⋃ k : Fin pl.N_t, {ω | D ω ∈ wiredArqTrig f p la j b
          ∧ let r := gridFbRule (m := m) p j (fun d' => pl.z0 b d' + (k.val : ℤ))
            let uk := pl.gridTime b (k.val : ℤ)
            D ω ∈ (r.message (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p)
                m f la (gridFbRule_decided p j ((pl.measurable_z0 b).add_const _)
                  (fun c d => by simp only [pl.z0_maskDraw]))).sentIn Set.univ
                    {z : ℝ × Bool | z.2 = true}
              ∪ redrawnSupSet (fun d => d.txJitterCount j) (fun d => d.txJitterLevel j)
                  uk 0 bud.b_tx_rev
              ∪ {d | (∃ t, d ∈ r.firstAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t)
                  ∧ bud.b_op_rev < d.jitter j m.sender (uk d)
                      + d.pktJitter j m.sender
                          (r.number (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la d)}
              ∪ redrawnSupSet (fun d => d.rxJitterCount m.sender)
                  (fun d => d.rxJitterLevel m.sender) uk W_rx bud.b_rx_rev} := by
    rintro ω ⟨htr, hmem⟩; obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hmem
    exact Set.mem_iUnion.2 ⟨k, htr, hk⟩
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans
    ((Finset.sum_le_sum fun k _ => heach k).trans ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm]
  refine mul_le_mul' le_rfl ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

private theorem measure_wiredBadPrevRev0_le (hD : Prior m f P D) (p : ProtocolParams ℝ)
    (la : ℕ+) {j : H} {L : ℝ} (b : ℕ) (pl : WiredArqPlan m f p j L)
    (sp : WiredArqSpecs m f j) (bud : WiredArqProbBudget pl sp) :
    P {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ wiredBadPrevRev0 pl sp bud la b}
      ≤ (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
        * ENNReal.ofReal (sp.epF.hostRx.load + sp.lpR.load + sp.outR.load
          + sp.epF.hostTx.load + sp.epF.hostTx.rate * (f.roundTrip j m.sender + pl.prevRevSlack 0)
          + sp.jbR.txTail bud.b_tx_p0
          + staircaseStep bud.m_p0_op sp.jbR.ownTail sp.jbR.pktTail bud.b_op_p0
          + (1 + f.rxJitterRate m.sender * (f.roundTrip j m.sender + bud.b_tx_p0 + bud.b_op_p0))
              * sp.jbR.rxTail bud.b_rx_p0) := by
  have _ := hD.prob
  let u0 := pl.gridTime b (-1)
  let r0 := gridFbRule (m := m) p j (fun d' => pl.z0 b d' + (-1))
  let W_rx := f.roundTrip j m.sender + bud.b_tx_p0 + bud.b_op_p0
  have hD0_nn : 0 ≤ pl.prevRevSlack 0 := by
    linarith [bud.hb_tx_p0, bud.hb_op_p0, bud.hb_rx_p0, bud.hsum_p0]
  have hW_hp0 : 0 ≤ f.roundTrip j m.sender + pl.prevRevSlack 0 :=
    add_nonneg (f.roundTrip_pos j m.sender).le hD0_nn
  have hW_rx : 0 ≤ W_rx := by
    have := (f.roundTrip_pos j m.sender).le; linarith [bud.hb_tx_p0, bud.hb_op_p0]
  have hX_hpj := episodeProcess_hostPaused hD j
  rw [← sp.epF.hostRx_rate, ← sp.epF.hostRx_law] at hX_hpj
  have hX_lpR := episodeProcess_linkPaused hD j m.sender
  rw [← sp.hlpR_r, ← sp.hlpR_l] at hX_lpR
  have hX_outR := episodeProcess_outage hD j m.sender
  rw [← sp.houtR_r, ← sp.houtR_l] at hX_outR
  have hX_hp0 := episodeProcess_hostPaused hD m.sender
  rw [← sp.epF.hostTx_rate, ← sp.epF.hostTx_law] at hX_hp0
  have h1 := measure_wiredArqTrig_inter_epBacklog_pos_le hD p la b sp sp.epF.hostRx_valid
    ((measurable_pi_apply j).comp measurable_draw_hostPaused) hX_hpj
    (fun c d => maskDraw_hostPaused c d j) (fun d => eraseOutage_hostPaused m.sender j j d)
    (pl.measurable_gridTime b (-1)) (pl.gridTime_keepDraw_clockDev b (-1))
    (indepFun_clockDev_hostPaused hD j (pl.measurable_gridTime b (-1))
      (pl.gridTime_keepDraw_clockDev b (-1)))
  have h2 := measure_wiredArqTrig_inter_epBacklog_pos_le hD p la b sp sp.hlpR
    ((measurable_pi_apply m.sender).comp ((measurable_pi_apply j).comp measurable_draw_linkPaused))
    hX_lpR (fun c d => maskDraw_linkPaused c d j m.sender)
    (fun d => eraseOutage_linkPaused m.sender j j m.sender d)
    (pl.measurable_gridTime b (-1)) (pl.gridTime_keepDraw_clockDev b (-1))
    (indepFun_clockDev_linkPaused hD j m.sender (pl.measurable_gridTime b (-1))
      (pl.gridTime_keepDraw_clockDev b (-1)))
  have h3 := measure_wiredArqTrig_inter_epBacklog_pos_le hD p la b sp sp.houtR
    ((measurable_pi_apply m.sender).comp ((measurable_pi_apply j).comp measurable_draw_outage))
    hX_outR (fun c d => maskDraw_outage c d j m.sender)
    (fun d => eraseOutage_outage_ne m.sender j j m.sender (Or.inl sp.hne) d)
    (pl.measurable_gridTime b (-1)) (pl.gridTime_keepDraw_clockDev b (-1))
    (indepFun_clockDev_outage hD j m.sender (pl.measurable_gridTime b (-1))
      (pl.gridTime_keepDraw_clockDev b (-1)))
  have h4 := measure_wiredArqTrig_inter_epBacklog_pos_le hD p la b sp sp.epF.hostTx_valid
    ((measurable_pi_apply m.sender).comp measurable_draw_hostPaused) hX_hp0
    (fun c d => maskDraw_hostPaused c d m.sender)
    (fun d => eraseOutage_hostPaused m.sender j m.sender d)
    (pl.measurable_gridTime b (-1)) (pl.gridTime_keepDraw_clockDev b (-1))
    (indepFun_clockDev_hostPaused hD m.sender (pl.measurable_gridTime b (-1))
      (pl.gridTime_keepDraw_clockDev b (-1)))
  have h5 := measure_wiredArqTrig_inter_epInc_pos_le hD p la b sp sp.epF.hostTx_valid
    ((measurable_pi_apply m.sender).comp measurable_draw_hostPaused) hX_hp0
    (fun c d => maskDraw_hostPaused c d m.sender)
    (fun d => eraseOutage_hostPaused m.sender j m.sender d)
    (pl.measurable_gridTime b (-1)) (pl.gridTime_keepDraw_clockDev b (-1))
    (indepFun_clockDev_hostPaused hD m.sender (pl.measurable_gridTime b (-1))
      (pl.gridTime_keepDraw_clockDev b (-1))) hW_hp0
  have h6 := measure_wiredArqTrig_inter_txSup_le hD p la b sp j (pl.measurable_gridTime b (-1))
    (pl.gridTime_keepDraw_clockDev b (-1)) le_rfl (sp.jbR.tx_le _ bud.hb_tx_p0)
  simp only [mul_zero, add_zero, one_mul] at h6
  have hr0_dec := gridFbRule_decided (m := m) p j ((pl.measurable_z0 b).add_const (-1))
    (fun c d => by simp only [pl.z0_maskDraw])
  have h7 := measure_wiredArqTrig_inter_own_pkt_staircase_le hD p la j b sp.houtF sp.houtF_r
    sp.houtF_l (pl.measurable_gridTime b (-1)) (pl.gridTime_keepDraw_clockDev b (-1)) r0 ⟨rfl, rfl⟩
    hr0_dec (Or.inl sp.hne.symm) sp.jbR bud.hm_p0_op bud.hb_op_p0
  have h8 := measure_wiredArqTrig_inter_rxSup_le hD p la b sp m.sender
    (pl.measurable_gridTime b (-1)) (pl.gridTime_keepDraw_clockDev b (-1)) hW_rx
    (sp.jbR.rx_le _ bud.hb_rx_p0)
  have hsub : {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ wiredBadPrevRev0 pl sp bud la b}
      ⊆ (({ω | D ω ∈ wiredArqTrig f p la j b ∧ 0 < backlogM ((D ω).hostPaused j) (u0 (D ω))}
        ∪ {ω | D ω ∈ wiredArqTrig f p la j b
            ∧ 0 < backlogM ((D ω).linkPaused j m.sender) (u0 (D ω))})
        ∪ ({ω | D ω ∈ wiredArqTrig f p la j b ∧ 0 < backlogM ((D ω).outage j m.sender) (u0 (D ω))}
        ∪ {ω | D ω ∈ wiredArqTrig f p la j b
            ∧ 0 < backlogM ((D ω).hostPaused m.sender) (u0 (D ω))}))
        ∪ (({ω | D ω ∈ wiredArqTrig f p la j b
            ∧ 0 < valueAfter ((D ω).hostPaused m.sender)
                (u0 (D ω) + (f.roundTrip j m.sender + pl.prevRevSlack 0))
              - valueAfter ((D ω).hostPaused m.sender) (u0 (D ω))}
        ∪ {ω | D ω ∈ wiredArqTrig f p la j b
            ∧ D ω ∈ redrawnSupSet (fun d => d.txJitterCount j) (fun d => d.txJitterLevel j)
                u0 0 bud.b_tx_p0})
        ∪ ({ω | D ω ∈ wiredArqTrig f p la j b
            ∧ (∃ t, D ω ∈ r0.firstAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t)
            ∧ bud.b_op_p0 < (D ω).jitter j m.sender (u0 (D ω))
                + (D ω).pktJitter j m.sender
                    (r0.number (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la (D ω))}
        ∪ {ω | D ω ∈ wiredArqTrig f p la j b
            ∧ D ω ∈ redrawnSupSet (fun d => d.rxJitterCount m.sender)
                (fun d => d.rxJitterLevel m.sender) u0 W_rx bud.b_rx_p0})) := by
    rintro ω ⟨htr, ((((((h | h) | h) | h) | h) | h) | h) | h⟩
    · exact Or.inl (Or.inl (Or.inl ⟨htr, h⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨htr, h⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨htr, h⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨htr, h⟩))
    · exact Or.inr (Or.inl (Or.inl ⟨htr, h⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨htr, h⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨htr, h.1, h.2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨htr, h⟩))
  have hn1 := sp.epF.hostRx_valid.load_nonneg
  have hn2 := sp.hlpR.load_nonneg
  have hn3 := sp.houtR.load_nonneg
  have hn4 := sp.epF.hostTx_valid.load_nonneg
  have hn5 : 0 ≤ sp.epF.hostTx.rate * (f.roundTrip j m.sender + pl.prevRevSlack 0) :=
    mul_nonneg sp.epF.hostTx_valid.rate_nonneg hW_hp0
  have hn6 := sp.jbR.tx_nonneg _ bud.hb_tx_p0
  have hn7 := staircaseStep_nonneg (m := bud.m_p0_op) bud.hb_op_p0
    (fun _ hx => sp.jbR.own_nonneg _ hx) (fun _ hy => sp.jbR.pkt_nonneg _ hy)
  have hn8 : 0 ≤ (1 + f.rxJitterRate m.sender * W_rx) * sp.jbR.rxTail bud.b_rx_p0 :=
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg (f.rxJitterRate_nonneg _) hW_rx))
      (sp.jbR.rx_nonneg _ bud.hb_rx_p0)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add h1 h2))
      ((measure_union_le _ _).trans (add_le_add h3 h4))))
    ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add h5 h6))
      ((measure_union_le _ _).trans (add_le_add h7 h8)))) |>.trans_eq ?_))
  simp only [← mul_add]
  congr 1
  rw [← ENNReal.ofReal_add hn1 hn2, ← ENNReal.ofReal_add hn3 hn4,
    ← ENNReal.ofReal_add (add_nonneg hn1 hn2) (add_nonneg hn3 hn4),
    ← ENNReal.ofReal_add hn5 hn6, ← ENNReal.ofReal_add hn7 hn8,
    ← ENNReal.ofReal_add (add_nonneg hn5 hn6) (add_nonneg hn7 hn8),
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg hn1 hn2) (add_nonneg hn3 hn4))
      (add_nonneg (add_nonneg hn5 hn6) (add_nonneg hn7 hn8))]
  congr 1; ring

omit [DecidableEq H] [Fintype H] [MeasurableSpace H] [DiscreteMeasurableSpace H] in
private theorem longerGeomBound_nonneg {e : TwoPhaseEpisodes} (hv : e.Valid) {E : ℝ → ℝ}
    (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) {y₀ y₁ : ℝ} (hy₀ : 0 ≤ y₀)
    (h1 : E (e.rate₁ * y₁) < 1) (h2 : E (e.rate₂ * y₁) < 1) (h3 : E (e.tilt * y₁) < 1) :
    0 ≤ longerGeomBound e E y₀ y₁ := by
  unfold longerGeomBound
  have he1 : 0 ≤ E (e.rate₁ * y₀) :=
    (Real.exp_pos _).le.trans (hE _ (mul_nonneg hv.rate₁_pos.le hy₀))
  have he2 : 0 ≤ E (e.rate₂ * y₀) :=
    (Real.exp_pos _).le.trans (hE _ (mul_nonneg hv.rate₂_pos.le hy₀))
  have he3 : 0 ≤ E (e.tilt * y₀) := (Real.exp_pos _).le.trans (hE _ (mul_nonneg hv.tilt_pos.le hy₀))
  have hc1 := mul_nonneg hv.rate_nonneg (div_nonneg hv.weight_nonneg hv.rate₁_pos.le)
  have hc2 := mul_nonneg hv.rate_nonneg (div_nonneg hv.one_sub_weight_nonneg hv.rate₂_pos.le)
  have hc3 := mul_nonneg (div_nonneg hv.load_nonneg (sub_nonneg.2 hv.ratio_lt_one.le))
    hv.ratio_nonneg
  exact add_nonneg (add_nonneg (div_nonneg (mul_nonneg hc1 he1) (sub_pos.2 h1).le)
    (div_nonneg (mul_nonneg hc2 he2) (sub_pos.2 h2).le))
    (div_nonneg (mul_nonneg hc3 he3) (sub_pos.2 h3).le)

omit [DecidableEq H] [Fintype H] [MeasurableSpace H] [DiscreteMeasurableSpace H] in
private theorem epIncGeomBound_nonneg {e : TwoPhaseEpisodes} (hv : e.Valid) {E : ℝ → ℝ}
    (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) {w₀ w₁ y₀ y₁ : ℝ}
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hy₀ : 0 ≤ y₀) (hy₁ : 0 < y₁)
    (hγ₀ : 0 ≤ e.tilt * y₀ - e.rate * w₀ * (e.mgf - 1))
    (h1 : E (e.rate₁ * y₁ / 2) < 1) (h2 : E (e.rate₂ * y₁ / 2) < 1)
    (h3 : E ((e.tilt * y₁ - e.rate * w₁ * (e.mgf - 1)) / 2) < 1) :
    0 ≤ epIncGeomBound e E w₀ w₁ y₀ y₁ := by
  unfold epIncGeomBound
  have he1 : 0 ≤ E (e.rate₁ * y₀) :=
    (Real.exp_pos _).le.trans (hE _ (mul_nonneg hv.rate₁_pos.le hy₀))
  have he2 : 0 ≤ E (e.rate₂ * y₀) :=
    (Real.exp_pos _).le.trans (hE _ (mul_nonneg hv.rate₂_pos.le hy₀))
  have he3 : 0 ≤ E (e.tilt * y₀ - e.rate * w₀ * (e.mgf - 1)) := (Real.exp_pos _).le.trans (hE _ hγ₀)
  have hβ1 : 0 < e.rate₁ * y₁ := mul_pos hv.rate₁_pos hy₁
  have hβ2 : 0 < e.rate₂ * y₁ := mul_pos hv.rate₂_pos hy₁
  exact add_nonneg (add_nonneg
    (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hv.rate_nonneg hv.weight_nonneg)
      (add_nonneg hw₀ (div_nonneg (mul_nonneg zero_le_two hw₁) hβ1.le))) he1) (sub_pos.2 h1).le)
    (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hv.rate_nonneg hv.one_sub_weight_nonneg)
      (add_nonneg hw₀ (div_nonneg (mul_nonneg zero_le_two hw₁) hβ2.le))) he2) (sub_pos.2 h2).le))
    (div_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) zero_le_two) he3) (sub_pos.2 h3).le)

private theorem iUnion_epBacklog_geom_le (hD : Prior m f P D) (p : ProtocolParams ℝ)
    (la : ℕ+) {j : H} {L : ℝ} (b : ℕ) (pl : WiredArqPlan m f p j L) (sp : WiredArqSpecs m f j)
    {e : TwoPhaseEpisodes} (hv : e.Valid) {X : Draw H R → Time → ℝ}
    (hXm : Measurable X) (hX : EpisodeProcess e.rate e.law (fun ω => X (D ω)) P)
    (hX_mask : ∀ c d, X (maskDraw c d) = X d)
    (hX_er : ∀ d, X (eraseOutage m.sender j d) = X d)
    (hind : ∀ n : ℕ, IndepFun (fun ω => pl.gridTime b (-((n + 2 : ℕ) : ℤ)) (D ω))
      (fun ω => X (D ω)) P)
    {c D1 tk : ℝ} (hc : 0 < c) (hD1 : 0 ≤ D1) (htk : 0 < tk)
    (h1 : sp.E (e.rate₁ * (c * tk)) < 1) (h2 : sp.E (e.rate₂ * (c * tk)) < 1)
    (h3 : sp.E (e.tilt * (c * tk)) < 1) :
    P (⋃ n : ℕ, {ω | D ω ∈ wiredArqTrig f p la j b
        ∧ c * (D1 + tk * (n : ℝ)) < backlogM (X (D ω)) (pl.gridTime b (-((n + 2 : ℕ) : ℤ)) (D ω))})
      ≤ (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
        * ENNReal.ofReal (longerGeomBound e sp.E (c * D1) (c * tk)) := by
  calc P (⋃ n : ℕ, {ω | D ω ∈ wiredArqTrig f p la j b
        ∧ c * (D1 + tk * (n : ℝ)) < backlogM (X (D ω)) (pl.gridTime b (-((n + 2 : ℕ) : ℤ)) (D ω))})
      ≤ ∑' n : ℕ, P {ω | D ω ∈ wiredArqTrig f p la j b
          ∧ c * (D1 + tk * (n : ℝ))
              < backlogM (X (D ω)) (pl.gridTime b (-((n + 2 : ℕ) : ℤ)) (D ω))} :=
        measure_iUnion_le _
    _ ≤ ∑' n : ℕ, (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
          * ENNReal.ofReal (e.longer (fun z => Real.exp (-z)) (c * D1 + (c * tk) * (n : ℝ))) := by
        refine tsum_le_tsum fun n => ?_
        have hnn : 0 ≤ c * (D1 + tk * (n : ℝ)) :=
          mul_nonneg hc.le (add_nonneg hD1 (mul_nonneg htk.le (Nat.cast_nonneg n)))
        have hb := measure_wiredArqTrig_inter_epBacklog_gt_le hD p la b sp hv
          (E' := fun z => Real.exp (-z)) (fun _ _ => le_rfl) hXm hX hX_mask hX_er
          (pl.measurable_gridTime b _) (pl.gridTime_keepDraw_clockDev b _) (hind n) hnn
        exact hb.trans_eq (by congr 3; ring)
    _ = (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
          * ∑' n : ℕ, ENNReal.ofReal
              (e.longer (fun z => Real.exp (-z)) (c * D1 + (c * tk) * (n : ℝ))) :=
        ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul' le_rfl (tsum_longer_affine_le hv sp.hE (mul_nonneg hc.le hD1)
          (mul_pos hc htk) h1 h2 h3)

private theorem iUnion_epInc_geom_le (hD : Prior m f P D) (p : ProtocolParams ℝ)
    (la : ℕ+) {j : H} {L : ℝ} (b : ℕ) (pl : WiredArqPlan m f p j L) (sp : WiredArqSpecs m f j)
    {e : TwoPhaseEpisodes} (hv : e.Valid) {X : Draw H R → Time → ℝ}
    (hXm : Measurable X) (hX : EpisodeProcess e.rate e.law (fun ω => X (D ω)) P)
    (hX_mask : ∀ c d, X (maskDraw c d) = X d)
    (hX_er : ∀ d, X (eraseOutage m.sender j d) = X d)
    (hind : ∀ n : ℕ, IndepFun (fun ω => pl.gridTime b (-((n + 2 : ℕ) : ℤ)) (D ω))
      (fun ω => X (D ω)) P)
    {r0 cw c D1 tk : ℝ} (hr0 : 0 ≤ r0) (hcw : 0 ≤ cw) (hc : 0 < c) (hD1 : 0 ≤ D1) (htk : 0 < tk)
    (hγ0 : 0 ≤ e.tilt * (c * D1) - e.rate * (r0 + cw * D1) * (e.mgf - 1))
    (hβ3 : 0 < e.tilt * (c * tk) - e.rate * (cw * tk) * (e.mgf - 1))
    (h1 : sp.E (e.rate₁ * (c * tk) / 2) < 1) (h2 : sp.E (e.rate₂ * (c * tk) / 2) < 1)
    (h3 : sp.E ((e.tilt * (c * tk) - e.rate * (cw * tk) * (e.mgf - 1)) / 2) < 1) :
    P (⋃ n : ℕ, {ω | D ω ∈ wiredArqTrig f p la j b
        ∧ c * (D1 + tk * (n : ℝ))
            < valueAfter (X (D ω)) (pl.gridTime b (-((n + 2 : ℕ) : ℤ)) (D ω)
                + (r0 + cw * (D1 + tk * (n : ℝ))))
              - valueAfter (X (D ω)) (pl.gridTime b (-((n + 2 : ℕ) : ℤ)) (D ω))})
      ≤ (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
        * ENNReal.ofReal (epIncGeomBound e sp.E (r0 + cw * D1) (cw * tk) (c * D1) (c * tk)) := by
  calc P (⋃ n : ℕ, {ω | D ω ∈ wiredArqTrig f p la j b
        ∧ c * (D1 + tk * (n : ℝ))
            < valueAfter (X (D ω)) (pl.gridTime b (-((n + 2 : ℕ) : ℤ)) (D ω)
                + (r0 + cw * (D1 + tk * (n : ℝ))))
              - valueAfter (X (D ω)) (pl.gridTime b (-((n + 2 : ℕ) : ℤ)) (D ω))})
      ≤ ∑' n : ℕ, P {ω | D ω ∈ wiredArqTrig f p la j b
          ∧ c * (D1 + tk * (n : ℝ))
              < valueAfter (X (D ω)) (pl.gridTime b (-((n + 2 : ℕ) : ℤ)) (D ω)
                  + (r0 + cw * (D1 + tk * (n : ℝ))))
                - valueAfter (X (D ω)) (pl.gridTime b (-((n + 2 : ℕ) : ℤ)) (D ω))} :=
        measure_iUnion_le _
    _ ≤ ∑' n : ℕ, (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
          * ENNReal.ofReal (epIncTail e (fun z => Real.exp (-z)) Real.exp
              ((r0 + cw * D1) + (cw * tk) * (n : ℝ)) (c * D1 + (c * tk) * (n : ℝ))) := by
        refine tsum_le_tsum fun n => ?_
        have hDn : 0 ≤ D1 + tk * (n : ℝ) := add_nonneg hD1 (mul_nonneg htk.le (Nat.cast_nonneg n))
        have hb := measure_wiredArqTrig_inter_epInc_gt_exact_le hD p la b sp hv hXm hX hX_mask hX_er
          (pl.measurable_gridTime b _) (pl.gridTime_keepDraw_clockDev b _) (hind n)
          (add_nonneg hr0 (mul_nonneg hcw hDn)) (mul_nonneg hc.le hDn)
        exact hb.trans_eq (by congr 3 <;> ring)
    _ = (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
          * ∑' n : ℕ, ENNReal.ofReal (epIncTail e (fun z => Real.exp (-z)) Real.exp
              ((r0 + cw * D1) + (cw * tk) * (n : ℝ)) (c * D1 + (c * tk) * (n : ℝ))) :=
        ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul' le_rfl (tsum_epIncTail_affine_le hv sp.hE
          (add_nonneg hr0 (mul_nonneg hcw hD1)) (mul_nonneg hcw htk.le) (mul_nonneg hc.le hD1)
          (mul_pos hc htk) hγ0 hβ3 h1 h2 h3)

private theorem iUnion_redrawnSup_exp_le (hD : Prior m f P D) (p : ProtocolParams ℝ)
    (la : ℕ+) {j : H} {L : ℝ} (b : ℕ) (pl : WiredArqPlan m f p j L) (sp : WiredArqSpecs m f j)
    {rate : ℝ} (hrate : 0 ≤ rate) {μ : Measure ℝ} [IsProbabilityMeasure μ] (ex : ExpTailSpec μ)
    {C : Draw H R → Time → ℝ} {Lv : Draw H R → ℤ → ℝ}
    (hCm : Measurable C) (hLm : Measurable Lv)
    (hC : EpisodeProcess rate (Measure.dirac (1 : ℝ)) (fun ω => C (D ω)) P)
    (hL : HasLaw (fun ω => Lv (D ω)) (Measure.infinitePi fun _ : ℤ => μ) P)
    (hindCL : IndepFun (fun ω => C (D ω)) (fun ω => Lv (D ω)) P)
    (hC_mask : ∀ c d, C (maskDraw c d) = C d) (hL_mask : ∀ c d, Lv (maskDraw c d) = Lv d)
    (hC_er : ∀ d, C (eraseOutage m.sender j d) = C d)
    (hL_er : ∀ d, Lv (eraseOutage m.sender j d) = Lv d)
    (hind : ∀ n : ℕ, IndepFun (fun ω => pl.gridTime b (-((n + 2 : ℕ) : ℤ)) (D ω))
      (fun ω => (C (D ω), Lv (D ω))) P)
    {r0 cw c D1 tk : ℝ} (hr0 : 0 ≤ r0) (hcw : 0 ≤ cw) (hc : 0 < c) (hD1 : 0 ≤ D1) (htk : 0 < tk)
    (hcv : sp.E (ex.θ * (c * tk) / 2) < 1) :
    P (⋃ n : ℕ, {ω | D ω ∈ wiredArqTrig f p la j b
        ∧ D ω ∈ redrawnSupSet C Lv (pl.gridTime b (-((n + 2 : ℕ) : ℤ)))
            (r0 + cw * (D1 + tk * (n : ℝ))) (c * (D1 + tk * (n : ℝ)))})
      ≤ (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
        * ENNReal.ofReal ((ex.C * (1 + rate * (r0 + cw * D1))
              + 2 * (ex.C * rate * (cw * tk)) / (ex.θ * (c * tk)))
            * sp.E (ex.θ * (c * D1)) / (1 - sp.E (ex.θ * (c * tk) / 2))) := by
  calc P (⋃ n : ℕ, {ω | D ω ∈ wiredArqTrig f p la j b
        ∧ D ω ∈ redrawnSupSet C Lv (pl.gridTime b (-((n + 2 : ℕ) : ℤ)))
            (r0 + cw * (D1 + tk * (n : ℝ))) (c * (D1 + tk * (n : ℝ)))})
      ≤ ∑' n : ℕ, P {ω | D ω ∈ wiredArqTrig f p la j b
          ∧ D ω ∈ redrawnSupSet C Lv (pl.gridTime b (-((n + 2 : ℕ) : ℤ)))
              (r0 + cw * (D1 + tk * (n : ℝ))) (c * (D1 + tk * (n : ℝ)))} :=
        measure_iUnion_le _
    _ ≤ ∑' n : ℕ, (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
          * ENNReal.ofReal ((ex.C * (1 + rate * (r0 + cw * D1))
              + ex.C * rate * (cw * tk) * (n : ℝ))
            * Real.exp (-(ex.θ * (c * D1) + ex.θ * (c * tk) * (n : ℝ)))) := by
        refine tsum_le_tsum fun n => ?_
        have hDn : 0 ≤ D1 + tk * (n : ℝ) := add_nonneg hD1 (mul_nonneg htk.le (Nat.cast_nonneg n))
        have hb := measure_wiredArqTrig_inter_redrawnSup_le hD p la b sp hrate hCm hLm hC hL hindCL
          hC_mask hL_mask hC_er hL_er (pl.measurable_gridTime b _)
          (pl.gridTime_keepDraw_clockDev b _) (hind n) (add_nonneg hr0 (mul_nonneg hcw hDn))
          (ex.bound _ (mul_nonneg hc.le hDn))
        refine hb.trans_eq ?_
        congr 2
        have hre' : Real.exp (-ex.θ * (c * (D1 + tk * (n : ℝ))))
            = Real.exp (-(ex.θ * (c * D1) + ex.θ * (c * tk) * (n : ℝ))) := by congr 1; ring
        rw [hre']
        ring
    _ = (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
          * ∑' n : ℕ, ENNReal.ofReal ((ex.C * (1 + rate * (r0 + cw * D1))
              + ex.C * rate * (cw * tk) * (n : ℝ))
            * Real.exp (-(ex.θ * (c * D1) + ex.θ * (c * tk) * (n : ℝ)))) :=
        ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul' le_rfl (tsum_affine_exp_le
          (mul_nonneg ex.hC (add_nonneg zero_le_one (mul_nonneg hrate
            (add_nonneg hr0 (mul_nonneg hcw hD1)))))
          (mul_nonneg (mul_nonneg ex.hC hrate) (mul_nonneg hcw htk.le))
          (mul_nonneg ex.hθ.le (mul_nonneg hc.le hD1)) (mul_pos ex.hθ (mul_pos hc htk)) sp.hE hcv)

private theorem measure_wiredBadPrevRevSucc_le (hD : Prior m f P D) (p : ProtocolParams ℝ)
    (la : ℕ+) {j : H} {L : ℝ} (b : ℕ) (pl : WiredArqPlan m f p j L)
    (sp : WiredArqSpecs m f j) (bud : WiredArqProbBudget pl sp) :
    P {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ wiredBadPrevRevSucc pl sp bud la b}
      ≤ (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
        * ENNReal.ofReal (wiredPrevRevSuccBound bud) := by
  have _ := hD.prob
  set D1 := pl.prevRevSlack 1
  set tk := Real.exp (-m.clockTolerance) * p.tick
  set c2 := bud.c_hpj + bud.c_lp
  set c6 := bud.c_hpj + bud.c_lp + bud.c_out + bud.c_tx + bud.c_own + bud.c_pkt
  set c7 := c6 + bud.c_rx
  have hc2 : 0 ≤ c2 := by linarith [bud.hc_hpj, bud.hc_lp]
  have hc6 : 0 ≤ c6 := by
    linarith [bud.hc_hpj, bud.hc_lp, bud.hc_out, bud.hc_tx, bud.hc_own, bud.hc_pkt]
  have hc7 : 0 ≤ c7 := by linarith [bud.hc_rx]
  have hX_hpj := episodeProcess_hostPaused hD j
  rw [← sp.epF.hostRx_rate, ← sp.epF.hostRx_law] at hX_hpj
  have hX_lpR := episodeProcess_linkPaused hD j m.sender
  rw [← sp.hlpR_r, ← sp.hlpR_l] at hX_lpR
  have hX_outR := episodeProcess_outage hD j m.sender
  rw [← sp.houtR_r, ← sp.houtR_l] at hX_outR
  have hX_hp0 := episodeProcess_hostPaused hD m.sender
  rw [← sp.epF.hostTx_rate, ← sp.epF.hostTx_law] at hX_hp0
  have h1 := iUnion_epBacklog_geom_le hD p la b pl sp sp.epF.hostRx_valid
    ((measurable_pi_apply j).comp measurable_draw_hostPaused) hX_hpj
    (fun c d => maskDraw_hostPaused c d j) (fun d => eraseOutage_hostPaused m.sender j j d)
    (fun n => indepFun_clockDev_hostPaused hD j (pl.measurable_gridTime b _)
      (pl.gridTime_keepDraw_clockDev b _)) bud.hc_hpj bud.hD1_nn bud.htk_pos
    bud.hcv_hpj_1 bud.hcv_hpj_2 bud.hcv_hpj_3
  have h2a := iUnion_epBacklog_geom_le hD p la b pl sp sp.hlpR
    ((measurable_pi_apply m.sender).comp ((measurable_pi_apply j).comp measurable_draw_linkPaused))
    hX_lpR (fun c d => maskDraw_linkPaused c d j m.sender)
    (fun d => eraseOutage_linkPaused m.sender j j m.sender d)
    (fun n => indepFun_clockDev_linkPaused hD j m.sender (pl.measurable_gridTime b _)
      (pl.gridTime_keepDraw_clockDev b _)) (by linarith [bud.hc_lp]) bud.hD1_nn bud.htk_pos
    bud.hcv_lp_l1 bud.hcv_lp_l2 bud.hcv_lp_l3
  have h2b := iUnion_epInc_geom_le hD p la b pl sp sp.hlpR
    ((measurable_pi_apply m.sender).comp ((measurable_pi_apply j).comp measurable_draw_linkPaused))
    hX_lpR (fun c d => maskDraw_linkPaused c d j m.sender)
    (fun d => eraseOutage_linkPaused m.sender j j m.sender d)
    (fun n => indepFun_clockDev_linkPaused hD j m.sender (pl.measurable_gridTime b _)
      (pl.gridTime_keepDraw_clockDev b _)) le_rfl bud.hc_hpj.le (by linarith [bud.hc_lp])
    bud.hD1_nn bud.htk_pos (by simpa only [zero_add] using bud.hcv_lp_γ0) bud.hcv_lp_β3
    bud.hcv_lp_i1 bud.hcv_lp_i2 bud.hcv_lp_i3
  simp only [zero_add] at h2b
  have h3a := iUnion_epBacklog_geom_le hD p la b pl sp sp.houtR
    ((measurable_pi_apply m.sender).comp ((measurable_pi_apply j).comp measurable_draw_outage))
    hX_outR (fun c d => maskDraw_outage c d j m.sender)
    (fun d => eraseOutage_outage_ne m.sender j j m.sender (Or.inl sp.hne) d)
    (fun n => indepFun_clockDev_outage hD j m.sender (pl.measurable_gridTime b _)
      (pl.gridTime_keepDraw_clockDev b _)) (by linarith [bud.hc_out]) bud.hD1_nn bud.htk_pos
    bud.hcv_out_l1 bud.hcv_out_l2 bud.hcv_out_l3
  have h3b := iUnion_epInc_geom_le hD p la b pl sp sp.houtR
    ((measurable_pi_apply m.sender).comp ((measurable_pi_apply j).comp measurable_draw_outage))
    hX_outR (fun c d => maskDraw_outage c d j m.sender)
    (fun d => eraseOutage_outage_ne m.sender j j m.sender (Or.inl sp.hne) d)
    (fun n => indepFun_clockDev_outage hD j m.sender (pl.measurable_gridTime b _)
      (pl.gridTime_keepDraw_clockDev b _)) le_rfl hc2 (by linarith [bud.hc_out])
    bud.hD1_nn bud.htk_pos (by simpa only [zero_add] using bud.hcv_out_γ0) bud.hcv_out_β3
    bud.hcv_out_i1 bud.hcv_out_i2 bud.hcv_out_i3
  simp only [zero_add] at h3b
  have h4a := iUnion_epBacklog_geom_le hD p la b pl sp sp.epF.hostTx_valid
    ((measurable_pi_apply m.sender).comp measurable_draw_hostPaused) hX_hp0
    (fun c d => maskDraw_hostPaused c d m.sender) (fun d => eraseOutage_hostPaused m.sender j _ d)
    (fun n => indepFun_clockDev_hostPaused hD m.sender (pl.measurable_gridTime b _)
      (pl.gridTime_keepDraw_clockDev b _)) (by linarith [bud.hc_hp0]) bud.hD1_nn bud.htk_pos
    bud.hcv_hp0_l1 bud.hcv_hp0_l2 bud.hcv_hp0_l3
  have h4b := iUnion_epInc_geom_le hD p la b pl sp sp.epF.hostTx_valid
    ((measurable_pi_apply m.sender).comp measurable_draw_hostPaused) hX_hp0
    (fun c d => maskDraw_hostPaused c d m.sender) (fun d => eraseOutage_hostPaused m.sender j _ d)
    (fun n => indepFun_clockDev_hostPaused hD m.sender (pl.measurable_gridTime b _)
      (pl.gridTime_keepDraw_clockDev b _)) (f.roundTrip_pos j m.sender).le hc7
    (by linarith [bud.hc_hp0]) bud.hD1_nn bud.htk_pos bud.hcv_hp0_γ0 bud.hcv_hp0_β3
    bud.hcv_hp0_i1 bud.hcv_hp0_i2 bud.hcv_hp0_i3
  have _ := f.txJitterLaw_prob j
  have _ := f.jitterLaw_prob j m.sender
  have _ := f.rxJitterLaw_prob m.sender
  have h5 := iUnion_redrawnSup_exp_le hD p la b pl sp (f.txJitterRate_nonneg j) sp.txR_exp
    ((measurable_pi_apply j).comp measurable_draw_txJitterCount)
    ((measurable_pi_apply j).comp measurable_draw_txJitterLevel)
    (episodeProcess_of_isEpisodePath (f.txJitterRate_nonneg j) (hD.txJitterCount_law j))
    (hD.txJitterLevel_law j)
    (indepFun_txJitter_parts hD j (pl.measurable_gridTime b (-2))
      (pl.gridTime_keepDraw_clockDev b (-2))).1
    (fun c d => maskDraw_txJitterCount c d j) (fun c d => maskDraw_txJitterLevel c d j)
    (fun d => eraseOutage_txJitterCount m.sender j j d)
    (fun d => eraseOutage_txJitterLevel m.sender j j d)
    (fun n => (indepFun_txJitter_parts hD j (pl.measurable_gridTime b _)
      (pl.gridTime_keepDraw_clockDev b _)).2)
    le_rfl bud.hc_hpj.le bud.hc_tx bud.hD1_nn bud.htk_pos bud.hcv_tx
  simp only [zero_add] at h5
  have h6 := iUnion_redrawnSup_exp_le hD p la b pl sp (f.jitterRate_pos j m.sender).le sp.ownR_exp
    ((measurable_pi_apply m.sender).comp ((measurable_pi_apply j).comp measurable_draw_jitterCount))
    ((measurable_pi_apply m.sender).comp ((measurable_pi_apply j).comp measurable_draw_jitterLevel))
    (episodeProcess_of_isEpisodePath (f.jitterRate_pos j m.sender).le
      (hD.jitterCount_law j m.sender))
    (hD.jitterLevel_law j m.sender)
    (indepFun_ownJitter_parts hD j m.sender (pl.measurable_gridTime b (-2))
      (pl.gridTime_keepDraw_clockDev b (-2))).1
    (fun c d => maskDraw_jitterCount c d j m.sender)
    (fun c d => maskDraw_jitterLevel c d j m.sender)
    (fun d => eraseOutage_jitterCount m.sender j j m.sender d)
    (fun d => eraseOutage_jitterLevel m.sender j j m.sender d)
    (fun n => (indepFun_ownJitter_parts hD j m.sender (pl.measurable_gridTime b _)
      (pl.gridTime_keepDraw_clockDev b _)).2)
    le_rfl hc2 bud.hc_own bud.hD1_nn bud.htk_pos bud.hcv_own
  simp only [zero_add] at h6
  have h7 : P (⋃ n : ℕ, {ω | D ω ∈ wiredArqTrig f p la j b
        ∧ D ω ∈ ((gridFbRule (m := m) p j (fun d' => pl.z0 b d' + (-((n + 2 : ℕ) : ℤ)))).message
            (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p) m f la
            (gridFbRule_decided p j ((pl.measurable_z0 b).add_const _)
              (fun c d => by simp only [pl.z0_maskDraw]))).sentIn Set.univ
              {z : ℝ × Bool | bud.c_pkt * (D1 + tk * (n : ℝ)) < z.1}})
      ≤ (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
        * ENNReal.ofReal (sp.pktR_exp.C * sp.E (sp.pktR_exp.θ * (bud.c_pkt * D1))
            / (1 - sp.E (sp.pktR_exp.θ * (bud.c_pkt * tk) / 2))) := by
    have _ := dropLaw_prob (f.lossProbability_nonneg j m.sender)
      (f.lossProbability_lt_one j m.sender).le
    calc P (⋃ n : ℕ, {ω | D ω ∈ wiredArqTrig f p la j b
          ∧ D ω ∈ ((gridFbRule (m := m) p j (fun d' => pl.z0 b d' + (-((n + 2 : ℕ) : ℤ)))).message
              (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p) m f la
              (gridFbRule_decided p j ((pl.measurable_z0 b).add_const _)
                (fun c d => by simp only [pl.z0_maskDraw]))).sentIn Set.univ
                {z : ℝ × Bool | bud.c_pkt * (D1 + tk * (n : ℝ)) < z.1}})
        ≤ ∑' n : ℕ, P {ω | D ω ∈ wiredArqTrig f p la j b
            ∧ D ω ∈ ((gridFbRule (m := m) p j (fun d' => pl.z0 b d' + (-((n + 2 : ℕ) : ℤ)))).message
                (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p) m f la
                (gridFbRule_decided p j ((pl.measurable_z0 b).add_const _)
                  (fun c d => by simp only [pl.z0_maskDraw]))).sentIn Set.univ
                  {z : ℝ × Bool | bud.c_pkt * (D1 + tk * (n : ℝ)) < z.1}} := measure_iUnion_le _
      _ ≤ ∑' n : ℕ, (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
            * ENNReal.ofReal ((sp.pktR_exp.C + 0 * (n : ℝ))
                * Real.exp (-(sp.pktR_exp.θ * (bud.c_pkt * D1)
                  + sp.pktR_exp.θ * (bud.c_pkt * tk) * (n : ℝ)))) := by
          refine tsum_le_tsum fun n => ?_
          have hDn : 0 ≤ D1 + tk * (n : ℝ) :=
            add_nonneg bud.hD1_nn (mul_nonneg bud.htk_pos.le (Nat.cast_nonneg n))
          have hp : drawLaw f (j, m.sender) {z : ℝ × Bool | bud.c_pkt * (D1 + tk * (n : ℝ)) < z.1}
              ≤ ENNReal.ofReal ((sp.pktR_exp.C + 0 * (n : ℝ))
                  * Real.exp (-(sp.pktR_exp.θ * (bud.c_pkt * D1)
                    + sp.pktR_exp.θ * (bud.c_pkt * tk) * (n : ℝ)))) := by
            have hset : {z : ℝ × Bool | bud.c_pkt * (D1 + tk * (n : ℝ)) < z.1}
                = Set.Ioi (bud.c_pkt * (D1 + tk * (n : ℝ))) ×ˢ Set.univ := by ext z; simp
            rw [hset, drawLaw, Measure.prod_prod, measure_univ, mul_one]
            exact (sp.pktR_exp.bound _ (mul_nonneg bud.hc_pkt.le hDn)).trans_eq (by
              congr 1; rw [show -sp.pktR_exp.θ * (bud.c_pkt * (D1 + tk * (n : ℝ)))
                = -(sp.pktR_exp.θ * (bud.c_pkt * D1)
                  + sp.pktR_exp.θ * (bud.c_pkt * tk) * (n : ℝ)) by ring]; ring)
          have h := measure_wiredArqTrig_inter_rule_le hD p la j b sp.houtF sp.houtF_r sp.houtF_l
            (E := Set.univ) ⟨MeasurableSet.univ, fun _ _ => Iff.rfl⟩ (fun _ => Iff.rfl)
            (gridFbRule (m := m) p j (fun d' => pl.z0 b d' + (-((n + 2 : ℕ) : ℤ))))
            (gridFbRule_decided p j ((pl.measurable_z0 b).add_const _)
              (fun c d => by simp only [pl.z0_maskDraw]))
            (Or.inl sp.hne.symm)
            (A := {z : ℝ × Bool | bud.c_pkt * (D1 + tk * (n : ℝ)) < z.1})
            (measurableSet_Ioi.preimage measurable_fst) hp
          simpa only [Set.mem_univ, true_and, Set.ofPred_true, measure_univ, one_mul] using h
      _ = (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
            * ∑' n : ℕ, ENNReal.ofReal ((sp.pktR_exp.C + 0 * (n : ℝ))
                * Real.exp (-(sp.pktR_exp.θ * (bud.c_pkt * D1)
                  + sp.pktR_exp.θ * (bud.c_pkt * tk) * (n : ℝ)))) := ENNReal.tsum_mul_left
      _ ≤ _ := mul_le_mul' le_rfl ((tsum_affine_exp_le sp.pktR_exp.hC le_rfl
            (mul_nonneg sp.pktR_exp.hθ.le (mul_nonneg bud.hc_pkt.le bud.hD1_nn))
            (mul_pos sp.pktR_exp.hθ (mul_pos bud.hc_pkt bud.htk_pos)) sp.hE bud.hcv_pkt).trans_eq
            (by congr 1; ring))
  have h8 := iUnion_redrawnSup_exp_le hD p la b pl sp (f.rxJitterRate_nonneg m.sender) sp.rx0_exp
    ((measurable_pi_apply m.sender).comp measurable_draw_rxJitterCount)
    ((measurable_pi_apply m.sender).comp measurable_draw_rxJitterLevel)
    (episodeProcess_of_isEpisodePath (f.rxJitterRate_nonneg m.sender)
      (hD.rxJitterCount_law m.sender))
    (hD.rxJitterLevel_law m.sender)
    (indepFun_rxJitter_parts hD m.sender (pl.measurable_gridTime b (-2))
      (pl.gridTime_keepDraw_clockDev b (-2))).1
    (fun c d => maskDraw_rxJitterCount c d m.sender)
    (fun c d => maskDraw_rxJitterLevel c d m.sender)
    (fun d => eraseOutage_rxJitterCount m.sender j m.sender d)
    (fun d => eraseOutage_rxJitterLevel m.sender j m.sender d)
    (fun n => (indepFun_rxJitter_parts hD m.sender (pl.measurable_gridTime b _)
      (pl.gridTime_keepDraw_clockDev b _)).2)
    (f.roundTrip_pos j m.sender).le hc6 bud.hc_rx bud.hD1_nn bud.htk_pos bud.hcv_rx
  have hsub : {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ wiredBadPrevRevSucc pl sp bud la b}
      ⊆ (⋃ n : ℕ, {ω | D ω ∈ wiredArqTrig f p la j b
            ∧ bud.c_hpj * (D1 + tk * (n : ℝ))
              < backlogM ((D ω).hostPaused j) (pl.gridTime b (-((n + 2 : ℕ) : ℤ)) (D ω))})
        ∪ ((⋃ n : ℕ, {ω | D ω ∈ wiredArqTrig f p la j b
            ∧ (bud.c_lp / 2) * (D1 + tk * (n : ℝ))
              < backlogM ((D ω).linkPaused j m.sender) (pl.gridTime b (-((n + 2 : ℕ) : ℤ)) (D ω))})
          ∪ (⋃ n : ℕ, {ω | D ω ∈ wiredArqTrig f p la j b
            ∧ (bud.c_lp / 2) * (D1 + tk * (n : ℝ))
              < valueAfter ((D ω).linkPaused j m.sender) (pl.gridTime b (-((n + 2 : ℕ) : ℤ)) (D ω)
                  + bud.c_hpj * (D1 + tk * (n : ℝ)))
                - valueAfter ((D ω).linkPaused j m.sender)
                    (pl.gridTime b (-((n + 2 : ℕ) : ℤ)) (D ω))}))
        ∪ ((⋃ n : ℕ, {ω | D ω ∈ wiredArqTrig f p la j b
            ∧ (bud.c_out / 2) * (D1 + tk * (n : ℝ))
              < backlogM ((D ω).outage j m.sender) (pl.gridTime b (-((n + 2 : ℕ) : ℤ)) (D ω))})
          ∪ (⋃ n : ℕ, {ω | D ω ∈ wiredArqTrig f p la j b
            ∧ (bud.c_out / 2) * (D1 + tk * (n : ℝ))
              < valueAfter ((D ω).outage j m.sender) (pl.gridTime b (-((n + 2 : ℕ) : ℤ)) (D ω)
                  + c2 * (D1 + tk * (n : ℝ)))
                - valueAfter ((D ω).outage j m.sender) (pl.gridTime b (-((n + 2 : ℕ) : ℤ)) (D ω))}))
        ∪ ((⋃ n : ℕ, {ω | D ω ∈ wiredArqTrig f p la j b
            ∧ (bud.c_hp0 / 2) * (D1 + tk * (n : ℝ))
              < backlogM ((D ω).hostPaused m.sender) (pl.gridTime b (-((n + 2 : ℕ) : ℤ)) (D ω))})
          ∪ (⋃ n : ℕ, {ω | D ω ∈ wiredArqTrig f p la j b
            ∧ (bud.c_hp0 / 2) * (D1 + tk * (n : ℝ))
              < valueAfter ((D ω).hostPaused m.sender) (pl.gridTime b (-((n + 2 : ℕ) : ℤ)) (D ω)
                  + (f.roundTrip j m.sender + c7 * (D1 + tk * (n : ℝ))))
                - valueAfter ((D ω).hostPaused m.sender)
                    (pl.gridTime b (-((n + 2 : ℕ) : ℤ)) (D ω))}))
        ∪ (⋃ n : ℕ, {ω | D ω ∈ wiredArqTrig f p la j b
            ∧ D ω ∈ redrawnSupSet (fun d => d.txJitterCount j) (fun d => d.txJitterLevel j)
                (pl.gridTime b (-((n + 2 : ℕ) : ℤ))) (bud.c_hpj * (D1 + tk * (n : ℝ)))
                (bud.c_tx * (D1 + tk * (n : ℝ)))})
        ∪ (⋃ n : ℕ, {ω | D ω ∈ wiredArqTrig f p la j b
            ∧ D ω ∈ redrawnSupSet (fun d => d.jitterCount j m.sender)
                (fun d => d.jitterLevel j m.sender) (pl.gridTime b (-((n + 2 : ℕ) : ℤ)))
                (c2 * (D1 + tk * (n : ℝ))) (bud.c_own * (D1 + tk * (n : ℝ)))})
        ∪ (⋃ n : ℕ, {ω | D ω ∈ wiredArqTrig f p la j b
            ∧ D ω ∈ ((gridFbRule (m := m) p j (fun d' => pl.z0 b d' + (-((n + 2 : ℕ) : ℤ)))).message
                (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p) m f la
                (gridFbRule_decided p j ((pl.measurable_z0 b).add_const _)
                  (fun c d => by simp only [pl.z0_maskDraw]))).sentIn Set.univ
                  {z : ℝ × Bool | bud.c_pkt * (D1 + tk * (n : ℝ)) < z.1}})
        ∪ (⋃ n : ℕ, {ω | D ω ∈ wiredArqTrig f p la j b
            ∧ D ω ∈ redrawnSupSet (fun d => d.rxJitterCount m.sender)
                (fun d => d.rxJitterLevel m.sender) (pl.gridTime b (-((n + 2 : ℕ) : ℤ)))
                (f.roundTrip j m.sender + c6 * (D1 + tk * (n : ℝ)))
                (bud.c_rx * (D1 + tk * (n : ℝ)))}) := by
    rintro ω ⟨htr, hmem⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hmem
    rcases hn with ((((((h | (h | h)) | (h | h)) | (h | h)) | h) | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (Set.mem_iUnion.2 ⟨n, htr, h⟩)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl
        (Set.mem_iUnion.2 ⟨n, htr, h⟩))))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr
        (Set.mem_iUnion.2 ⟨n, htr, h⟩))))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl
        (Set.mem_iUnion.2 ⟨n, htr, h⟩)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr
        (Set.mem_iUnion.2 ⟨n, htr, h⟩)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Set.mem_iUnion.2 ⟨n, htr, h⟩))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Set.mem_iUnion.2 ⟨n, htr, h⟩))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨n, htr, h⟩))))
    · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨n, htr, h⟩)))
    · exact Or.inl (Or.inr (Set.mem_iUnion.2 ⟨n, htr, h⟩))
    · exact Or.inr (Set.mem_iUnion.2 ⟨n, htr, h⟩)
  have hun : P {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ wiredBadPrevRevSucc pl sp bud la b}
      ≤ (((((((((ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
            * ENNReal.ofReal (longerGeomBound sp.epF.hostRx sp.E (bud.c_hpj * D1) (bud.c_hpj * tk)))
          + ((ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
              * ENNReal.ofReal (longerGeomBound sp.lpR sp.E
                  ((bud.c_lp / 2) * D1) ((bud.c_lp / 2) * tk))
            + (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
              * ENNReal.ofReal (epIncGeomBound sp.lpR sp.E (bud.c_hpj * D1) (bud.c_hpj * tk)
                  ((bud.c_lp / 2) * D1) ((bud.c_lp / 2) * tk))))
          + ((ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
              * ENNReal.ofReal (longerGeomBound sp.outR sp.E
                  ((bud.c_out / 2) * D1) ((bud.c_out / 2) * tk))
            + (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
              * ENNReal.ofReal (epIncGeomBound sp.outR sp.E (c2 * D1) (c2 * tk)
                  ((bud.c_out / 2) * D1) ((bud.c_out / 2) * tk))))
          + ((ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
              * ENNReal.ofReal (longerGeomBound sp.epF.hostTx sp.E
                  ((bud.c_hp0 / 2) * D1) ((bud.c_hp0 / 2) * tk))
            + (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
              * ENNReal.ofReal (epIncGeomBound sp.epF.hostTx sp.E (f.roundTrip j m.sender + c7 * D1)
                  (c7 * tk) ((bud.c_hp0 / 2) * D1) ((bud.c_hp0 / 2) * tk))))
          + (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
            * ENNReal.ofReal ((sp.txR_exp.C * (1 + f.txJitterRate j * (bud.c_hpj * D1))
                + 2 * (sp.txR_exp.C * f.txJitterRate j * (bud.c_hpj * tk))
                  / (sp.txR_exp.θ * (bud.c_tx * tk)))
              * sp.E (sp.txR_exp.θ * (bud.c_tx * D1))
              / (1 - sp.E (sp.txR_exp.θ * (bud.c_tx * tk) / 2))))
          + (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
            * ENNReal.ofReal ((sp.ownR_exp.C * (1 + f.jitterRate j m.sender * (c2 * D1))
                + 2 * (sp.ownR_exp.C * f.jitterRate j m.sender * (c2 * tk))
                  / (sp.ownR_exp.θ * (bud.c_own * tk)))
              * sp.E (sp.ownR_exp.θ * (bud.c_own * D1))
              / (1 - sp.E (sp.ownR_exp.θ * (bud.c_own * tk) / 2))))
          + (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
            * ENNReal.ofReal (sp.pktR_exp.C * sp.E (sp.pktR_exp.θ * (bud.c_pkt * D1))
              / (1 - sp.E (sp.pktR_exp.θ * (bud.c_pkt * tk) / 2))))
          + (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
            * ENNReal.ofReal ((sp.rx0_exp.C * (1 + f.rxJitterRate m.sender
                  * (f.roundTrip j m.sender + c6 * D1))
                + 2 * (sp.rx0_exp.C * f.rxJitterRate m.sender * (c6 * tk))
                  / (sp.rx0_exp.θ * (bud.c_rx * tk)))
              * sp.E (sp.rx0_exp.θ * (bud.c_rx * D1))
              / (1 - sp.E (sp.rx0_exp.θ * (bud.c_rx * tk) / 2)))) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
        (add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add ((measure_union_le _ _).trans (add_le_add h1
            ((measure_union_le _ _).trans (add_le_add h2a h2b))))
            ((measure_union_le _ _).trans (add_le_add h3a h3b))))
          ((measure_union_le _ _).trans (add_le_add h4a h4b)))) h5)) h6)) h7)) h8))
  refine hun.trans_eq ?_
  simp only [← mul_add]
  congr 1
  have hn1 := longerGeomBound_nonneg sp.epF.hostRx_valid sp.hE (mul_nonneg bud.hc_hpj.le bud.hD1_nn)
    bud.hcv_hpj_1 bud.hcv_hpj_2 bud.hcv_hpj_3
  have hn2a := longerGeomBound_nonneg sp.hlpR sp.hE
    (mul_nonneg (div_nonneg bud.hc_lp.le zero_le_two) bud.hD1_nn)
    bud.hcv_lp_l1 bud.hcv_lp_l2 bud.hcv_lp_l3
  have hn2b := epIncGeomBound_nonneg sp.hlpR sp.hE (mul_nonneg bud.hc_hpj.le bud.hD1_nn)
    (mul_nonneg bud.hc_hpj.le bud.htk_pos.le)
    (mul_nonneg (div_nonneg bud.hc_lp.le zero_le_two) bud.hD1_nn)
    (mul_pos (div_pos bud.hc_lp zero_lt_two) bud.htk_pos) bud.hcv_lp_γ0
    bud.hcv_lp_i1 bud.hcv_lp_i2 bud.hcv_lp_i3
  have hn3a := longerGeomBound_nonneg sp.houtR sp.hE
    (mul_nonneg (div_nonneg bud.hc_out.le zero_le_two) bud.hD1_nn)
    bud.hcv_out_l1 bud.hcv_out_l2 bud.hcv_out_l3
  have hn3b := epIncGeomBound_nonneg sp.houtR sp.hE (mul_nonneg hc2 bud.hD1_nn)
    (mul_nonneg hc2 bud.htk_pos.le)
    (mul_nonneg (div_nonneg bud.hc_out.le zero_le_two) bud.hD1_nn)
    (mul_pos (div_pos bud.hc_out zero_lt_two) bud.htk_pos) bud.hcv_out_γ0
    bud.hcv_out_i1 bud.hcv_out_i2 bud.hcv_out_i3
  have hn4a := longerGeomBound_nonneg sp.epF.hostTx_valid sp.hE
    (mul_nonneg (div_nonneg bud.hc_hp0.le zero_le_two) bud.hD1_nn)
    bud.hcv_hp0_l1 bud.hcv_hp0_l2 bud.hcv_hp0_l3
  have hn4b := epIncGeomBound_nonneg sp.epF.hostTx_valid sp.hE
    (add_nonneg (f.roundTrip_pos j m.sender).le (mul_nonneg hc7 bud.hD1_nn))
    (mul_nonneg hc7 bud.htk_pos.le)
    (mul_nonneg (div_nonneg bud.hc_hp0.le zero_le_two) bud.hD1_nn)
    (mul_pos (div_pos bud.hc_hp0 zero_lt_two) bud.htk_pos) bud.hcv_hp0_γ0
    bud.hcv_hp0_i1 bud.hcv_hp0_i2 bud.hcv_hp0_i3
  have hn5 : 0 ≤ (sp.txR_exp.C * (1 + f.txJitterRate j * (bud.c_hpj * D1))
        + 2 * (sp.txR_exp.C * f.txJitterRate j * (bud.c_hpj * tk))
          / (sp.txR_exp.θ * (bud.c_tx * tk)))
      * sp.E (sp.txR_exp.θ * (bud.c_tx * D1)) / (1 - sp.E (sp.txR_exp.θ * (bud.c_tx * tk) / 2)) :=
    div_nonneg (mul_nonneg (add_nonneg (mul_nonneg sp.txR_exp.hC (add_nonneg zero_le_one
      (mul_nonneg (f.txJitterRate_nonneg j) (mul_nonneg bud.hc_hpj.le bud.hD1_nn))))
      (div_nonneg (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg sp.txR_exp.hC
        (f.txJitterRate_nonneg j)) (mul_nonneg bud.hc_hpj.le bud.htk_pos.le)))
        (mul_pos sp.txR_exp.hθ (mul_pos bud.hc_tx bud.htk_pos)).le))
      ((Real.exp_pos _).le.trans (sp.hE _ (mul_nonneg sp.txR_exp.hθ.le
        (mul_nonneg bud.hc_tx.le bud.hD1_nn))))) (sub_pos.2 bud.hcv_tx).le
  have hn6 : 0 ≤ (sp.ownR_exp.C * (1 + f.jitterRate j m.sender * (c2 * D1))
        + 2 * (sp.ownR_exp.C * f.jitterRate j m.sender * (c2 * tk))
          / (sp.ownR_exp.θ * (bud.c_own * tk)))
      * sp.E (sp.ownR_exp.θ * (bud.c_own * D1))
      / (1 - sp.E (sp.ownR_exp.θ * (bud.c_own * tk) / 2)) :=
    div_nonneg (mul_nonneg (add_nonneg (mul_nonneg sp.ownR_exp.hC (add_nonneg zero_le_one
      (mul_nonneg (f.jitterRate_pos j m.sender).le (mul_nonneg hc2 bud.hD1_nn))))
      (div_nonneg (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg sp.ownR_exp.hC
        (f.jitterRate_pos j m.sender).le) (mul_nonneg hc2 bud.htk_pos.le)))
        (mul_pos sp.ownR_exp.hθ (mul_pos bud.hc_own bud.htk_pos)).le))
      ((Real.exp_pos _).le.trans (sp.hE _ (mul_nonneg sp.ownR_exp.hθ.le
        (mul_nonneg bud.hc_own.le bud.hD1_nn))))) (sub_pos.2 bud.hcv_own).le
  have hn7 : 0 ≤ sp.pktR_exp.C * sp.E (sp.pktR_exp.θ * (bud.c_pkt * D1))
      / (1 - sp.E (sp.pktR_exp.θ * (bud.c_pkt * tk) / 2)) :=
    div_nonneg (mul_nonneg sp.pktR_exp.hC ((Real.exp_pos _).le.trans (sp.hE _
      (mul_nonneg sp.pktR_exp.hθ.le (mul_nonneg bud.hc_pkt.le bud.hD1_nn)))))
      (sub_pos.2 bud.hcv_pkt).le
  have hn8 : 0 ≤ (sp.rx0_exp.C * (1 + f.rxJitterRate m.sender
        * (f.roundTrip j m.sender + c6 * D1))
        + 2 * (sp.rx0_exp.C * f.rxJitterRate m.sender * (c6 * tk))
          / (sp.rx0_exp.θ * (bud.c_rx * tk)))
      * sp.E (sp.rx0_exp.θ * (bud.c_rx * D1)) / (1 - sp.E (sp.rx0_exp.θ * (bud.c_rx * tk) / 2)) :=
    div_nonneg (mul_nonneg (add_nonneg (mul_nonneg sp.rx0_exp.hC (add_nonneg zero_le_one
      (mul_nonneg (f.rxJitterRate_nonneg _) (add_nonneg (f.roundTrip_pos j m.sender).le
        (mul_nonneg hc6 bud.hD1_nn)))))
      (div_nonneg (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg sp.rx0_exp.hC
        (f.rxJitterRate_nonneg _)) (mul_nonneg hc6 bud.htk_pos.le)))
        (mul_pos sp.rx0_exp.hθ (mul_pos bud.hc_rx bud.htk_pos)).le))
      ((Real.exp_pos _).le.trans (sp.hE _ (mul_nonneg sp.rx0_exp.hθ.le
        (mul_nonneg bud.hc_rx.le bud.hD1_nn))))) (sub_pos.2 bud.hcv_rx).le
  rw [← ENNReal.ofReal_add hn2a hn2b, ← ENNReal.ofReal_add hn3a hn3b,
    ← ENNReal.ofReal_add hn4a hn4b,
    ← ENNReal.ofReal_add hn1 (add_nonneg hn2a hn2b),
    ← ENNReal.ofReal_add (add_nonneg hn1 (add_nonneg hn2a hn2b)) (add_nonneg hn3a hn3b),
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg hn1 (add_nonneg hn2a hn2b))
      (add_nonneg hn3a hn3b)) (add_nonneg hn4a hn4b),
    ← ENNReal.ofReal_add (by linarith) hn5,
    ← ENNReal.ofReal_add (by linarith) hn6,
    ← ENNReal.ofReal_add (by linarith) hn7,
    ← ENNReal.ofReal_add (by linarith) hn8]
  rfl

private theorem measure_wiredBadOldNonOut_le (hD : Prior m f P D) (p : ProtocolParams ℝ)
    (la : ℕ+) {j : H} {L : ℝ} (b : ℕ) (pl : WiredArqPlan m f p j L)
    (sp : WiredArqSpecs m f j) (bud : WiredArqProbBudget pl sp) :
    let canFail := readyAtTail m sp.θd sp.Md pl.τ
      + canPauseTail sp.epF.hostTx sp.E sp.Ep pl.τ bud.Bp_can
    let C_old : ℕ := p.cacheCap - 1 - pl.M_abs
    P {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ wiredBadOldNonOut pl sp bud la b}
      ≤ (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
        * ENNReal.ofReal (sp.epF.hostTx.load + sp.epF.linkPause.load
          + (C_old : ℝ) * (canFail + f.lossProbability m.sender j + sp.jbF.pktTail bud.b_pkt_old)
          + (1 + f.txJitterRate m.sender * pl.gHiOld) * sp.jbF.txTail bud.b_tx_old
          + (1 + f.jitterRate m.sender j * pl.gHiOld) * sp.jbF.ownTail bud.b_own_old
          + (1 + f.rxJitterRate j * pl.gHiOld) * sp.jbF.rxTail bud.b_rx_old) := by
  have _ := hD.prob
  intro canFail C_old
  by_cases hM : pl.M_abs < b
  · have hgHi_nn : 0 ≤ pl.gHiOld := by
      unfold WiredArqPlan.gHiOld
      exact add_nonneg (mul_nonneg (Real.exp_pos _).le
          (div_nonneg (Nat.cast_nonneg _) m.rate_pos.le))
        pl.hτ
    have hX_hp0 := episodeProcess_hostPaused hD m.sender
    rw [← sp.epF.hostTx_rate, ← sp.epF.hostTx_law] at hX_hp0
    have hX_lp0 := episodeProcess_linkPaused hD m.sender j
    rw [← sp.epF.linkPause_rate, ← sp.epF.linkPause_law] at hX_lp0
    have hm_oldCut : Measurable (pl.oldCut b) := (measurable_captureAtM f _).add_const pl.τ
    have hcd_oldCut : ∀ d, pl.oldCut b (keepDraw (clockDevParts H R) d) = pl.oldCut b d :=
      fun d => by unfold WiredArqPlan.oldCut; rw [keepDraw_clockDev_captureAtM]
    have h1 := measure_wiredArqTrig_inter_epBacklog_pos_le hD p la b sp sp.epF.hostTx_valid
      ((measurable_pi_apply m.sender).comp measurable_draw_hostPaused) hX_hp0
      (fun c d => maskDraw_hostPaused c d m.sender)
      (fun d => eraseOutage_hostPaused m.sender j m.sender d) hm_oldCut hcd_oldCut
      (indepFun_clockDev_hostPaused hD m.sender hm_oldCut hcd_oldCut)
    have h2 := measure_wiredArqTrig_inter_epBacklog_pos_le hD p la b sp sp.epF.linkPause_valid
      ((measurable_pi_apply j).comp
        ((measurable_pi_apply m.sender).comp measurable_draw_linkPaused))
      hX_lp0 (fun c d => maskDraw_linkPaused c d m.sender j)
      (fun d => eraseOutage_linkPaused m.sender j m.sender j d) hm_oldCut hcd_oldCut
      (indepFun_clockDev_linkPaused hD m.sender j hm_oldCut hcd_oldCut)
    let A : Set (ℝ × Bool) := {z : ℝ × Bool | z.2 = true ∨ bud.b_pkt_old < z.1}
    have hAm : MeasurableSet A :=
      ((measurableSet_singleton true).preimage measurable_snd).union
        (measurableSet_Ioi.preimage measurable_fst)
    have hAp : drawLaw f (m.sender, j) A
        ≤ ENNReal.ofReal (f.lossProbability m.sender j + sp.jbF.pktTail bud.b_pkt_old) :=
      drawLaw_drop_or_pkt_le m.sender j (sp.jbF.pkt_le _ bud.hb_pkt_old)
        (sp.jbF.pkt_nonneg _ bud.hb_pkt_old)
    have h3 : P {ω | D ω ∈ wiredArqTrig f p la j b
          ∧ D ω ∈ ⋃ s ∈ Finset.Ico (b - (p.cacheCap - 1)) (b - pl.M_abs),
              canSendSoonBad f pl.τ bud.Bp_can s
              ∪ ((handoverRule f p j s).message
                  (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p)
                  m f la (handoverRule_decided f p j s)).sentIn Set.univ A}
        ≤ (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
          * ENNReal.ofReal ((C_old : ℝ)
              * (canFail + f.lossProbability m.sender j + sp.jbF.pktTail bud.b_pkt_old)) := by
      have hsub_u : {ω | D ω ∈ wiredArqTrig f p la j b
            ∧ D ω ∈ ⋃ s ∈ Finset.Ico (b - (p.cacheCap - 1)) (b - pl.M_abs),
                canSendSoonBad f pl.τ bud.Bp_can s
                ∪ ((handoverRule f p j s).message
                    (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p)
                    m f la (handoverRule_decided f p j s)).sentIn Set.univ A}
          ⊆ ⋃ s ∈ Finset.Ico (b - (p.cacheCap - 1)) (b - pl.M_abs),
              ({ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ canSendSoonBad f pl.τ bud.Bp_can s}
              ∪ {ω | D ω ∈ wiredArqTrig f p la j b
                  ∧ D ω ∈ ((handoverRule f p j s).message
                      (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p)
                      m f la (handoverRule_decided f p j s)).sentIn Set.univ A}) := by
        rintro ω ⟨htr, hmem⟩
        obtain ⟨s, hs, hms | hms⟩ := Set.mem_iUnion₂.1 hmem
        · exact Set.mem_iUnion₂.2 ⟨s, hs, Or.inl ⟨htr, hms⟩⟩
        · exact Set.mem_iUnion₂.2 ⟨s, hs, Or.inr ⟨htr, hms⟩⟩
      refine (measure_mono hsub_u).trans ((measure_biUnion_finset_le _ _).trans ?_)
      have heach : ∀ s ∈ Finset.Ico (b - (p.cacheCap - 1)) (b - pl.M_abs),
          P ({ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ canSendSoonBad f pl.τ bud.Bp_can s}
            ∪ {ω | D ω ∈ wiredArqTrig f p la j b
                ∧ D ω ∈ ((handoverRule f p j s).message
                    (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p)
                    m f la (handoverRule_decided f p j s)).sentIn Set.univ A})
            ≤ (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
              * ENNReal.ofReal (canFail + f.lossProbability m.sender j
                  + sp.jbF.pktTail bud.b_pkt_old) := by
        intro s hs
        have hs_ne : s ≠ b := by have := (Finset.mem_Ico.1 hs).2; omega
        have hdis : (handoverRule f p j b).host ≠ (handoverRule f p j s).host
            ∨ (handoverRule f p j b).dest ≠ (handoverRule f p j s).dest
            ∨ Disjoint (handoverRule f p j b).content (handoverRule f p j s).content := by
          right; right; refine Set.disjoint_left.2 fun x h1 h2 => ?_
          obtain ⟨⟨_, _, _, _, h1'⟩, -⟩ := h1; obtain ⟨⟨_, _, _, _, h2'⟩, -⟩ := h2
          rw [h1'] at h2'; injection h2' with hb_eq; exact hs_ne hb_eq.symm
        have ha := measure_wiredArqTrig_inter_canSendSoonBad_le hD p la b sp pl.hτ bud.hBp_can
          bud.hEp_can s
        have hb : P {ω | D ω ∈ wiredArqTrig f p la j b
              ∧ D ω ∈ ((handoverRule f p j s).message
                  (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p)
                  m f la (handoverRule_decided f p j s)).sentIn Set.univ A}
            ≤ (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
              * ENNReal.ofReal (f.lossProbability m.sender j + sp.jbF.pktTail bud.b_pkt_old) := by
          have h := measure_wiredArqTrig_inter_rule_le hD p la j b sp.houtF sp.houtF_r sp.houtF_l
            (E := Set.univ) ⟨MeasurableSet.univ, fun _ _ => Iff.rfl⟩ (fun _ => Iff.rfl)
            (handoverRule f p j s) (handoverRule_decided f p j s) hdis hAm hAp
          simpa only [Set.mem_univ, true_and, Set.ofPred_true, measure_univ, one_mul] using h
        refine (measure_union_le _ _).trans ((add_le_add ha hb).trans_eq ?_)
        have hcan_nn : 0 ≤ canFail :=
          add_nonneg (readyAtTail_nonneg m sp.hsubD.θ_pos (by linarith [sp.hsubD.one_le_M]))
            (canPauseTail_nonneg sp.epF.hostTx_valid sp.hE pl.hτ bud.hBp_can bud.hEp_can)
        rw [← mul_add, ← ENNReal.ofReal_add hcan_nn
          (add_nonneg (f.lossProbability_nonneg m.sender j) (sp.jbF.pkt_nonneg _ bud.hb_pkt_old))]
        dsimp only [canFail]; congr 2; ring
      refine (Finset.sum_le_sum heach).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm]
      refine mul_le_mul' le_rfl ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      have hcan_nn : 0 ≤ canFail :=
        add_nonneg (readyAtTail_nonneg m sp.hsubD.θ_pos (by linarith [sp.hsubD.one_le_M]))
          (canPauseTail_nonneg sp.epF.hostTx_valid sp.hE pl.hτ bud.hBp_can bud.hEp_can)
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_
        (by linarith [f.lossProbability_nonneg m.sender j, sp.jbF.pkt_nonneg _ bud.hb_pkt_old]))
      rw [Nat.card_Ico]; exact_mod_cast (show (b - pl.M_abs) - (b - (p.cacheCap - 1)) ≤ C_old by
        dsimp only [C_old]; omega)
    have hm_t0sub : Measurable fun d : Draw H R => readyAtM f b d - pl.gHiOld :=
      (measurable_readyAtM f b).sub_const pl.gHiOld
    have hcd_t0sub : ∀ d, (fun d' => readyAtM f b d' - pl.gHiOld) (keepDraw (clockDevParts H R) d)
        = readyAtM f b d - pl.gHiOld := fun d => by simp only [keepDraw_clockDev_readyAtM]
    have h4 := measure_wiredArqTrig_inter_txSup_le hD p la b sp m.sender hm_t0sub hcd_t0sub
      hgHi_nn (sp.jbF.tx_le _ bud.hb_tx_old)
    have h5 := measure_wiredArqTrig_inter_ownSup_le hD p la b sp m.sender j hm_t0sub hcd_t0sub
      hgHi_nn (sp.jbF.own_le _ bud.hb_own_old)
    have h6 := measure_wiredArqTrig_inter_rxSup_le hD p la b sp j hm_t0sub hcd_t0sub
      hgHi_nn (sp.jbF.rx_le _ bud.hb_rx_old)
    have hsub : {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ wiredBadOldNonOut pl sp bud la b}
        ⊆ (({ω | D ω ∈ wiredArqTrig f p la j b
              ∧ 0 < backlogM ((D ω).hostPaused m.sender) (pl.oldCut b (D ω))}
          ∪ {ω | D ω ∈ wiredArqTrig f p la j b
              ∧ 0 < backlogM ((D ω).linkPaused m.sender j) (pl.oldCut b (D ω))})
          ∪ {ω | D ω ∈ wiredArqTrig f p la j b
              ∧ D ω ∈ ⋃ s ∈ Finset.Ico (b - (p.cacheCap - 1)) (b - pl.M_abs),
                  canSendSoonBad f pl.τ bud.Bp_can s
                  ∪ ((handoverRule f p j s).message
                      (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p)
                      m f la (handoverRule_decided f p j s)).sentIn Set.univ A})
          ∪ ({ω | D ω ∈ wiredArqTrig f p la j b
              ∧ D ω ∈ redrawnSupSet (fun d => d.txJitterCount m.sender)
                  (fun d => d.txJitterLevel m.sender) (fun d => readyAtM f b d - pl.gHiOld)
                  pl.gHiOld bud.b_tx_old}
          ∪ ({ω | D ω ∈ wiredArqTrig f p la j b
              ∧ D ω ∈ redrawnSupSet (fun d => d.jitterCount m.sender j)
                  (fun d => d.jitterLevel m.sender j) (fun d => readyAtM f b d - pl.gHiOld)
                  pl.gHiOld bud.b_own_old}
          ∪ {ω | D ω ∈ wiredArqTrig f p la j b
              ∧ D ω ∈ redrawnSupSet (fun d => d.rxJitterCount j)
                  (fun d => d.rxJitterLevel j) (fun d => readyAtM f b d - pl.gHiOld)
                  pl.gHiOld bud.b_rx_old})) := by
      rintro ω ⟨htr, hmem⟩
      unfold wiredBadOldNonOut at hmem; simp only [hM, ↓reduceIte] at hmem
      rcases hmem with ((((h | h) | h) | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl ⟨htr, h⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨htr, h⟩))
      · exact Or.inl (Or.inr ⟨htr, h⟩)
      · exact Or.inr (Or.inl ⟨htr, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨htr, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨htr, h⟩))
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans
        (add_le_add ((measure_union_le _ _).trans (add_le_add h1 h2)) h3))
      ((measure_union_le _ _).trans (add_le_add h4 ((measure_union_le _ _).trans
        (add_le_add h5 h6)))) |>.trans_eq ?_))
    simp only [← mul_add]
    congr 1
    have hn1 := sp.epF.hostTx_valid.load_nonneg
    have hn2 := sp.epF.linkPause_valid.load_nonneg
    have hcan_nn : 0 ≤ canFail :=
      add_nonneg (readyAtTail_nonneg m sp.hsubD.θ_pos (by linarith [sp.hsubD.one_le_M]))
        (canPauseTail_nonneg sp.epF.hostTx_valid sp.hE pl.hτ bud.hBp_can bud.hEp_can)
    have hn3 : 0 ≤ (C_old : ℝ) * (canFail + f.lossProbability m.sender j
        + sp.jbF.pktTail bud.b_pkt_old) :=
      mul_nonneg (Nat.cast_nonneg _)
        (by linarith [f.lossProbability_nonneg m.sender j, sp.jbF.pkt_nonneg _ bud.hb_pkt_old])
    have hn4 : 0 ≤ (1 + f.txJitterRate m.sender * pl.gHiOld) * sp.jbF.txTail bud.b_tx_old :=
      mul_nonneg (add_nonneg zero_le_one (mul_nonneg (f.txJitterRate_nonneg _) hgHi_nn))
        (sp.jbF.tx_nonneg _ bud.hb_tx_old)
    have hn5 : 0 ≤ (1 + f.jitterRate m.sender j * pl.gHiOld) * sp.jbF.ownTail bud.b_own_old :=
      mul_nonneg (add_nonneg zero_le_one (mul_nonneg (f.jitterRate_pos _ _).le hgHi_nn))
        (sp.jbF.own_nonneg _ bud.hb_own_old)
    have hn6 : 0 ≤ (1 + f.rxJitterRate j * pl.gHiOld) * sp.jbF.rxTail bud.b_rx_old :=
      mul_nonneg (add_nonneg zero_le_one (mul_nonneg (f.rxJitterRate_nonneg _) hgHi_nn))
        (sp.jbF.rx_nonneg _ bud.hb_rx_old)
    rw [← ENNReal.ofReal_add hn1 hn2, ← ENNReal.ofReal_add (add_nonneg hn1 hn2) hn3,
      ← ENNReal.ofReal_add hn5 hn6, ← ENNReal.ofReal_add hn4 (add_nonneg hn5 hn6),
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg hn1 hn2) hn3)
        (add_nonneg hn4 (add_nonneg hn5 hn6))]
    congr 1; ring
  · have hEmpty : {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ wiredBadOldNonOut pl sp bud la b}
        = ∅ := by ext ω; simp [wiredBadOldNonOut, hM]
    rw [hEmpty, measure_empty]; exact bot_le

omit [DecidableEq H] [Fintype H] [MeasurableSpace H] [DiscreteMeasurableSpace H] in
/-- `wiredPrevRevSuccBound bud` is nonnegative. -/
theorem wiredPrevRevSuccBound_nonneg {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WiredArqPlan m f p j L} {sp : WiredArqSpecs m f j}
    (bud : WiredArqProbBudget pl sp) :
    0 ≤ wiredPrevRevSuccBound bud := by
  unfold wiredPrevRevSuccBound
  set D1 := pl.prevRevSlack 1
  set tk := Real.exp (-m.clockTolerance) * p.tick
  set c2 := bud.c_hpj + bud.c_lp
  set c6 := bud.c_hpj + bud.c_lp + bud.c_out + bud.c_tx + bud.c_own + bud.c_pkt
  set c7 := c6 + bud.c_rx
  have hc2 : 0 ≤ c2 := by linarith [bud.hc_hpj, bud.hc_lp]
  have hc6 : 0 ≤ c6 := by
    linarith [bud.hc_hpj, bud.hc_lp, bud.hc_out, bud.hc_tx, bud.hc_own, bud.hc_pkt]
  have hc7 : 0 ≤ c7 := by linarith [bud.hc_rx]
  have h_a := longerGeomBound_nonneg sp.epF.hostRx_valid sp.hE
    (mul_nonneg bud.hc_hpj.le bud.hD1_nn) bud.hcv_hpj_1 bud.hcv_hpj_2 bud.hcv_hpj_3
  have h_b := longerGeomBound_nonneg sp.hlpR sp.hE
    (mul_nonneg (div_nonneg bud.hc_lp.le zero_le_two) bud.hD1_nn)
    bud.hcv_lp_l1 bud.hcv_lp_l2 bud.hcv_lp_l3
  have h_c := epIncGeomBound_nonneg sp.hlpR sp.hE (mul_nonneg bud.hc_hpj.le bud.hD1_nn)
    (mul_nonneg bud.hc_hpj.le bud.htk_pos.le)
    (mul_nonneg (div_nonneg bud.hc_lp.le zero_le_two) bud.hD1_nn)
    (mul_pos (div_pos bud.hc_lp zero_lt_two) bud.htk_pos) bud.hcv_lp_γ0
    bud.hcv_lp_i1 bud.hcv_lp_i2 bud.hcv_lp_i3
  have h_d := longerGeomBound_nonneg sp.houtR sp.hE
    (mul_nonneg (div_nonneg bud.hc_out.le zero_le_two) bud.hD1_nn)
    bud.hcv_out_l1 bud.hcv_out_l2 bud.hcv_out_l3
  have h_e := epIncGeomBound_nonneg sp.houtR sp.hE (mul_nonneg hc2 bud.hD1_nn)
    (mul_nonneg hc2 bud.htk_pos.le)
    (mul_nonneg (div_nonneg bud.hc_out.le zero_le_two) bud.hD1_nn)
    (mul_pos (div_pos bud.hc_out zero_lt_two) bud.htk_pos) bud.hcv_out_γ0
    bud.hcv_out_i1 bud.hcv_out_i2 bud.hcv_out_i3
  have h_f := longerGeomBound_nonneg sp.epF.hostTx_valid sp.hE
    (mul_nonneg (div_nonneg bud.hc_hp0.le zero_le_two) bud.hD1_nn)
    bud.hcv_hp0_l1 bud.hcv_hp0_l2 bud.hcv_hp0_l3
  have h_g := epIncGeomBound_nonneg sp.epF.hostTx_valid sp.hE
    (add_nonneg (f.roundTrip_pos j m.sender).le (mul_nonneg hc7 bud.hD1_nn))
    (mul_nonneg hc7 bud.htk_pos.le)
    (mul_nonneg (div_nonneg bud.hc_hp0.le zero_le_two) bud.hD1_nn)
    (mul_pos (div_pos bud.hc_hp0 zero_lt_two) bud.htk_pos) bud.hcv_hp0_γ0
    bud.hcv_hp0_i1 bud.hcv_hp0_i2 bud.hcv_hp0_i3
  have h_tx : 0 ≤ (sp.txR_exp.C * (1 + f.txJitterRate j * (bud.c_hpj * D1))
        + 2 * (sp.txR_exp.C * f.txJitterRate j * (bud.c_hpj * tk))
          / (sp.txR_exp.θ * (bud.c_tx * tk)))
      * sp.E (sp.txR_exp.θ * (bud.c_tx * D1))
      / (1 - sp.E (sp.txR_exp.θ * (bud.c_tx * tk) / 2)) :=
    div_nonneg (mul_nonneg (add_nonneg (mul_nonneg sp.txR_exp.hC (add_nonneg zero_le_one
      (mul_nonneg (f.txJitterRate_nonneg j) (mul_nonneg bud.hc_hpj.le bud.hD1_nn))))
      (div_nonneg (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg sp.txR_exp.hC
        (f.txJitterRate_nonneg j)) (mul_nonneg bud.hc_hpj.le bud.htk_pos.le)))
        (mul_pos sp.txR_exp.hθ (mul_pos bud.hc_tx bud.htk_pos)).le))
      ((Real.exp_pos _).le.trans (sp.hE _ (mul_nonneg sp.txR_exp.hθ.le
        (mul_nonneg bud.hc_tx.le bud.hD1_nn))))) (sub_pos.2 bud.hcv_tx).le
  have h_own : 0 ≤ (sp.ownR_exp.C * (1 + f.jitterRate j m.sender * (c2 * D1))
        + 2 * (sp.ownR_exp.C * f.jitterRate j m.sender * (c2 * tk))
          / (sp.ownR_exp.θ * (bud.c_own * tk)))
      * sp.E (sp.ownR_exp.θ * (bud.c_own * D1))
      / (1 - sp.E (sp.ownR_exp.θ * (bud.c_own * tk) / 2)) :=
    div_nonneg (mul_nonneg (add_nonneg (mul_nonneg sp.ownR_exp.hC (add_nonneg zero_le_one
      (mul_nonneg (f.jitterRate_pos j m.sender).le (mul_nonneg hc2 bud.hD1_nn))))
      (div_nonneg (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg sp.ownR_exp.hC
        (f.jitterRate_pos j m.sender).le) (mul_nonneg hc2 bud.htk_pos.le)))
        (mul_pos sp.ownR_exp.hθ (mul_pos bud.hc_own bud.htk_pos)).le))
      ((Real.exp_pos _).le.trans (sp.hE _ (mul_nonneg sp.ownR_exp.hθ.le
        (mul_nonneg bud.hc_own.le bud.hD1_nn))))) (sub_pos.2 bud.hcv_own).le
  have h_pkt : 0 ≤ sp.pktR_exp.C * sp.E (sp.pktR_exp.θ * (bud.c_pkt * D1))
      / (1 - sp.E (sp.pktR_exp.θ * (bud.c_pkt * tk) / 2)) :=
    div_nonneg (mul_nonneg sp.pktR_exp.hC ((Real.exp_pos _).le.trans (sp.hE _
      (mul_nonneg sp.pktR_exp.hθ.le (mul_nonneg bud.hc_pkt.le bud.hD1_nn)))))
      (sub_pos.2 bud.hcv_pkt).le
  have h_rx : 0 ≤ (sp.rx0_exp.C * (1 + f.rxJitterRate m.sender
        * (f.roundTrip j m.sender + c6 * D1))
        + 2 * (sp.rx0_exp.C * f.rxJitterRate m.sender * (c6 * tk))
          / (sp.rx0_exp.θ * (bud.c_rx * tk)))
      * sp.E (sp.rx0_exp.θ * (bud.c_rx * D1))
      / (1 - sp.E (sp.rx0_exp.θ * (bud.c_rx * tk) / 2)) :=
    div_nonneg (mul_nonneg (add_nonneg (mul_nonneg sp.rx0_exp.hC (add_nonneg zero_le_one
      (mul_nonneg (f.rxJitterRate_nonneg _) (add_nonneg (f.roundTrip_pos j m.sender).le
        (mul_nonneg hc6 bud.hD1_nn)))))
      (div_nonneg (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg sp.rx0_exp.hC
        (f.rxJitterRate_nonneg _)) (mul_nonneg hc6 bud.htk_pos.le)))
        (mul_pos sp.rx0_exp.hθ (mul_pos bud.hc_rx bud.htk_pos)).le))
      ((Real.exp_pos _).le.trans (sp.hE _ (mul_nonneg sp.rx0_exp.hθ.le
        (mul_nonneg bud.hc_rx.le bud.hD1_nn))))) (sub_pos.2 bud.hcv_rx).le
  dsimp only; linarith

omit [DecidableEq H] [Fintype H] [MeasurableSpace H] [DiscreteMeasurableSpace H] in
private theorem wiredArqNonOut_terms_nonneg {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WiredArqPlan m f p j L} {sp : WiredArqSpecs m f j}
    (bud : WiredArqProbBudget pl sp) :
    (0 ≤ readyAtTail m sp.θd sp.Md pl.τ
      + canPauseTail sp.epF.hostTx sp.E sp.Ep pl.τ bud.Bp_can)
    ∧ (0 ≤ sp.epF.hostTx.rate * pl.t_retx_hi_off + sp.epF.linkPause.rate * pl.t_retx_hi_off
      + (sp.epF.hostRx.load + sp.epF.hostRx.rate * L)
      + (pl.N_t : ℝ) * (sp.lpR.load + sp.outR.load))
    ∧ (0 ≤ f.lossProbability m.sender j + sp.jbF.txTail bud.b_tx_tr
      + staircaseStep bud.m_op_tr sp.jbF.ownTail sp.jbF.pktTail bud.b_op_tr
      + (1 + f.rxJitterRate j * (f.roundTrip m.sender j + bud.b_tx_tr + bud.b_op_tr))
          * sp.jbF.rxTail bud.b_rx_tr)
    ∧ (0 ≤ (1 + ((if 3 ≤ pl.N_t then pl.M_abs else 0 : ℕ) : ℝ))
        * (f.lossProbability m.sender j + sp.jbF.pktTail bud.b_pkt_rx)
      + (1 + f.txJitterRate m.sender * pl.t_retx_hi_off) * sp.jbF.txTail bud.b_tx_rx
      + (1 + f.jitterRate m.sender j * pl.t_retx_hi_off) * sp.jbF.ownTail bud.b_own_rx
      + (1 + f.rxJitterRate j * L) * sp.jbF.rxTail bud.b_rx_rx)
    ∧ (0 ≤ (pl.N_t : ℝ) * (f.lossProbability j m.sender + sp.jbR.txTail bud.b_tx_rev
      + staircaseStep bud.m_op_rev sp.jbR.ownTail sp.jbR.pktTail bud.b_op_rev
      + (1 + f.rxJitterRate m.sender * (f.roundTrip j m.sender + bud.b_tx_rev + bud.b_op_rev))
          * sp.jbR.rxTail bud.b_rx_rev))
    ∧ (0 ≤ sp.epF.hostRx.load + sp.lpR.load + sp.outR.load + sp.epF.hostTx.load
      + sp.epF.hostTx.rate * (f.roundTrip j m.sender + pl.prevRevSlack 0)
      + sp.jbR.txTail bud.b_tx_p0
      + staircaseStep bud.m_p0_op sp.jbR.ownTail sp.jbR.pktTail bud.b_op_p0
      + (1 + f.rxJitterRate m.sender * (f.roundTrip j m.sender + bud.b_tx_p0 + bud.b_op_p0))
          * sp.jbR.rxTail bud.b_rx_p0)
    ∧ (0 ≤ wiredPrevRevSuccBound bud)
    ∧ (0 ≤ sp.epF.hostTx.load + sp.epF.linkPause.load
      + ((p.cacheCap - 1 - pl.M_abs : ℕ) : ℝ)
          * ((readyAtTail m sp.θd sp.Md pl.τ
              + canPauseTail sp.epF.hostTx sp.E sp.Ep pl.τ bud.Bp_can)
            + f.lossProbability m.sender j + sp.jbF.pktTail bud.b_pkt_old)
      + (1 + f.txJitterRate m.sender * pl.gHiOld) * sp.jbF.txTail bud.b_tx_old
      + (1 + f.jitterRate m.sender j * pl.gHiOld) * sp.jbF.ownTail bud.b_own_old
      + (1 + f.rxJitterRate j * pl.gHiOld) * sp.jbF.rxTail bud.b_rx_old) := by
  have hgHi_nn : 0 ≤ pl.gHiOld := by
    unfold WiredArqPlan.gHiOld
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le
      (div_nonneg (Nat.cast_nonneg _) m.rate_pos.le)) pl.hτ
  have hn1 : 0 ≤ readyAtTail m sp.θd sp.Md pl.τ
      + canPauseTail sp.epF.hostTx sp.E sp.Ep pl.τ bud.Bp_can :=
    add_nonneg (readyAtTail_nonneg m sp.hsubD.θ_pos (by linarith [sp.hsubD.one_le_M]))
      (canPauseTail_nonneg sp.epF.hostTx_valid sp.hE pl.hτ bud.hBp_can bud.hEp_can)
  refine ⟨hn1, ?_, ?_, ?_, ?_, ?_, wiredPrevRevSuccBound_nonneg bud, ?_⟩
  · have := sp.epF.hostTx_valid.rate_nonneg; have := sp.epF.linkPause_valid.rate_nonneg
    have := sp.epF.hostRx_valid.load_nonneg; have := sp.epF.hostRx_valid.rate_nonneg
    have := sp.hlpR.load_nonneg; have := sp.houtR.load_nonneg
    have := bud.ht_retx_nn; have := bud.hL_nn; positivity
  · have := f.lossProbability_nonneg m.sender j; have := sp.jbF.tx_nonneg _ bud.hb_tx_tr
    have := staircaseStep_nonneg (m := bud.m_op_tr) bud.hb_op_tr
      (fun _ hx => sp.jbF.own_nonneg _ hx) (fun _ hy => sp.jbF.pkt_nonneg _ hy)
    have := f.rxJitterRate_nonneg j; have := (f.roundTrip_pos m.sender j).le
    have := bud.hb_tx_tr; have := bud.hb_op_tr
    have := sp.jbF.rx_nonneg _ bud.hb_rx_tr; positivity
  · have := f.lossProbability_nonneg m.sender j; have := sp.jbF.pkt_nonneg _ bud.hb_pkt_rx
    have := f.txJitterRate_nonneg m.sender; have := sp.jbF.tx_nonneg _ bud.hb_tx_rx
    have := (f.jitterRate_pos m.sender j).le; have := sp.jbF.own_nonneg _ bud.hb_own_rx
    have := f.rxJitterRate_nonneg j; have := sp.jbF.rx_nonneg _ bud.hb_rx_rx
    have := bud.ht_retx_nn; have := bud.hL_nn; positivity
  · have := f.lossProbability_nonneg j m.sender; have := sp.jbR.tx_nonneg _ bud.hb_tx_rev
    have := staircaseStep_nonneg (m := bud.m_op_rev) bud.hb_op_rev
      (fun _ hx => sp.jbR.own_nonneg _ hx) (fun _ hy => sp.jbR.pkt_nonneg _ hy)
    have := f.rxJitterRate_nonneg m.sender; have := (f.roundTrip_pos j m.sender).le
    have := bud.hb_tx_rev; have := bud.hb_op_rev
    have := sp.jbR.rx_nonneg _ bud.hb_rx_rev; positivity
  · have := sp.epF.hostRx_valid.load_nonneg; have := sp.hlpR.load_nonneg
    have := sp.houtR.load_nonneg
    have := sp.epF.hostTx_valid.load_nonneg; have := sp.epF.hostTx_valid.rate_nonneg
    have hD0 : 0 ≤ pl.prevRevSlack 0 := by
      linarith [bud.hb_tx_p0, bud.hb_op_p0, bud.hb_rx_p0, bud.hsum_p0]
    have := sp.jbR.tx_nonneg _ bud.hb_tx_p0
    have := staircaseStep_nonneg (m := bud.m_p0_op) bud.hb_op_p0
      (fun _ hx => sp.jbR.own_nonneg _ hx) (fun _ hy => sp.jbR.pkt_nonneg _ hy)
    have := f.rxJitterRate_nonneg m.sender; have := (f.roundTrip_pos j m.sender).le
    have := bud.hb_tx_p0; have := bud.hb_op_p0
    have := sp.jbR.rx_nonneg _ bud.hb_rx_p0; positivity
  · have := sp.epF.hostTx_valid.load_nonneg; have := sp.epF.linkPause_valid.load_nonneg
    have := f.lossProbability_nonneg m.sender j; have := sp.jbF.pkt_nonneg _ bud.hb_pkt_old
    have := f.txJitterRate_nonneg m.sender; have := sp.jbF.tx_nonneg _ bud.hb_tx_old
    have := (f.jitterRate_pos m.sender j).le; have := sp.jbF.own_nonneg _ bud.hb_own_old
    have := f.rxJitterRate_nonneg j; have := sp.jbF.rx_nonneg _ bud.hb_rx_old; positivity

omit [DecidableEq H] [Fintype H] [MeasurableSpace H] [DiscreteMeasurableSpace H] in
/-- `wiredArqNonOutCond bud` is nonnegative. -/
theorem wiredArqNonOutCond_nonneg {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WiredArqPlan m f p j L} {sp : WiredArqSpecs m f j}
    (bud : WiredArqProbBudget pl sp) :
    0 ≤ wiredArqNonOutCond bud := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := wiredArqNonOut_terms_nonneg bud
  unfold wiredArqNonOutCond; dsimp only; linarith

omit [DecidableEq H] [Fintype H] [MeasurableSpace H] [DiscreteMeasurableSpace H] in
/-- `wiredArqNonOutProb bud` is nonnegative. -/
theorem wiredArqNonOutProb_nonneg {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WiredArqPlan m f p j L} {sp : WiredArqSpecs m f j}
    (bud : WiredArqProbBudget pl sp) :
    0 ≤ wiredArqNonOutProb bud := by
  unfold wiredArqNonOutProb
  exact add_nonneg
    (mul_nonneg (f.lossProbability_nonneg m.sender j)
      (add_nonneg sp.epF.hostTx_valid.load_nonneg sp.epF.linkPause_valid.load_nonneg))
    (mul_nonneg (add_nonneg sp.houtF.load_nonneg (f.lossProbability_nonneg m.sender j))
      (wiredArqNonOutCond_nonneg bud))

/-- **Master non-outage failure probability bound (`measure_wiredArqTrig_inter_nonOut_le`):**
combines all 9 named non-outage clauses of `WiredArqGood` under `wiredArqTrig`. -/
theorem measure_wiredArqTrig_inter_nonOut_le (hD : Prior m f P D) (p : ProtocolParams ℝ)
    (la : ℕ+) {j : H} {L : ℝ} (b : ℕ) (pl : WiredArqPlan m f p j L)
    (sp : WiredArqSpecs m f j) (bud : WiredArqProbBudget pl sp) :
    P {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ wiredArqNonOutBad pl sp bud la b}
      ≤ ENNReal.ofReal (wiredArqNonOutProb bud) := by
  have h0 := measure_wiredBadDropBacklog_le hD p la b sp
  have h1 := measure_wiredArqTrig_inter_canSendSoonBad_le hD p la b sp pl.hτ bud.hBp_can
    bud.hEp_can (b + pl.k_trig)
  have h2 := measure_wiredBadEpClauses_le hD p la b pl sp bud
  have h3 := measure_wiredBadTrigOk_le hD p la b pl sp bud
  have h4 := measure_wiredBadRetxOk_le hD p la b pl sp bud
  have h5 := measure_wiredBadRevOk_le hD p la b pl sp bud
  have h6 := measure_wiredBadPrevRev0_le hD p la b pl sp bud
  have h7 := measure_wiredBadPrevRevSucc_le hD p la b pl sp bud
  have h8 := measure_wiredBadOldNonOut_le hD p la b pl sp bud
  have hsub : {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ wiredArqNonOutBad pl sp bud la b}
      ⊆ {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ wiredBadDropBacklog f j b}
        ∪ ((({ω | D ω ∈ wiredArqTrig f p la j b
                ∧ D ω ∈ canSendSoonBad f pl.τ bud.Bp_can (b + pl.k_trig)}
          ∪ {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ wiredBadEpClauses pl b})
          ∪ ({ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ wiredBadTrigOk pl sp bud la b}
          ∪ {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ wiredBadRetxOk pl sp bud la b}))
        ∪ (({ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ wiredBadRevOk pl sp bud la b}
          ∪ {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ wiredBadPrevRev0 pl sp bud la b})
          ∪ ({ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ wiredBadPrevRevSucc pl sp bud la b}
          ∪ {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ wiredBadOldNonOut pl sp bud la b}))) := by
    rintro ω ⟨htr, (((((((h | h) | h) | h) | h) | h) | h) | h) | h⟩
    · exact Or.inl ⟨htr, h⟩
    · exact Or.inr (Or.inl (Or.inl (Or.inl ⟨htr, h⟩)))
    · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨htr, h⟩)))
    · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨htr, h⟩)))
    · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨htr, h⟩)))
    · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨htr, h⟩)))
    · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨htr, h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨htr, h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨htr, h⟩)))
  have hstep : P {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ wiredArqNonOutBad pl sp bud la b}
      ≤ ENNReal.ofReal (f.lossProbability m.sender j
          * (sp.epF.hostTx.load + sp.epF.linkPause.load))
        + (ENNReal.ofReal sp.outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
          * (((ENNReal.ofReal (readyAtTail m sp.θd sp.Md pl.τ
                  + canPauseTail sp.epF.hostTx sp.E sp.Ep pl.τ bud.Bp_can)
              + ENNReal.ofReal (sp.epF.hostTx.rate * pl.t_retx_hi_off
                  + sp.epF.linkPause.rate * pl.t_retx_hi_off
                  + (sp.epF.hostRx.load + sp.epF.hostRx.rate * L)
                  + (pl.N_t : ℝ) * (sp.lpR.load + sp.outR.load)))
              + (ENNReal.ofReal (f.lossProbability m.sender j + sp.jbF.txTail bud.b_tx_tr
                  + staircaseStep bud.m_op_tr sp.jbF.ownTail sp.jbF.pktTail bud.b_op_tr
                  + (1 + f.rxJitterRate j * (f.roundTrip m.sender j + bud.b_tx_tr + bud.b_op_tr))
                      * sp.jbF.rxTail bud.b_rx_tr)
                + ENNReal.ofReal ((1 + ((if 3 ≤ pl.N_t then pl.M_abs else 0 : ℕ) : ℝ))
                      * (f.lossProbability m.sender j + sp.jbF.pktTail bud.b_pkt_rx)
                    + (1 + f.txJitterRate m.sender * pl.t_retx_hi_off) * sp.jbF.txTail bud.b_tx_rx
                    + (1 + f.jitterRate m.sender j * pl.t_retx_hi_off) * sp.jbF.ownTail bud.b_own_rx
                    + (1 + f.rxJitterRate j * L) * sp.jbF.rxTail bud.b_rx_rx)))
            + ((ENNReal.ofReal ((pl.N_t : ℝ) * (f.lossProbability j m.sender
                    + sp.jbR.txTail bud.b_tx_rev
                    + staircaseStep bud.m_op_rev sp.jbR.ownTail sp.jbR.pktTail bud.b_op_rev
                    + (1 + f.rxJitterRate m.sender
                        * (f.roundTrip j m.sender + bud.b_tx_rev + bud.b_op_rev))
                        * sp.jbR.rxTail bud.b_rx_rev))
                + ENNReal.ofReal (sp.epF.hostRx.load + sp.lpR.load + sp.outR.load
                    + sp.epF.hostTx.load
                    + sp.epF.hostTx.rate * (f.roundTrip j m.sender + pl.prevRevSlack 0)
                    + sp.jbR.txTail bud.b_tx_p0
                    + staircaseStep bud.m_p0_op sp.jbR.ownTail sp.jbR.pktTail bud.b_op_p0
                    + (1 + f.rxJitterRate m.sender
                        * (f.roundTrip j m.sender + bud.b_tx_p0 + bud.b_op_p0))
                        * sp.jbR.rxTail bud.b_rx_p0))
              + (ENNReal.ofReal (wiredPrevRevSuccBound bud)
                + ENNReal.ofReal (sp.epF.hostTx.load + sp.epF.linkPause.load
                    + ((p.cacheCap - 1 - pl.M_abs : ℕ) : ℝ)
                        * ((readyAtTail m sp.θd sp.Md pl.τ
                            + canPauseTail sp.epF.hostTx sp.E sp.Ep pl.τ bud.Bp_can)
                          + f.lossProbability m.sender j + sp.jbF.pktTail bud.b_pkt_old)
                    + (1 + f.txJitterRate m.sender * pl.gHiOld) * sp.jbF.txTail bud.b_tx_old
                    + (1 + f.jitterRate m.sender j * pl.gHiOld) * sp.jbF.ownTail bud.b_own_old
                    + (1 + f.rxJitterRate j * pl.gHiOld) * sp.jbF.rxTail bud.b_rx_old)))) := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add h0 ?_))
    refine (measure_union_le _ _).trans ((add_le_add
      ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add h1 h2))
        ((measure_union_le _ _).trans (add_le_add h3 h4))))
      ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add h5 h6))
        ((measure_union_le _ _).trans (add_le_add h7 h8))))).trans_eq ?_)
    simp only [← mul_add]
  refine hstep.trans_eq ?_
  obtain ⟨hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8⟩ := wiredArqNonOut_terms_nonneg bud
  rw [← ENNReal.ofReal_add hn1 hn2, ← ENNReal.ofReal_add hn3 hn4,
    ← ENNReal.ofReal_add (add_nonneg hn1 hn2) (add_nonneg hn3 hn4),
    ← ENNReal.ofReal_add hn5 hn6, ← ENNReal.ofReal_add hn7 hn8,
    ← ENNReal.ofReal_add (add_nonneg hn5 hn6) (add_nonneg hn7 hn8),
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg hn1 hn2) (add_nonneg hn3 hn4))
      (add_nonneg (add_nonneg hn5 hn6) (add_nonneg hn7 hn8)),
    ← ENNReal.ofReal_add sp.houtF.load_nonneg (f.lossProbability_nonneg m.sender j),
    ← ENNReal.ofReal_mul (add_nonneg sp.houtF.load_nonneg (f.lossProbability_nonneg m.sender j)),
    ← ENNReal.ofReal_add (mul_nonneg (f.lossProbability_nonneg m.sender j)
      (add_nonneg sp.epF.hostTx_valid.load_nonneg sp.epF.linkPause_valid.load_nonneg))
      (mul_nonneg (add_nonneg sp.houtF.load_nonneg (f.lossProbability_nonneg m.sender j))
        (by linarith))]
  unfold wiredArqNonOutProb wiredArqNonOutCond
  congr 1; ring

end NonOutProofs

end WiredNonOutBudget

end Unisono.Solutions.Adaptive
