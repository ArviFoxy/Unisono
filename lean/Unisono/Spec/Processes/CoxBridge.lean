-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Spec.Processes.CoxKernel
public import Unisono.Spec.Models.UnifiedWorldKernelBridge
public import Unisono.Spec.Models.UnifiedWorldLaws

/-!
# The marked proposal rates in the native queue sampler

Condition on the load path and a regime. Compute the probability of each
selection under the world's uniform law. Substituting the resulting rates
in the existing switched Cox construction gives each of its eight queues.
The law of the native pseudorandom event sequence remains outside this proof.
-/
@[expose] public noncomputable section

namespace Unisono.Spec.Processes.Cox
open MeasureTheory
open Unisono.Spec.UnifiedWorld Unisono.Spec.UnifiedWorld.PathSample

private theorem uniform_lt (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    unitUniform.real (Set.Iio x) = x := by
  have he : Set.Ioo (0 : ℝ) 1 ∩ Set.Iio x = Set.Ioo 0 x := by
    ext u
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_le hx.2⟩, h.2⟩⟩
  unfold Measure.real unitUniform
  rw [ProbabilityTheory.cond_apply measurableSet_Ioo, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_one, inv_one, one_mul, he, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal hx.1]

open Unisono.Spec.UnifiedWorldKernel in
private theorem select_real (p : Regime ℝ) (load u : ℝ) :
    p.select load u = if u < load / p.cap then
      some (if u < p.weight * (load / p.cap) then .first else .second)
    else none := by
  simp only [Regime.select, sDiv, sMul, AlgScalar.div, AlgScalar.mul, AlgScalar.lt,
    decide_eq_true_eq]

/-- Rate of proposed events times the probability of taking this branch. -/
def Regime.markedRate (p : Regime ℝ) (load : ℝ) (c : Component) : ℝ :=
  p.rate * unitUniform.real {u | p.select load u = some c}

/-- Both component rates, including the zero-load and full-load cases.
The normalization uses the actual weighted mean duration. -/
theorem marked_rates (p : Regime ℝ) (load : ℝ) (hc : 0 < p.cap)
    (hl : load ∈ Set.Icc 0 p.cap) (hw : p.weight ∈ Set.Icc (0 : ℝ) 1) :
    p.markedRate load .first = p.weight * load / p.mean ∧
    p.markedRate load .second = (1 - p.weight) * load / p.mean := by
  let k := load / p.cap
  let a := p.weight * k
  have hk : k ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hl.1 hc.le, (div_le_one hc).mpr hl.2⟩
  have hle : a ≤ k := mul_le_of_le_one_left hk.1 hw.2
  have ha : a ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg hw.1 hk.1, hle.trans hk.2⟩
  have h₁ : {u | p.select load u = some .first} = Set.Iio a := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Iio, select_real]
    by_cases hu : u < a
    · rw [ite_eq_left (hu.trans_le hle), ite_eq_left hu]
      exact iff_of_true rfl hu
    · rw [ite_eq_right hu]
      split <;> simp [hu]
  have h₂ : {u | p.select load u = some .second} = Set.Iio k \ Set.Iio a := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_Iio, select_real]
    change (if u < k then some (if u < a then Component.first else .second) else none) =
      some .second ↔ u < k ∧ ¬u < a
    by_cases hu : u < k
    · by_cases ha' : u < a <;> simp [hu, ha']
    · simp [hu]
  have hr : p.rate = p.cap / p.mean := rfl
  unfold Regime.markedRate
  rw [h₁, h₂, measureReal_sdiff (Set.Iio_subset_Iio hle) measurableSet_Iio,
    uniform_lt _ ha, uniform_lt _ hk, hr]
  unfold a k
  constructor <;> field_simp

/-- Evaluating the two marked intensities inside the world's existing
time change. This leaves its switches, service marks and tameness guard
unchanged. -/
def withMarkedRates (sw : ℝ → ℝ) (lam : ℝ) (p : ℤ → Regime ℝ) (load : ℤ → ℝ → ℝ)
    (path₁ path₂ : ℤ → ℝ → ℝ) : ℝ → ℝ :=
  switchedCox sw lam
    (fun m t => (p m).markedRate (load m t) .first)
    (fun m t => (p m).markedRate (load m t) .second)
    (fun m => (p m).first) (fun m => (p m).second) path₁ path₂

private theorem mixture_eq (sw : ℝ → ℝ) (lam cap : ℝ) (w d₁ d₂ : ℤ → ℝ)
    (load path₁ path₂ : ℤ → ℝ → ℝ) (hw : ∀ m, w m ∈ Set.Ioo (0 : ℝ) 1)
    (hl : ∀ m t, load m t ∈ Set.Ioo 0 cap) :
    withMarkedRates sw lam (fun m => ⟨cap, w m, d₁ m, d₂ m⟩) load path₁ path₂ =
      switchedCox sw lam
        (fun m t => w m * load m t / (w m * d₁ m + (1-w m) * d₂ m))
        (fun m t => (1-w m) * load m t / (w m * d₁ m + (1-w m) * d₂ m))
        d₁ d₂ path₁ path₂ := by
  have rates (m t) := marked_rates ⟨cap, w m, d₁ m, d₂ m⟩ (load m t)
    ((hl m t).1.trans (hl m t).2) (Set.Ioo_subset_Icc_self (hl m t))
    (Set.Ioo_subset_Icc_self (hw m))
  unfold withMarkedRates
  exact congrArg₂ (fun r s => switchedCox sw lam r s d₁ d₂ path₁ path₂)
    (funext fun m => funext fun t => (rates m t).1)
    (funext fun m => funext fun t => (rates m t).2)

private theorem single_eq (sw : ℝ → ℝ) (lam : ℝ) (load d : ℤ → ℝ)
    (path₁ path₂ : ℤ → ℝ → ℝ) (hl : ∀ m, 0 < load m) :
    withMarkedRates sw lam (fun m => single (load m) (d m)) (fun m _ => load m) path₁ path₂ =
      switchedCox sw lam (fun m _ => load m / (2*d m)) (fun m _ => load m / (2*d m))
        d d path₁ path₂ := by
  have rates (m) := marked_rates (single (load m) (d m)) (load m) (hl m)
    ⟨(hl m).le, le_rfl⟩ (by change (1 : ℝ)/(1+1) ∈ Set.Icc (0:ℝ) 1; constructor <;> norm_num)
  have he (m) : (single (load m) (d m)).mean = d m := by
    change (1:ℝ)/(1+1) * d m + (1 - 1/(1+1)) * d m = _
    ring
  have hw (m) : (single (load m) (d m)).weight = 1/2 := by
    change (1:ℝ)/(1+1) = _
    norm_num
  have same (m : ℤ) (phase : Component) :
      (single (load m) (d m)).markedRate (load m) phase = load m / (2*d m) := by
    cases phase
    · rw [(rates m).1, he, hw]
      ring
    · rw [(rates m).2, he, hw]
      ring
  unfold withMarkedRates
  exact congrArg₂ (fun r s => switchedCox sw lam r s d d path₁ path₂)
    (funext fun m => funext fun _ => same m .first)
    (funext fun m => funext fun _ => same m .second)

-- The caller supplies the population. A global instance would choose a default.
set_option linter.concreteInstances false
variable {H : Type} {R : ℕ} [prior : WorldPrior ℝ] [support : TimingSupport prior]
  (θ : HyperPaths H R) (ω : DynPaths H R)

theorem host_pause_rates (h : H) :
    withMarkedRates (θ (.swHostCells h)) (hostSwRate θ h)
      (fun m => ⟨prior.hostLoadCap, hostPauseWeight θ h m,
        hostPauseMean₁ θ h m, hostPauseMean₂ θ h m⟩)
      (fun m t => hostBlockLoad θ h m t 0)
      (fun m => ω (.hostPauseCells h 0 m)) (fun m => ω (.hostPauseCells h 1 m)) =
    hostPaused θ ω h :=
  mixture_eq _ _ _ (hostPauseWeight θ h) (hostPauseMean₁ θ h) (hostPauseMean₂ θ h)
    (fun m t => hostBlockLoad θ h m t 0) _ _ (fun _ => sigmoid_mem _)
    (fun m t => hostBlockLoad_mem θ h m t 0)

theorem host_storm_rates (h : H) :
    withMarkedRates (θ (.swHostCells h)) (hostSwRate θ h)
      (fun m => ⟨prior.hostLoadCap, hostStormWeight θ h m,
        hostStormMean₁ θ h m, hostStormMean₂ θ h m⟩)
      (fun m t => hostBlockLoad θ h m t 1)
      (fun m => ω (.hostStormCells h 0 m)) (fun m => ω (.hostStormCells h 1 m)) =
    mediumStorm θ ω h :=
  mixture_eq _ _ _ (hostStormWeight θ h) (hostStormMean₁ θ h) (hostStormMean₂ θ h)
    (fun m t => hostBlockLoad θ h m t 1) _ _ (fun _ => sigmoid_mem _)
    (fun m t => hostBlockLoad_mem θ h m t 1)

theorem link_pause_rates (i j : H) :
    withMarkedRates (θ (.swLinkCells i j)) (linkSwRate θ i j)
      (fun m => ⟨prior.linkLoadCap, linkPauseWeight θ i j m,
        linkPauseMean₁ θ i j m, linkPauseMean₂ θ i j m⟩)
      (fun m t => linkBlockLoad θ i j m t 0)
      (fun m => ω (.linkPauseCells i j 0 m)) (fun m => ω (.linkPauseCells i j 1 m)) =
    linkPaused θ ω i j :=
  mixture_eq _ _ _ (linkPauseWeight θ i j) (linkPauseMean₁ θ i j) (linkPauseMean₂ θ i j)
    (fun m t => linkBlockLoad θ i j m t 0) _ _ (fun _ => sigmoid_mem _)
    (fun m t => linkBlockLoad_mem θ i j m t 0)

theorem outage_rates (i j : H) :
    withMarkedRates (θ (.swLinkCells i j)) (linkSwRate θ i j)
      (fun m => ⟨prior.linkLoadCap, outageWeight θ i j m,
        outageMean₁ θ i j m, outageMean₂ θ i j m⟩)
      (fun m t => linkBlockLoad θ i j m t 1)
      (fun m => ω (.outageCells i j 0 m)) (fun m => ω (.outageCells i j 1 m)) =
    outage θ ω i j :=
  mixture_eq _ _ _ (outageWeight θ i j) (outageMean₁ θ i j) (outageMean₂ θ i j)
    (fun m t => linkBlockLoad θ i j m t 1) _ _ (fun _ => sigmoid_mem _)
    (fun m t => linkBlockLoad_mem θ i j m t 1)

theorem burst_loss_rates (i j : H) :
    withMarkedRates (θ (.swLinkCells i j)) (linkSwRate θ i j)
      (fun m => ⟨prior.lossLoadCap, lossWeight θ i j m,
        lossMean₁ θ i j m, lossMean₂ θ i j m⟩)
      (lossLoadAt θ i j)
      (fun m => ω (.stormLossCells i j 0 m)) (fun m => ω (.stormLossCells i j 1 m)) =
    stormLoss θ ω i j :=
  mixture_eq _ _ _ (lossWeight θ i j) (lossMean₁ θ i j) (lossMean₂ θ i j)
    (lossLoadAt θ i j) _ _ (fun _ => sigmoid_mem _) (lossLoadAt_mem θ i j)

theorem channel_storm_rates :
    withMarkedRates (θ .swChannelCells) (chSwRate θ)
      (fun m => ⟨prior.channelLoadCap, channelWeight θ m, channelMean₁ θ m, channelMean₂ θ m⟩)
      (channelLoadAt θ) (fun m => ω (.chStormCells 0 m)) (fun m => ω (.chStormCells 1 m)) =
    channelStorm θ ω :=
  mixture_eq _ _ _ (channelWeight θ) (channelMean₁ θ) (channelMean₂ θ)
    (channelLoadAt θ) _ _ (fun _ => sigmoid_mem _) (channelLoadAt_mem θ)

theorem stall_rates (i j : H) :
    withMarkedRates (θ (.swLinkCells i j)) (linkSwRate θ i j)
      (fun m => single (macHolLoad θ i j m) (macHolMean θ i j m))
      (fun m _ => macHolLoad θ i j m)
      (fun m => ω (.macHolCells i j 0 m)) (fun m => ω (.macHolCells i j 1 m)) =
    macHolPaused θ ω i j :=
  single_eq _ _ (macHolLoad θ i j) (macHolMean θ i j) _ _
    (fun _ => mul_pos (support.fractions prior.stallCap (by simp [WorldPrior.fractions])).1
      (sigmoid_pos _))

theorem bias_rates (dep : Deployment H R) (x : Option (Fin R)) :
    withMarkedRates (θ (.swHostCells (devHost dep x))) (hostSwRate θ (devHost dep x))
      (fun m => single (devBiasLoad θ dep x m) (devBiasMean θ x m))
      (fun m _ => devBiasLoad θ dep x m)
      (fun m => ω (.devBiasCells x 0 m)) (fun m => ω (.devBiasCells x 1 m)) =
    devBiasEp θ ω dep x :=
  single_eq _ _ (devBiasLoad θ dep x) (devBiasMean θ x) _ _
    (fun _ => mul_pos (support.fractions prior.biasCap (by simp [WorldPrior.fractions])).1
      (sigmoid_pos _))

end Unisono.Spec.Processes.Cox
