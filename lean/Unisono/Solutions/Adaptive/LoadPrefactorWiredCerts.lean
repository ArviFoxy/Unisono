/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.LoadPrefactorCore

/-!
# Certified Load-Prefactor Miss & `coupledObj` Bounds — Wired, Asymmetric & Mixed Regimes

Certifies `(4 + 2, 4)` MDS-FEC + `K = 3` ARQ miss bounds and `coupledObj` upper bounds on
`piecewiseGrid5` for `wiredLan`, `asymmetricLan`, and `mixedSpeakerWifi` under both
`lowLatencyWeights` and `lipSyncWeights`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.StreamingWorld
open Unisono.Solutions.Regimes Unisono.Solutions.Optimal.V2

section WiredAndMixedCerts

local macro "ml0 " e:ident v:ident : tactic =>
  `(tactic| exact ep_minLonger_load (by norm_num [$e:term, $v:term,
    TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))

local macro "ml1 " ev:ident e:ident v:ident ", " u1:term ", " ut:term : tactic =>
  `(tactic| exact ep_minLonger_of_longer (ep_longer1_le_fast $ev rfl (u₁ := $u1) (ut := $ut)
    (by norm_num [$e:term, $v:term, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
      TwoPhaseEpisodes.ratio, TwoPhaseEpisodes.mgf, expSeries7])))

local macro "ml2 " ev:ident e:ident v:ident ", " u1:term ", " u2:term ", " ut:term : tactic =>
  `(tactic| exact ep_minLonger_of_longer (ep_longer2_le_fast $ev (u₁ := $u1) (u₂ := $u2) (ut := $ut)
    (by norm_num [$e:term, $v:term, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
      TwoPhaseEpisodes.ratio, TwoPhaseEpisodes.mgf, expSeries7])))

local macro "sl0 " e:ident v:ident : tactic =>
  `(tactic| exact ep_scaledLonger_of_pos (by norm_num) (ep_minLonger_load
    (by norm_num [$e:term, $v:term, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean])))

local macro "sl1 " ev:ident e:ident v:ident ", " u1:term ", " ut:term : tactic =>
  `(tactic| exact ep_scaledLonger_of_pos (by norm_num)
    (ep_minLonger_of_longer (ep_longer1_le_fast $ev rfl (u₁ := $u1) (ut := $ut)
      (by norm_num [$e:term, $v:term, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        TwoPhaseEpisodes.ratio, TwoPhaseEpisodes.mgf, expSeries7]))))

local macro "sl2 " ev:ident e:ident v:ident ", " u1:term ", " u2:term ", " ut:term : tactic =>
  `(tactic| exact ep_scaledLonger_of_pos (by norm_num)
    (ep_minLonger_of_longer (ep_longer2_le_fast $ev (u₁ := $u1) (u₂ := $u2) (ut := $ut)
      (by norm_num [$e:term, $v:term, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        TwoPhaseEpisodes.ratio, TwoPhaseEpisodes.mgf, expSeries7]))))

local macro "mkBz " bn:ident tn:ident e:ident ", " s:term : tactic =>
  `(tactic| (
    have $bn : epBusyCramer $e expNegQuad $s ≤ 0 := by rw [ep_zeroRate_busy (by rfl)]
    have $tn : epTwiceCramer $e expNegQuad $s ≤ 0 := by rw [ep_zeroRate_twice (by rfl)]))

local macro "mkB0 " bn:ident tn:ident e:ident ", " s:term ", " bB:term ", " b2:term : tactic =>
  `(tactic| (
    have $bn : epBusyCramer $e expNegQuad $s ≤ $bB :=
      (min_le_left _ _).trans (by norm_num [$e:term, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean])
    have $tn := ep_twice_le $bn (b := $b2)
      (by norm_num [$e:term, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean])))

local macro "mkB1 " bn:ident tn:ident ev:ident e:ident ", " s:term ", " bB:term ", " b2:term
    ", " bL:term ", " uR:term ", " ud:term ", " u1:term ", " ut:term : tactic =>
  `(tactic| (
    have $bn : epBusyCramer $e expNegQuad $s ≤ $bB :=
      ep_busy_le $ev (bL := $bL) (uR := $uR) (ud := $ud) (by norm_num)
        (ep_longer1_le $ev rfl (u₁ := $u1) (ut := $ut) (by norm_num)
          (by norm_num [$e:term, expSeries7]) (by norm_num [$e:term, expSeries7])
          (by norm_num [$e:term, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
            TwoPhaseEpisodes.ratio, TwoPhaseEpisodes.mgf, expSeries7]))
        (by norm_num [$e:term, expSeries7])
        (by norm_num [$e:term, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
          TwoPhaseEpisodes.ratio, TwoPhaseEpisodes.mgf, expSeries7])
        (by norm_num [$e:term, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
          TwoPhaseEpisodes.ratio, TwoPhaseEpisodes.mgf, expSeries7])
    have $tn := ep_twice_le $bn (b := $b2)
      (by norm_num [$e:term, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean])))

local macro "mkB2 " bn:ident tn:ident ev:ident e:ident ", " s:term ", " bB:term ", " b2:term
    ", " bL:term ", " uR:term ", " ud:term ", " u1:term ", " u2:term ", " ut:term : tactic =>
  `(tactic| (
    have $bn : epBusyCramer $e expNegQuad $s ≤ $bB :=
      ep_busy_le $ev (bL := $bL) (uR := $uR) (ud := $ud) (by norm_num)
        (ep_longer2_le $ev (u₁ := $u1) (u₂ := $u2) (ut := $ut) (by norm_num)
          (by norm_num [$e:term, expSeries7]) (by norm_num [$e:term, expSeries7])
          (by norm_num [$e:term, expSeries7])
          (by norm_num [$e:term, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
            TwoPhaseEpisodes.ratio, TwoPhaseEpisodes.mgf, expSeries7]))
        (by norm_num [$e:term, expSeries7])
        (by norm_num [$e:term, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
          TwoPhaseEpisodes.ratio, TwoPhaseEpisodes.mgf, expSeries7])
        (by norm_num [$e:term, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
          TwoPhaseEpisodes.ratio, TwoPhaseEpisodes.mgf, expSeries7])
    have $tn := ep_twice_le $bn (b := $b2)
      (by norm_num [$e:term, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean])))

local macro "mks2 " h:ident hm:ident hc:ident m:ident c:ident ", " b:term : tactic =>
  `(tactic| have $h := storm_twice_le $hm $hc (b := $b)
    (by norm_num [$m:term, $c:term, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))

local macro "mkl2 " h:ident hmv:ident hcv:ident hlv:ident ho:ident hs:ident hl:ident
    o:ident m:ident c:ident l:ident ", " b:term : tactic =>
  `(tactic| have $h := loss_twice_le $hmv $hcv $hlv (by norm_num) $ho $hs $hl (b := $b)
    (by norm_num [lossOnceBound, $o:term, $m:term, $c:term, $l:term,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))

local macro "mk3 " h:ident ev:ident h12:ident hB12:ident hB1:ident e:ident ", " b:term : tactic =>
  `(tactic| have $h := ep_three_le $ev $h12 $hB12 $hB1 $hB1 (b := $b)
    (by norm_num [$e:term, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))

local macro "mks3 " h:ident hmv:ident hcv:ident hst12:ident hm3:ident hc3:ident
    hm1:ident hm12:ident hc1:ident hc12:ident m:ident c:ident ", " b:term : tactic =>
  `(tactic| have $h := storm_three_le $hmv $hcv $hst12 $hm3 $hc3 $hm1 $hm12 $hm1
    $hc1 $hc12 $hc1 (b := $b)
    (by norm_num [$m:term, $c:term, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))

local macro "lk5_all " v:ident h0:ident h1:ident h2:ident h3:ident h4:ident : tactic =>
  `(tactic| (
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · refine (Eq.le ?_).trans (($h0).trans (by norm_num [$v:term])); congr 1; norm_num
    · refine (Eq.le ?_).trans (($h1).trans (by norm_num [$v:term])); congr 1; norm_num
    · refine (Eq.le ?_).trans (($h2).trans (by norm_num [$v:term])); congr 1; norm_num
    · refine (Eq.le ?_).trans (($h3).trans (by norm_num [$v:term])); congr 1; norm_num
    · refine (Eq.le ?_).trans (($h4).trans (by norm_num [$v:term])); congr 1; norm_num))

local macro "ep3_fin5 " ev:ident e:ident v:ident h12:ident hB12:ident hB1:ident : tactic =>
  `(tactic| (
    refine (Eq.le ?_).trans ((ep_three_le $ev $h12 $hB12 $hB1 $hB1
      (by norm_num [$e:term, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, $v:term])))
    congr 1 <;> norm_num))

private theorem forall_fin7_fast {P : Fin 7 → Prop}
    (h : P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6) : ∀ k : Fin 7, P k :=
  forall_fin7 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2

private theorem forall_fin5_fast {P : Fin 5 → Prop}
    (h : P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4) : ∀ k : Fin 5, P k :=
  forall_fin5 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

private theorem monotone_fin5_fast {f : Fin 5 → ℝ}
    (h : f 0 ≤ f 1 ∧ f 1 ≤ f 2 ∧ f 2 ≤ f 3 ∧ f 3 ≤ f 4) : Monotone f :=
  monotone_fin5 h.1 h.2.1 h.2.2.1 h.2.2.2

private theorem antitone_fin5_fast {f : Fin 5 → ℝ}
    (h : f 1 ≤ f 0 ∧ f 2 ≤ f 1 ∧ f 3 ≤ f 2 ∧ f 4 ≤ f 3) : Antitone f :=
  fun _ _ hab => by
    have h' := monotone_fin5 (f := fun i => -f i)
      (by linarith only [h.1]) (by linarith only [h.2.1])
      (by linarith only [h.2.2.1]) (by linarith only [h.2.2.2]) hab
    linarith only [h']

private theorem abelConvAt_le_fin5_fast {u v w : Fin 5 → ℝ}
    (h : min 1 (v 0 + u 0 * (1 - v 0)) ≤ w 0
      ∧ min 1 (v 1 + u 0 * (v 0 - v 1) + u 1 * (1 - v 0)) ≤ w 1
      ∧ min 1 (v 2 + (u 0 * (v 1 - v 2) + u 1 * (v 0 - v 1)) + u 2 * (1 - v 0)) ≤ w 2
      ∧ min 1 (v 3 + (u 0 * (v 2 - v 3) + u 1 * (v 1 - v 2) + u 2 * (v 0 - v 1))
          + u 3 * (1 - v 0)) ≤ w 3
      ∧ min 1 (v 4 + (u 0 * (v 3 - v 4) + u 1 * (v 2 - v 3) + u 2 * (v 1 - v 2)
          + u 3 * (v 0 - v 1)) + u 4 * (1 - v 0)) ≤ w 4) :
    ∀ k : Fin 5, abelConvAt u v k ≤ w k :=
  abelConvAt_le_fin5 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

local macro "fin7_p " v:ident : tactic =>
  `(tactic| exact forall_fin7_fast (by norm_num [$v:term]))

local macro "fin5_p " v:ident : tactic =>
  `(tactic| exact forall_fin5_fast (by norm_num [$v:term]))

local macro "fin7_a " v:ident : tactic =>
  `(tactic| exact fin7_antitone_of (by norm_num [$v:term]))

local macro "fin5_a " v:ident : tactic =>
  `(tactic| exact antitone_fin5_fast (by norm_num [$v:term]))

local macro "fin5_m " f:ident : tactic =>
  `(tactic| exact monotone_fin5_fast (by norm_num [$f:term]))

local macro "abel7 " u:ident v:ident w:ident : tactic =>
  `(tactic| exact abelConvAt_le_fin7_fast (by norm_num [$u:term, $v:term, $w:term]))

local macro "abel5 " u:ident v:ident w:ident : tactic =>
  `(tactic| exact abelConvAt_le_fin5_fast (by norm_num [$u:term, $v:term, $w:term]))

local macro "mkj " h:ident jh:ident ", " j:term ", " c:term ", " th:term ", " B:term
    ", " u:term ", " b:term : tactic =>
  `(tactic| have $h : jitterMgfRegime ($j).txRate ($j).ownRate ($j).pktRate ($j).rxRate
      $c $th expNegQuad $B ≤ $b :=
    jitterMgfRegime_le_of_u_fast (u := $u) (by norm_num [$jh:term, expSeries7]))

local macro "mkj_rx " h:ident jr:ident htx:ident hown:ident hpkt:ident hrx:ident
    ", " c:term ", " th:term ", " B:term ", " u:term ", " b:term : tactic =>
  `(tactic| have $h : jitterMgfRegime ($jr).txRate ($jr).ownRate ($jr).pktRate ($jr).rxRate
      $c $th expNegQuad $B ≤ $b := by
    rw [$htx:term, $hown:term, $hpkt:term]
    exact jitterMgfRegime_mono_rx_le_of_u (r_rx := 1000) (u := $u) $hrx
      (by norm_num [expSeries7]))


private theorem wl_ll_s0_dsym {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior wiredLan.told (mkRegimeMember wiredLan) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember wiredLan) (D ω) 0 (wiredLan.told.host s)
        t q (343 / 1920 - 4 / 125)} ≤ ENNReal.ofReal (1033 / (5 * 10 ^ 8)) := by
  have hne : (0 : Fin 3) ≠ wiredLan.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember wiredLan).roundTrip 0 (wiredLan.told.host s) = 1 / 1000 := by
    fin_cases s <;> rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 4159 / (5 * 10 ^ 12), 1219 / 10 ^ 16, 2887 / (5 * 10 ^ 19), 201 / (2 * 10 ^ 21),
    311 / (625 * 10 ^ 21), 5431 / 10 ^ 27]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 3219 / (5 * 10 ^ 6), 2039 / 10 ^ 7, 6457 / 10 ^ 8, 2047 / 10 ^ 8, 6491 / 10 ^ 9,
    1031 / (5 * 10 ^ 8)]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 6439 / 10 ^ 7, 51 / 250000, 3229 / (5 * 10 ^ 7), 8 / 390625,
    1623 / (25 * 10 ^ 7), 2063 / 10 ^ 9]
  have hu₁ : ∀ k :
    Fin 7,
    min (wiredLan_delaySpecs s).hostTx.load ((wiredLan_delaySpecs s).hostTx.longer expNegQuad
    ((k.val : ℝ) * (909767 / 39456000))) ≤ u₁ k := by
    dsimp only [wiredLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 19989 / (2 * 10 ^ 5), 15819 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 10993 / 10 ^ 6, 25891 / 10 ^ 6
    · ml1 epRtHost_valid epRtHost u₁, 1621 / 10 ^ 6, 2453 / (5 * 10 ^ 5)
    · ml1 epRtHost_valid epRtHost u₁, 6617 / (2 * 10 ^ 7), 11513 / 10 ^ 7
    · ml1 epRtHost_valid epRtHost u₁, 87717 / 10 ^ 9, 6617 / (2 * 10 ^ 7)
    · ml1 epRtHost_valid epRtHost u₁, 1417 / (5 * 10 ^ 7), 281 / (25 * 10 ^ 5)
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (wiredLan_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (909767 / 39456000)) ≤ v₂ k := by
    dsimp only [wiredLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 937 / 1250, 38799 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 5619 / 10000, 30107 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 1053 / 2500, 1869 / 4000
    · sl1 epWiredLink_valid epWiredLink v₂, 15787 / 50000, 18129 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 2367 / 10000, 3517 / 12500
    · sl1 epWiredLink_valid epWiredLink v₂, 4437 / 25000, 5459 / 25000
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (wiredLan_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (909767 / 39456000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 129 / (625 * 10 ^ 5) :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 wiredLan_jitterRates, wiredLan_jitterRates s, 1, 4250, 1 / 137, 87861 / 10 ^ 8,
    589 / (5 * 10 ^ 11)
  exact obsDelay6_zeroStorm_le hD hne (wiredLan_delaySpecs s) (wiredLan_jitterRates s)
    (by fin_cases s <;> rfl) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    (by fin_cases s <;> rfl)
    (h := 909767 / 39456000) (B_jit := 1 / 137) (q_ep := 129 / (625 * 10 ^ 5)) (q_jit :=
      589 / (5 * 10 ^ 11)) (θ₀₀ := 4250)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [wiredLan_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem wl_ll_s0_d0 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior wiredLan.told (mkRegimeMember wiredLan) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember wiredLan) (D ω) 0 (wiredLan.told.host s)
        t q (343 / 1920)} ≤ ENNReal.ofReal (2277 / (5 * 10 ^ 9)) := by
  have hne : (0 : Fin 3) ≠ wiredLan.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember wiredLan).roundTrip 0 (wiredLan.told.host s) = 1 / 1000 := by
    fin_cases s <;> rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 559 / (5 * 10 ^ 12), 3541 / 10 ^ 18, 61 / (8 * 10 ^ 19), 8967 / 10 ^ 25,
    143 / (4 * 10 ^ 25), 3417 / 10 ^ 29]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 2499 / (5 * 10 ^ 6), 1229 / 10 ^ 7, 189 / 6250000, 3723 / (5 * 10 ^ 8),
    919 / (5 * 10 ^ 8), 4551 / 10 ^ 10]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 4999 / 10 ^ 7, 123 / 10 ^ 6, 121 / (4 * 10 ^ 6), 7447 / 10 ^ 9, 1839 / 10 ^ 9,
    569 / (125 * 10 ^ 7)]
  have hu₁ : ∀ k :
    Fin 7,
    min (wiredLan_delaySpecs s).hostTx.load ((wiredLan_delaySpecs s).hostTx.longer expNegQuad
    ((k.val : ℝ) * (915551 / 32544000))) ≤ u₁ k := by
    dsimp only [wiredLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 30257 / (5 * 10 ^ 5), 5279 / 50000
    · ml1 epRtHost_valid epRtHost u₁, 709 / 156250, 12149 / 10 ^ 6
    · ml1 epRtHost_valid epRtHost u₁, 27463 / (5 * 10 ^ 7), 18387 / 10 ^ 7
    · ml1 epRtHost_valid epRtHost u₁, 2541 / (25 * 10 ^ 6), 19021 / (5 * 10 ^ 7)
    · ml1 epRtHost_valid epRtHost u₁, 12763 / (5 * 10 ^ 8), 2541 / (25 * 10 ^ 6)
    · ml1 epRtHost_valid epRtHost u₁, 39887 / (5 * 10 ^ 9), 1031 / 31250000
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (wiredLan_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (915551 / 32544000)) ≤ v₂ k := by
    dsimp only [wiredLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 70353 / 10 ^ 5, 14677 / 20000
    · sl1 epWiredLink_valid epWiredLink v₂, 9899 / 20000, 53853 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 34821 / 10 ^ 5, 247 / 625
    · sl1 epWiredLink_valid epWiredLink v₂, 49 / 200, 29003 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 17243 / 10 ^ 5, 21287 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 12143 / 10 ^ 5, 15629 / 10 ^ 5
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (wiredLan_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (915551 / 32544000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 4553 / 10 ^ 10 :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 wiredLan_jitterRates, wiredLan_jitterRates s, 1, 4250, 1 / 113, 1849 / 6250000,
    757 / (5 * 10 ^ 13)
  exact obsDelay6_zeroStorm_le hD hne (wiredLan_delaySpecs s) (wiredLan_jitterRates s)
    (by fin_cases s <;> rfl) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    (by fin_cases s <;> rfl)
    (h := 915551 / 32544000) (B_jit := 1 / 113) (q_ep := 4553 / 10 ^ 10) (q_jit :=
      757 / (5 * 10 ^ 13)) (θ₀₀ := 4250)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [wiredLan_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem wl_ll_s0_d1 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior wiredLan.told (mkRegimeMember wiredLan) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember wiredLan) (D ω) 0 (wiredLan.told.host s)
        t q (343 / 1920 - 3 / 40)} ≤ ENNReal.ofReal (1721 / 10 ^ 8) := by
  have hne : (0 : Fin 3) ≠ wiredLan.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember wiredLan).roundTrip 0 (wiredLan.told.host s) = 1 / 1000 := by
    fin_cases s <;> rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 627 / (5 * 10 ^ 10), 81 / (4 * 10 ^ 12), 4729 / 10 ^ 17, 1039 / (5 * 10 ^ 18),
    1779 / 10 ^ 21, 2741 / 10 ^ 23]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 113 / 125000, 4019 / 10 ^ 7, 1787 / 10 ^ 7, 1589 / (2 * 10 ^ 7), 1767 / (5 * 10 ^ 7),
    1573 / 10 ^ 8]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 9041 / 10 ^ 7, 201 / (5 * 10 ^ 5), 447 / (25 * 10 ^ 5), 3973 / (5 * 10 ^ 7),
    707 / (2 * 10 ^ 7), 787 / (5 * 10 ^ 7)]
  have hu₁ : ∀ k :
    Fin 7,
    min (wiredLan_delaySpecs s).hostTx.load ((wiredLan_delaySpecs s).hostTx.longer expNegQuad
    ((k.val : ℝ) * (60851 / 3744000))) ≤ u₁ k := by
    dsimp only [wiredLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 4923 / 25000, 27249 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 39473 / 10 ^ 6, 37319 / (5 * 10 ^ 5)
    · ml1 epRtHost_valid epRtHost u₁, 86759 / 10 ^ 7, 21191 / 10 ^ 6
    · ml1 epRtHost_valid epRtHost u₁, 22327 / 10 ^ 7, 32619 / (5 * 10 ^ 6)
    · ml1 epRtHost_valid epRtHost u₁, 33943 / (5 * 10 ^ 7), 22327 / 10 ^ 7
    · ml1 epRtHost_valid epRtHost u₁, 23907 / 10 ^ 8, 85063 / 10 ^ 8
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (wiredLan_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (60851 / 3744000)) ≤ v₂ k := by
    dsimp only [wiredLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 16323 / 20000, 83629 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 6661 / 10000, 34969 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 13591 / 25000, 58489 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 44369 / 10 ^ 5, 48913 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 9053 / 25000, 20453 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 5911 / 20000, 3421 / 10000
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (wiredLan_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (60851 / 3744000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 63 / (4 * 10 ^ 6) :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 wiredLan_jitterRates, wiredLan_jitterRates s, 1, 4000, 1 / 195, 13899 / (2 * 10 ^ 6),
    729 / (5 * 10 ^ 8)
  exact obsDelay6_zeroStorm_le hD hne (wiredLan_delaySpecs s) (wiredLan_jitterRates s)
    (by fin_cases s <;> rfl) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    (by fin_cases s <;> rfl)
    (h := 60851 / 3744000) (B_jit := 1 / 195) (q_ep := 63 / (4 * 10 ^ 6)) (q_jit :=
      729 / (5 * 10 ^ 8)) (θ₀₀ := 4000)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [wiredLan_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem wl_ll_s0_d2 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior wiredLan.told (mkRegimeMember wiredLan) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember wiredLan) (D ω) 0 (wiredLan.told.host s)
        t q (343 / 1920 - 2 * (3 / 40))} ≤ ENNReal.ofReal (6597 / 10 ^ 7) := by
  have hne : (0 : Fin 3) ≠ wiredLan.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember wiredLan).roundTrip 0 (wiredLan.told.host s) = 1 / 1000 := by
    fin_cases s <;> rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 921 / (5 * 10 ^ 8), 407 / 10 ^ 9, 1799 / (2 * 10 ^ 10), 1989 / 10 ^ 11,
    881 / (2 * 10 ^ 11), 9797 / 10 ^ 13]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 337 / (2 * 10 ^ 5), 349 / 250000, 1157 / 10 ^ 6, 9577 / 10 ^ 7, 7933 / 10 ^ 7,
    1643 / (25 * 10 ^ 5)]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 1687 / 10 ^ 6, 1397 / 10 ^ 6, 579 / (5 * 10 ^ 5), 4789 / (5 * 10 ^ 6),
    3967 / (5 * 10 ^ 6), 6573 / 10 ^ 7]
  have hu₁ : ∀ k :
    Fin 7,
    min (wiredLan_delaySpecs s).hostTx.load ((wiredLan_delaySpecs s).hostTx.longer expNegQuad
    ((k.val : ℝ) * (1087 / 288000))) ≤ u₁ k := by
    dsimp only [wiredLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 68563 / 10 ^ 5, 36969 / 50000
    · ml1 epRtHost_valid epRtHost u₁, 1469 / 3125, 54669 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 32231 / 10 ^ 5, 40421 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 11051 / 50000, 934 / 3125
    · ml1 epRtHost_valid epRtHost u₁, 7581 / 50000, 11051 / 50000
    · ml1 epRtHost_valid epRtHost u₁, 2603 / 25000, 4087 / 25000
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (wiredLan_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (1087 / 288000)) ≤ v₂ k := by
    dsimp only [wiredLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 2981 / 3125, 47967 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 22749 / 25000, 2876 / 3125
    · sl1 epWiredLink_valid epWiredLink v₂, 86803 / 10 ^ 5, 8829 / 10000
    · sl1 epWiredLink_valid epWiredLink v₂, 82803 / 10 ^ 5, 84699 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 78987 / 10 ^ 5, 16251 / 20000
    · sl1 epWiredLink_valid epWiredLink v₂, 75347 / 10 ^ 5, 1559 / 2000
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (wiredLan_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (1087 / 288000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 3287 / (5 * 10 ^ 6) :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 wiredLan_jitterRates, wiredLan_jitterRates s, 1, 4000, 1 / 200, 77749 / 10 ^ 7,
    571 / (25 * 10 ^ 7)
  exact obsDelay6_zeroStorm_le hD hne (wiredLan_delaySpecs s) (wiredLan_jitterRates s)
    (by fin_cases s <;> rfl) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    (by fin_cases s <;> rfl)
    (h := 1087 / 288000) (B_jit := 1 / 200) (q_ep := 3287 / (5 * 10 ^ 6)) (q_jit :=
      571 / (25 * 10 ^ 7)) (θ₀₀ := 4000)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [wiredLan_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem wl_ll_s1_dsym {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior wiredLan.told (mkRegimeMember wiredLan) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember wiredLan) (D ω) 0 (wiredLan.told.host s)
        t q (1619 / 9600 - 4 / 125)} ≤ ENNReal.ofReal (663 / (2 * 10 ^ 8)) := by
  have hne : (0 : Fin 3) ≠ wiredLan.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember wiredLan).roundTrip 0 (wiredLan.told.host s) = 1 / 1000 := by
    fin_cases s <;> rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 781 / (5 * 10 ^ 11), 121 / (3125 * 10 ^ 11), 1 / (4 * 10 ^ 15), 41 / (8 * 10 ^ 19),
    1393 / (5 * 10 ^ 23), 161 / (5 * 10 ^ 24)]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 6967 / 10 ^ 7, 597 / (25 * 10 ^ 5), 4091 / (5 * 10 ^ 7), 1403 / (5 * 10 ^ 7),
    2407 / (25 * 10 ^ 7), 3307 / 10 ^ 9]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 871 / 1250000, 2389 / 10 ^ 7, 8183 / 10 ^ 8, 2807 / 10 ^ 8, 9629 / 10 ^ 9,
    827 / (25 * 10 ^ 7)]
  have hu₁ : ∀ k :
    Fin 7,
    min (wiredLan_delaySpecs s).hostTx.load ((wiredLan_delaySpecs s).hostTx.longer expNegQuad
    ((k.val : ℝ) * (33671 / 1568000))) ≤ u₁ k := by
    dsimp only [wiredLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 11699 / 10 ^ 5, 561 / 3125
    · ml1 epRtHost_valid epRtHost u₁, 14677 / 10 ^ 6, 33003 / 10 ^ 6
    · ml1 epRtHost_valid epRtHost u₁, 4677 / (2 * 10 ^ 6), 531 / 78125
    · ml1 epRtHost_valid epRtHost u₁, 49731 / 10 ^ 8, 16781 / 10 ^ 7
    · ml1 epRtHost_valid epRtHost u₁, 2699 / (2 * 10 ^ 7), 49731 / 10 ^ 8
    · ml1 epRtHost_valid epRtHost u₁, 4423 / 10 ^ 8, 17227 / 10 ^ 8
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (wiredLan_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (33671 / 1568000)) ≤ v₂ k := by
    dsimp only [wiredLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 76459 / 10 ^ 5, 39481 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 58459 / 10 ^ 5, 62349 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 44697 / 10 ^ 5, 3077 / 6250
    · sl1 epWiredLink_valid epWiredLink v₂, 1068 / 3125, 311 / 800
    · sl1 epWiredLink_valid epWiredLink v₂, 6533 / 25000, 30697 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 1249 / 6250, 24241 / 10 ^ 5
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (wiredLan_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (33671 / 1568000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 3309 / 10 ^ 9 :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 wiredLan_jitterRates, wiredLan_jitterRates s, 1, 4250, 1 / 147, 1607 / 1250000,
    1349 / (25 * 10 ^ 10)
  exact obsDelay6_zeroStorm_le hD hne (wiredLan_delaySpecs s) (wiredLan_jitterRates s)
    (by fin_cases s <;> rfl) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    (by fin_cases s <;> rfl)
    (h := 33671 / 1568000) (B_jit := 1 / 147) (q_ep := 3309 / 10 ^ 9) (q_jit :=
      1349 / (25 * 10 ^ 10)) (θ₀₀ := 4250)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [wiredLan_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem wl_ll_s1_d0 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior wiredLan.told (mkRegimeMember wiredLan) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember wiredLan) (D ω) 0 (wiredLan.told.host s)
        t q (1619 / 9600)} ≤ ENNReal.ofReal (7309 / 10 ^ 10) := by
  have hne : (0 : Fin 3) ≠ wiredLan.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember wiredLan).roundTrip 0 (wiredLan.told.host s) = 1 / 1000 := by
    fin_cases s <;> rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 1047 / (5 * 10 ^ 12), 209 / (2 * 10 ^ 16), 1399 / (5 * 10 ^ 20),
    1827 / (5 * 10 ^ 23), 1543 / 10 ^ 26, 191 / (125 * 10 ^ 25)]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 5411 / 10 ^ 7, 1441 / 10 ^ 7, 959 / (25 * 10 ^ 6), 1023 / 10 ^ 8, 273 / 10 ^ 8,
    3653 / (5 * 10 ^ 9)]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 1353 / (25 * 10 ^ 5), 721 / (5 * 10 ^ 6), 3837 / 10 ^ 8, 4 / 390625,
    2731 / 10 ^ 9, 7307 / 10 ^ 10]
  have hu₁ : ∀ k :
    Fin 7,
    min (wiredLan_delaySpecs s).hostTx.load ((wiredLan_delaySpecs s).hostTx.longer expNegQuad
    ((k.val : ℝ) * (909593 / 34272000))) ≤ u₁ k := by
    dsimp only [wiredLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 8849 / 125000, 749 / 6250
    · ml1 epRtHost_valid epRtHost u₁, 29737 / (5 * 10 ^ 6), 7673 / (5 * 10 ^ 5)
    · ml1 epRtHost_valid epRtHost u₁, 7603 / 10 ^ 7, 24761 / 10 ^ 7
    · ml1 epRtHost_valid epRtHost u₁, 14443 / 10 ^ 8, 6627 / (125 * 10 ^ 5)
    · ml1 epRtHost_valid epRtHost u₁, 36797 / 10 ^ 9, 14443 / 10 ^ 8
    · ml1 epRtHost_valid epRtHost u₁, 5801 / (5 * 10 ^ 8), 47451 / 10 ^ 9
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (wiredLan_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (909593 / 34272000)) ≤ v₂ k := by
    dsimp only [wiredLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 71767 / 10 ^ 5, 74681 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 10301 / 20000, 55773 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 36963 / 10 ^ 5, 10413 / 25000
    · sl1 epWiredLink_valid epWiredLink v₂, 26529 / 10 ^ 5, 31107 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 4761 / 25000, 11617 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 13677 / 10 ^ 5, 17357 / 10 ^ 5
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (wiredLan_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (909593 / 34272000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 1827 / (25 * 10 ^ 8) :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 wiredLan_jitterRates, wiredLan_jitterRates s, 1, 4250, 1 / 119, 7977 / (2 * 10 ^ 7),
    4999 / 10 ^ 14
  exact obsDelay6_zeroStorm_le hD hne (wiredLan_delaySpecs s) (wiredLan_jitterRates s)
    (by fin_cases s <;> rfl) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    (by fin_cases s <;> rfl)
    (h := 909593 / 34272000) (B_jit := 1 / 119) (q_ep := 1827 / (25 * 10 ^ 8)) (q_jit :=
      4999 / 10 ^ 14) (θ₀₀ := 4250)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [wiredLan_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem wl_ll_s1_d1 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior wiredLan.told (mkRegimeMember wiredLan) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember wiredLan) (D ω) 0 (wiredLan.told.host s)
        t q (1619 / 9600 - 3 / 40)} ≤ ENNReal.ofReal (2803 / 10 ^ 8) := by
  have hne : (0 : Fin 3) ≠ wiredLan.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember wiredLan).roundTrip 0 (wiredLan.told.host s) = 1 / 1000 := by
    fin_cases s <;> rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 2419 / 10 ^ 11, 1827 / (25 * 10 ^ 12), 2807 / 10 ^ 16, 1723 / 10 ^ 18,
    457 / (25 * 10 ^ 18), 3241 / 10 ^ 22]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 9813 / 10 ^ 7, 37 / 78125, 1143 / (5 * 10 ^ 6), 1103 / 10 ^ 7, 213 / (4 * 10 ^ 6),
    643 / (25 * 10 ^ 6)]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 4907 / (5 * 10 ^ 6), 4737 / 10 ^ 7, 2287 / 10 ^ 7, 69 / 625000,
    2663 / (5 * 10 ^ 7), 2573 / 10 ^ 8]
  have hu₁ : ∀ k :
    Fin 7,
    min (wiredLan_delaySpecs s).hostTx.load ((wiredLan_delaySpecs s).hostTx.longer expNegQuad
    ((k.val : ℝ) * (4207 / 288000))) ≤ u₁ k := by
    dsimp only [wiredLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 2321 / 10000, 31081 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 13603 / 250000, 12109 / 125000
    · ml1 epRtHost_valid epRtHost u₁, 13543 / 10 ^ 6, 15427 / (5 * 10 ^ 5)
    · ml1 epRtHost_valid epRtHost u₁, 18947 / (5 * 10 ^ 6), 10387 / 10 ^ 6
    · ml1 epRtHost_valid epRtHost u₁, 6079 / (5 * 10 ^ 6), 18947 / (5 * 10 ^ 6)
    · ml1 epRtHost_valid epRtHost u₁, 5543 / (125 * 10 ^ 5), 7549 / (5 * 10 ^ 6)
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (wiredLan_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (4207 / 288000)) ≤ v₂ k := by
    dsimp only [wiredLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 83311 / 10 ^ 5, 85157 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 69407 / 10 ^ 5, 18129 / 25000
    · sl1 epWiredLink_valid epWiredLink v₂, 57823 / 10 ^ 5, 7719 / 12500
    · sl1 epWiredLink_valid epWiredLink v₂, 48173 / 10 ^ 5, 26293 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 40133 / 10 ^ 5, 2239 / 5000
    · sl1 epWiredLink_valid epWiredLink v₂, 8359 / 25000, 38133 / 10 ^ 5
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (wiredLan_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (4207 / 288000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 1287 / (5 * 10 ^ 7) :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 wiredLan_jitterRates, wiredLan_jitterRates s, 1, 4000, 1 / 200, 77749 / 10 ^ 7,
    571 / (25 * 10 ^ 7)
  exact obsDelay6_zeroStorm_le hD hne (wiredLan_delaySpecs s) (wiredLan_jitterRates s)
    (by fin_cases s <;> rfl) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    (by fin_cases s <;> rfl)
    (h := 4207 / 288000) (B_jit := 1 / 200) (q_ep := 1287 / (5 * 10 ^ 7)) (q_jit :=
      571 / (25 * 10 ^ 7)) (θ₀₀ := 4000)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [wiredLan_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem wl_ll_s1_d2 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior wiredLan.told (mkRegimeMember wiredLan) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember wiredLan) (D ω) 0 (wiredLan.told.host s)
        t q (1619 / 9600 - 2 * (3 / 40))} ≤ ENNReal.ofReal (17 / 15625) := by
  have hne : (0 : Fin 3) ≠ wiredLan.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember wiredLan).roundTrip 0 (wiredLan.told.host s) = 1 / 1000 := by
    fin_cases s <;> rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 3587 / 10 ^ 9, 193 / (125 * 10 ^ 6), 1329 / (2 * 10 ^ 9), 143 / (5 * 10 ^ 8),
    1231 / 10 ^ 10, 53 / 10 ^ 9]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 1831 / 10 ^ 6, 1649 / 10 ^ 6, 371 / 250000, 167 / 125000, 1203 / 10 ^ 6, 1083 / 10 ^ 6]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 367 / (2 * 10 ^ 5), 1651 / 10 ^ 6, 297 / (2 * 10 ^ 5), 1337 / 10 ^ 6,
    301 / 250000, 271 / 250000]
  have hu₁ : ∀ k :
    Fin 7,
    min (wiredLan_delaySpecs s).hostTx.load ((wiredLan_delaySpecs s).hostTx.longer expNegQuad
    ((k.val : ℝ) * (607 / 288000))) ≤ u₁ k := by
    dsimp only [wiredLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 80997 / 10 ^ 5, 21121 / 25000
    · ml1 epRtHost_valid epRtHost u₁, 13121 / 20000, 4461 / 6250
    · ml1 epRtHost_valid epRtHost u₁, 26569 / 50000, 60301 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 269 / 625, 1592 / 3125
    · ml1 epRtHost_valid epRtHost u₁, 34861 / 10 ^ 5, 269 / 625
    · ml1 epRtHost_valid epRtHost u₁, 14119 / 50000, 18181 / 50000
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (wiredLan_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (607 / 288000)) ≤ v₂ k := by
    dsimp only [wiredLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 487 / 500, 97709 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 23717 / 25000, 9547 / 10000
    · sl1 epWiredLink_valid epWiredLink v₂, 92401 / 10 ^ 5, 46641 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 89999 / 10 ^ 5, 11393 / 12500
    · sl1 epWiredLink_valid epWiredLink v₂, 43829 / 50000, 17811 / 20000
    · sl1 epWiredLink_valid epWiredLink v₂, 85379 / 10 ^ 5, 43507 / 50000
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (wiredLan_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (607 / 288000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 217 / (2 * 10 ^ 5) :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 wiredLan_jitterRates, wiredLan_jitterRates s, 1, 4000, 1 / 200, 77749 / 10 ^ 7,
    571 / (25 * 10 ^ 7)
  exact obsDelay6_zeroStorm_le hD hne (wiredLan_delaySpecs s) (wiredLan_jitterRates s)
    (by fin_cases s <;> rfl) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    (by fin_cases s <;> rfl)
    (h := 607 / 288000) (B_jit := 1 / 200) (q_ep := 217 / (2 * 10 ^ 5)) (q_jit :=
      571 / (25 * 10 ^ 7)) (θ₀₀ := 4000)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [wiredLan_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private abbrev wl_ll_uR : Fin 5 → ℝ := ![
    1 / 120000, 289 / (625 * 10 ^ 8), 119 / (4 * 10 ^ 13), 3559 / 10 ^ 18, 517 / (5 * 10 ^ 19)]
private abbrev wl_ll_vR : Fin 5 → ℝ := ![1 / 500, 7981 / 10 ^ 7, 3133 / 10 ^ 7, 123 / 10 ^ 6, 4829 / 10 ^ 8]
private abbrev wl_ll_rR : Fin 5 → ℝ := ![
    2009 / 10 ^ 6, 3991 / (5 * 10 ^ 6), 1567 / (5 * 10 ^ 6), 1231 / 10 ^ 7, 483 / 10 ^ 7]
private abbrev wl_ll_fo1 : Fin 5 → ℝ := ![
    943 / (2 * 10 ^ 9), 1203 / 10 ^ 9, 307 / 10 ^ 8, 7837 / 10 ^ 9, 1 / 50000]
private abbrev wl_ll_fo2 : Fin 5 → ℝ := ![
    577 / (5 * 10 ^ 10), 2877 / 10 ^ 11, 7273 / 10 ^ 11, 37 / (2 * 10 ^ 8), 943 / (2 * 10 ^ 9)]
private abbrev wl_ll_fo12 : Fin 5 → ℝ := ![
    279 / (25 * 10 ^ 9), 1421 / (5 * 10 ^ 10), 3623 / (5 * 10 ^ 10), 1849 / 10 ^ 10,
    943 / (2 * 10 ^ 9)]

private theorem wl_ll_prep :
    (∀ k : Fin 5, min epRtHost.load (epRtHost.longer expNegQuad ((k.val :
    ℝ) * ((3 / 40) / 4))) ≤ wl_ll_uR k) ∧ (∀ k : Fin 5, scaledLonger 1 epWiredLink expNegQuad ((k.val :
    ℝ) * ((3 / 40) / 4)) ≤ wl_ll_vR k) ∧ (∀ k : Fin 5, abelConvAt wl_ll_uR wl_ll_vR k ≤ wl_ll_rR k) ∧ (∀ k : Fin 5, epTwiceCramer epWiredOut expNegQuad (max 0 (3 / 40 - (k.val :
    ℝ) * ((3 / 40) / 4))) ≤ wl_ll_fo1 k) ∧ (∀ k : Fin 5, epTwiceCramer epWiredOut expNegQuad (max 0 (2 * (3 / 40) - (k.val :
    ℝ) * ((3 / 40) / 4))) ≤ wl_ll_fo2 k) ∧ (∀ k : Fin 5, epThreeCramer epWiredOut expNegQuad (max 0 (3 / 40 - (k.val :
    ℝ) * ((3 / 40) / 4))) (max 0 (3 / 40 - (k.val :
    ℝ) * ((3 / 40) / 4))) (max 0 (2 * (3 / 40) - (k.val : ℝ) * ((3 / 40) / 4))) ≤ wl_ll_fo12 k) := by
  let uR : Fin 5 → ℝ := wl_ll_uR
  let vR : Fin 5 → ℝ := wl_ll_vR
  let rR : Fin 5 → ℝ := wl_ll_rR
  have huR : ∀ k : Fin 5, min epRtHost.load (epRtHost.longer expNegQuad ((k.val :
    ℝ) * ((3 / 40) / 4))) ≤ uR k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost uR
    · ml1 epRtHost_valid epRtHost uR, 15347 / 10 ^ 5, 22317 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost uR, 12219 / (5 * 10 ^ 5), 50387 / 10 ^ 6
    · ml1 epRtHost_valid epRtHost uR, 9087 / (2 * 10 ^ 6), 12163 / 10 ^ 6
    · ml1 epRtHost_valid epRtHost uR, 10543 / 10 ^ 7, 16659 / (5 * 10 ^ 6)
  have hvR : ∀ k : Fin 5, scaledLonger 1 epWiredLink expNegQuad ((k.val :
    ℝ) * ((3 / 40) / 4)) ≤ vR k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink vR
    · sl1 epWiredLink_valid epWiredLink vR, 79107 / 10 ^ 5, 81363 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink vR, 62579 / 10 ^ 5, 331 / 500
    · sl1 epWiredLink_valid epWiredLink vR, 1547 / 3125, 26931 / 50000
    · sl1 epWiredLink_valid epWiredLink vR, 39161 / 10 ^ 5, 2739 / 6250
  have hstepR : ∀ k : Fin 5, abelConvAt uR vR k ≤ rR k := by abel5 uR vR rR
  mkB0 hoB_0 ho2_0 epWiredOut, 0, 1 / 50000, 1 / 50000
  mkB1 hoB_1 ho2_1 epWiredOut_valid epWiredOut, 3 / 160, 39179 / (5 * 10 ^ 9),
    39181 / (5 * 10 ^ 9), 78341 / 10 ^ 10, 1, 40493 / 50000, 79107 / 10 ^ 5, 80983 / 10 ^ 5
  mkB1 hoB_2 ho2_2 epWiredOut_valid epWiredOut, 3 / 80, 15347 / (5 * 10 ^ 9), 15349 / (5 * 10 ^ 9),
    767 / (25 * 10 ^ 7), 1, 16397 / 25000, 62579 / 10 ^ 5, 32791 / 50000
  mkB1 hoB_3 ho2_3 epWiredOut_valid epWiredOut, 9 / 160, 1503 / (125 * 10 ^ 7),
    3007 / (25 * 10 ^ 8), 2403 / (2 * 10 ^ 9), 99999 / 10 ^ 5, 53117 / 10 ^ 5, 1547 / 3125,
    5311 / 10000
  mkB1 hoB_4 ho2_4 epWiredOut_valid epWiredOut, 3 / 40, 23551 / (5 * 10 ^ 10),
    23571 / (5 * 10 ^ 10), 11763 / (25 * 10 ^ 9), 99999 / 10 ^ 5, 43017 / 10 ^ 5, 39161 / 10 ^ 5,
    4301 / 10000
  mkB1 hoB_5 ho2_5 epWiredOut_valid epWiredOut, 3 / 32, 2307 / (125 * 10 ^ 8),
    289 / (15625 * 10 ^ 5), 18429 / 10 ^ 11, 49999 / 50000, 17419 / 50000, 1549 / 5000,
    34831 / 10 ^ 5
  mkB1 hoB_6 ho2_6 epWiredOut_valid epWiredOut, 9 / 80, 72329 / 10 ^ 12, 72729 / 10 ^ 12,
    141 / 1953125000, 49999 / 50000, 5643 / 20000, 24509 / 10 ^ 5, 1763 / 6250
  mkB1 hoB_7 ho2_7 epWiredOut_valid epWiredOut, 21 / 160, 28363 / 10 ^ 12, 28763 / 10 ^ 12,
    14147 / (5 * 10 ^ 11), 99997 / 10 ^ 5, 22853 / 10 ^ 5, 606 / 3125, 11423 / 50000
  mkB1 hoB_8 ho2_8 epWiredOut_valid epWiredOut, 3 / 20, 5567 / (5 * 10 ^ 11), 5767 / (5 * 10 ^ 11),
    111 / 10 ^ 10, 99997 / 10 ^ 5, 1157 / 6250, 15347 / 10 ^ 5, 3701 / 20000
  let fo1 : Fin 5 → ℝ := wl_ll_fo1
  let fo2 : Fin 5 → ℝ := wl_ll_fo2
  let fo12 : Fin 5 → ℝ := wl_ll_fo12
  have hfo1_ge : ∀ k : Fin 5, epTwiceCramer epWiredOut expNegQuad (max 0 (3 / 40 - (k.val :
    ℝ) * ((3 / 40) / 4))) ≤ fo1 k := by
    lk5_all fo1 ho2_4 ho2_3 ho2_2 ho2_1 ho2_0
  have hfo2_ge : ∀ k : Fin 5, epTwiceCramer epWiredOut expNegQuad (max 0 (2 * (3 / 40) - (k.val :
    ℝ) * ((3 / 40) / 4))) ≤ fo2 k := by
    lk5_all fo2 ho2_8 ho2_7 ho2_6 ho2_5 ho2_4
  have hfo12_ge : ∀ k : Fin 5, epThreeCramer epWiredOut expNegQuad (max 0 (3 / 40 - (k.val :
    ℝ) * ((3 / 40) / 4))) (max 0 (3 / 40 - (k.val :
    ℝ) * ((3 / 40) / 4))) (max 0 (2 * (3 / 40) - (k.val : ℝ) * ((3 / 40) / 4))) ≤ fo12 k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · ep3_fin5 epWiredOut_valid epWiredOut fo12 ho2_8 hoB_8 hoB_4
    · ep3_fin5 epWiredOut_valid epWiredOut fo12 ho2_7 hoB_7 hoB_3
    · ep3_fin5 epWiredOut_valid epWiredOut fo12 ho2_6 hoB_6 hoB_2
    · ep3_fin5 epWiredOut_valid epWiredOut fo12 ho2_5 hoB_5 hoB_1
    · ep3_fin5 epWiredOut_valid epWiredOut fo12 ho2_4 hoB_4 hoB_0
  exact ⟨huR, hvR, hstepR, hfo1_ge, hfo2_ge, hfo12_ge⟩

private theorem wl_ll_spk0_miss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior wiredLan.told (mkRegimeMember wiredLan) P D)
    {ι₀ : Type*} {st₀ : ι₀ → Time} {sq₀ : ι₀ → ℕ} {sym₀ : Fin (4 + 2) → ι₀}
    {ℓ₀ : Fin (4 + 2)} {att₀ : ℕ → ι₀} {tCap₀ : Time} {m₀ : Set Ω}
    (hsch₀ :
      EvalLinkSchedule wiredLan 0 (piecewiseGrid5 ⟨38,
      by decide⟩) 3 (3 / 40) st₀ sq₀ sym₀ ℓ₀ att₀ tCap₀ D m₀) :
    P m₀ ≤ ENNReal.ofReal (949 / (2 * 10 ^ 9)) := by
  let uR := wl_ll_uR; let vR := wl_ll_vR; let rR := wl_ll_rR
  let fo1 := wl_ll_fo1; let fo2 := wl_ll_fo2; let fo12 := wl_ll_fo12
  obtain ⟨huR, hvR, hstepR, hfo1_ge, hfo2_ge, hfo12_ge⟩ := wl_ll_prep
  exact
  evalK3_zeroBurst_miss_le hD (wiredLan_delaySpecs 0) (wiredLan_linkEpisodes 0)
    (by norm_num [wiredLan_linkEpisodes, epWiredOut, TwoPhaseEpisodes.load,
      TwoPhaseEpisodes.mean]) (by rfl) hsch₀ (Dnet := 343 / 1920)
    (by rw [evalSpeakerOverhead_zero]; norm_num [piecewiseGrid5]) (by norm_num)
    (hDsym := (fun j' => wl_ll_s0_dsym hD 0 _ _)) (hD0 := (wl_ll_s0_d0 hD 0 _ _))
    (hD1 := (wl_ll_s0_d1 hD 0 _ _)) (hD2 := (wl_ll_s0_d2 hD 0 _ _))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (uR := uR) (vR := vR) (rR := rR) (fo1 := fo1) (fo2 := fo2) (fo12 := fo12)
    (by fin5_p uR) (by fin5_p vR) (by fin5_p vR) (by fin5_a vR) (by fin5_p rR) huR hvR hstepR
    (by norm_num [fo1]) (by fin5_m fo1) (by norm_num [fo1, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]) hfo1_ge
    (by norm_num [fo2]) (by fin5_m fo2) (by norm_num [fo2, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]) hfo2_ge
    (by norm_num [fo12]) (by fin5_m fo12) (by norm_num [fo12, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]) hfo12_ge
    (pL01 := 191 / (4 * 10 ^ 8)) (pL02 := 1263 / 10 ^ 11) (pL012 := 1333 / 10 ^ 11)
    (pL01D2 := 5017 / 10 ^ 12) (pL02D1 := 1721 / (5 * 10 ^ 12)) (pL12D0 := 2277 / (25 * 10 ^ 13))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (abelRelBound_fin5_le (by norm_num [rR, fo1, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo2, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo12, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo1, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo2, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo1, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (by norm_num [fecArqK3MissBound, pairSelect, wiredLan, RegimeLayout.link, RegimeLayout.told,
      mkRegimeTold, wiredLink, asymLink, wiredLan_linkEpisodes, epWiredOut, epZero, epZero,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean])

private theorem wl_ll_spk1_miss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior wiredLan.told (mkRegimeMember wiredLan) P D)
    {ι₁ : Type*} {st₁ : ι₁ → Time} {sq₁ : ι₁ → ℕ} {sym₁ : Fin (4 + 2) → ι₁}
    {ℓ₁ : Fin (4 + 2)} {att₁ : ℕ → ι₁} {tCap₁ : Time} {m₁ : Set Ω}
    (hsch₁ :
      EvalLinkSchedule wiredLan 1 (piecewiseGrid5 ⟨38,
      by decide⟩) 3 (3 / 40) st₁ sq₁ sym₁ ℓ₁ att₁ tCap₁ D m₁) :
    P m₁ ≤ ENNReal.ofReal (7513 / 10 ^ 10) := by
  let uR := wl_ll_uR; let vR := wl_ll_vR; let rR := wl_ll_rR
  let fo1 := wl_ll_fo1; let fo2 := wl_ll_fo2; let fo12 := wl_ll_fo12
  obtain ⟨huR, hvR, hstepR, hfo1_ge, hfo2_ge, hfo12_ge⟩ := wl_ll_prep
  exact
  evalK3_zeroBurst_miss_le hD (wiredLan_delaySpecs 1) (wiredLan_linkEpisodes 1)
    (by norm_num [wiredLan_linkEpisodes, epWiredOut, TwoPhaseEpisodes.load,
      TwoPhaseEpisodes.mean]) (by rfl) hsch₁ (Dnet := 1619 / 9600)
    (by rw [evalSpeakerOverhead_one]; norm_num [piecewiseGrid5]) (by norm_num)
    (hDsym := (fun j' => wl_ll_s1_dsym hD 1 _ _)) (hD0 := (wl_ll_s1_d0 hD 1 _ _))
    (hD1 := (wl_ll_s1_d1 hD 1 _ _)) (hD2 := (wl_ll_s1_d2 hD 1 _ _))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (uR := uR) (vR := vR) (rR := rR) (fo1 := fo1) (fo2 := fo2) (fo12 := fo12)
    (by fin5_p uR) (by fin5_p vR) (by fin5_p vR) (by fin5_a vR) (by fin5_p rR) huR hvR hstepR
    (by norm_num [fo1]) (by fin5_m fo1) (by norm_num [fo1, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]) hfo1_ge
    (by norm_num [fo2]) (by fin5_m fo2) (by norm_num [fo2, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]) hfo2_ge
    (by norm_num [fo12]) (by fin5_m fo12) (by norm_num [fo12, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]) hfo12_ge
    (pL01 := 191 / (4 * 10 ^ 8)) (pL02 := 1263 / 10 ^ 11) (pL012 := 1333 / 10 ^ 11)
    (pL01D2 := 5791 / 10 ^ 12) (pL02D1 := 2803 / (5 * 10 ^ 12)) (pL12D0 := 731 / (5 * 10 ^ 13))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (abelRelBound_fin5_le (by norm_num [rR, fo1, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo2, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo12, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo1, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo2, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo1, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (by norm_num [fecArqK3MissBound, pairSelect, wiredLan, RegimeLayout.link, RegimeLayout.told,
      mkRegimeTold, wiredLink, asymLink, wiredLan_linkEpisodes, epWiredOut, epZero, epZero,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean])

private theorem wl_ll_pair_miss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior wiredLan.told (mkRegimeMember wiredLan) P D)
    {ι₀ ι₁ : Type*} {st₀ : ι₀ → Time} {sq₀ : ι₀ → ℕ} {sym₀ : Fin (4 + 2) → ι₀}
    {ℓ₀ : Fin (4 + 2)} {att₀ : ℕ → ι₀} {tCap₀ : Time} {m₀ : Set Ω}
    {st₁ : ι₁ → Time} {sq₁ : ι₁ → ℕ} {sym₁ : Fin (4 + 2) → ι₁}
    {ℓ₁ : Fin (4 + 2)} {att₁ : ℕ → ι₁} {tCap₁ : Time} {m₁ : Set Ω}
    (hsch₀ :
      EvalLinkSchedule wiredLan 0 (piecewiseGrid5 ⟨38,
      by decide⟩) 3 (3 / 40) st₀ sq₀ sym₀ ℓ₀ att₀ tCap₀ D m₀)
    (hsch₁ :
      EvalLinkSchedule wiredLan 1 (piecewiseGrid5 ⟨38,
      by decide⟩) 3 (3 / 40) st₁ sq₁ sym₁ ℓ₁ att₁ tCap₁ D m₁) :
    P m₀ ≤ ENNReal.ofReal (949 / (2 * 10 ^ 9)) ∧ P m₁ ≤ ENNReal.ofReal (7513 / 10 ^ 10) := by
  exact ⟨wl_ll_spk0_miss_le hD hsch₀, wl_ll_spk1_miss_le hD hsch₁⟩

/-- Certified `(4 + 2, 4)` MDS-FEC + `K = 3` ARQ per-speaker miss bounds for `wiredLan`
under `lowLatencyWeights` at `piecewiseGrid5 ⟨38, _⟩ = 19 / 100` (`δ = 3 / 40`). -/
theorem wiredLan_lowLatency_evalMiss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior wiredLan.told (mkRegimeMember wiredLan) P D)
    {ι₀ ι₁ : Type*} {st₀ : ι₀ → Time} {sq₀ : ι₀ → ℕ} {sym₀ : Fin (4 + 2) → ι₀}
    {ℓ₀ : Fin (4 + 2)} {att₀ : ℕ → ι₀} {tCap₀ : Time} {m₀ : Set Ω}
    {st₁ : ι₁ → Time} {sq₁ : ι₁ → ℕ} {sym₁ : Fin (4 + 2) → ι₁}
    {ℓ₁ : Fin (4 + 2)} {att₁ : ℕ → ι₁} {tCap₁ : Time} {m₁ : Set Ω}
    (hsch₀ :
      EvalLinkSchedule wiredLan 0 (piecewiseGrid5 ⟨38,
      by decide⟩) 3 (3 / 40) st₀ sq₀ sym₀ ℓ₀ att₀ tCap₀ D m₀)
    (hsch₁ :
      EvalLinkSchedule wiredLan 1 (piecewiseGrid5 ⟨38,
      by decide⟩) 3 (3 / 40) st₁ sq₁ sym₁ ℓ₁ att₁ tCap₁ D m₁) :
    P m₀ ≤ ENNReal.ofReal (949 / (2 * 10 ^ 9)) ∧ P m₁ ≤ ENNReal.ofReal (7513 / 10 ^ 10) :=
  wl_ll_pair_miss_le hD hsch₀ hsch₁

/-- Certified `coupledObj` upper bound for `wiredLan` under `lowLatencyWeights` on `piecewiseGrid5`
at `j = 38` (`L = 19 / 100`, `J ≤ 25177 / 100`), for constant-level and `coupledGridOpt`. -/
theorem wiredLan_lowLatency_evalCoupledObj_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Dw : Ω → Draw (Fin 3) 2} (hD : Prior wiredLan.told (mkRegimeMember wiredLan) P Dw)
    {ι₀ ι₁ : Type*} {st₀ : ι₀ → Time} {sq₀ : ι₀ → ℕ} {sym₀ : Fin (4 + 2) → ι₀}
    {ℓ₀ : Fin (4 + 2)} {att₀ : ℕ → ι₀} {tCap₀ : Time} {m₀ : Set Ω}
    {st₁ : ι₁ → Time} {sq₁ : ι₁ → ℕ} {sym₁ : Fin (4 + 2) → ι₁}
    {ℓ₁ : Fin (4 + 2)} {att₁ : ℕ → ι₁} {tCap₁ : Time} {m₁ : Set Ω}
    (hsch₀ :
      EvalLinkSchedule wiredLan 0 (piecewiseGrid5 ⟨38,
      by decide⟩) 3 (3 / 40) st₀ sq₀ sym₀ ℓ₀ att₀ tCap₀ Dw m₀)
    (hsch₁ :
      EvalLinkSchedule wiredLan 1 (piecewiseGrid5 ⟨38,
      by decide⟩) 3 (3 / 40) st₁ sq₁ sym₁ ℓ₁ att₁ tCap₁ Dw m₁)
    {D : Fin 2 → ℝ → ℝ}
    (hD₀ : D 0 (piecewiseGrid5 ⟨38,
      by decide⟩) ≤ evalMissWeight wiredLan lowLatencyWeights * (P m₀).toReal)
    (hD₁ : D 1 (piecewiseGrid5 ⟨38,
      by decide⟩) ≤ evalMissWeight wiredLan lowLatencyWeights * (P m₁).toReal) :
    coupledObj 2 lowLatencyWeights (1 / 20) D (fun _ => piecewiseGrid5 ⟨38,
      by decide⟩) ≤ 25177 / 100
    ∧ coupledObj 2 lowLatencyWeights (1 / 20) D (coupledGridOpt lowLatencyWeights
      (1 / 20) piecewiseGrid5 D) ≤ 25177 / 100 := by
  have _ := hD.prob
  obtain ⟨hm₀, hm₁⟩ := wiredLan_lowLatency_evalMiss_le hD hsch₀ hsch₁
  exact evalCoupledObj_of_miss_le wiredLan lowLatencyWeights ⟨38,
    by decide⟩ (by norm_num) (by norm_num) hm₀ hm₁ hD₀ hD₁
    (by rw [evalMissWeight_lowLatency]; norm_num [Optimal.V2.levelPenalty, lowLatencyWeights,
    piecewiseGrid5])

private theorem wl_ls_s0_dsym {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior wiredLan.told (mkRegimeMember wiredLan) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember wiredLan) (D ω) 0 (wiredLan.told.host s)
        t q (1187 / 9600 - 4 / 125)} ≤ ENNReal.ofReal (12 / 390625) := by
  have hne : (0 : Fin 3) ≠ wiredLan.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember wiredLan).roundTrip 0 (wiredLan.told.host s) = 1 / 1000 := by
    fin_cases s <;> rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 691 / (25 * 10 ^ 9), 4747 / (5 * 10 ^ 13), 2027 / (5 * 10 ^ 15), 2681 / 10 ^ 18,
    2989 / 10 ^ 20, 2737 / (5 * 10 ^ 21)]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 4989 / (5 * 10 ^ 6), 153 / 312500, 2403 / 10 ^ 7, 1179 / 10 ^ 7, 5787 / 10 ^ 8,
    2841 / 10 ^ 8]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 9979 / 10 ^ 7, 4897 / 10 ^ 7, 601 / (25 * 10 ^ 5), 59 / (5 * 10 ^ 5),
    1447 / (25 * 10 ^ 6), 1421 / (5 * 10 ^ 7)]
  have hu₁ : ∀ k :
    Fin 7,
    min (wiredLan_delaySpecs s).hostTx.load ((wiredLan_delaySpecs s).hostTx.longer expNegQuad
    ((k.val : ℝ) * (4111 / 288000))) ≤ u₁ k := by
    dsimp only [wiredLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 5999 / 25000, 31921 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 58091 / 10 ^ 6, 2043 / 20000
    · ml1 epRtHost_valid epRtHost u₁, 14847 / 10 ^ 6, 16661 / (5 * 10 ^ 5)
    · ml1 epRtHost_valid epRtHost u₁, 21163 / (5 * 10 ^ 6), 11437 / 10 ^ 6
    · ml1 epRtHost_valid epRtHost u₁, 3437 / (25 * 10 ^ 5), 21163 / (5 * 10 ^ 6)
    · ml1 epRtHost_valid epRtHost u₁, 50557 / 10 ^ 8, 8519 / (5 * 10 ^ 6)
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (wiredLan_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (4111 / 288000)) ≤ v₂ k := by
    dsimp only [wiredLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 83659 / 10 ^ 5, 85469 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 17497 / 25000, 1461 / 2000
    · sl1 epWiredLink_valid epWiredLink v₂, 58551 / 10 ^ 5, 12487 / 20000
    · sl1 epWiredLink_valid epWiredLink v₂, 48983 / 10 ^ 5, 53363 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 20489 / 50000, 45609 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 17141 / 50000, 38981 / 10 ^ 5
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (wiredLan_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (4111 / 288000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 2843 / 10 ^ 8 :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 wiredLan_jitterRates, wiredLan_jitterRates s, 1, 4000, 1 / 200, 77749 / 10 ^ 7,
    571 / (25 * 10 ^ 7)
  exact obsDelay6_zeroStorm_le hD hne (wiredLan_delaySpecs s) (wiredLan_jitterRates s)
    (by fin_cases s <;> rfl) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    (by fin_cases s <;> rfl)
    (h := 4111 / 288000) (B_jit := 1 / 200) (q_ep := 2843 / 10 ^ 8) (q_jit :=
      571 / (25 * 10 ^ 7)) (θ₀₀ := 4000)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [wiredLan_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem wl_ls_s0_d0 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior wiredLan.told (mkRegimeMember wiredLan) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember wiredLan) (D ω) 0 (wiredLan.told.host s)
        t q (1187 / 9600)} ≤ ENNReal.ofReal (6157 / 10 ^ 9) := by
  have hne : (0 : Fin 3) ≠ wiredLan.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember wiredLan).roundTrip 0 (wiredLan.told.host s) = 1 / 1000 := by
    fin_cases s <;> rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 1771 / (5 * 10 ^ 11), 897 / (5 * 10 ^ 14), 73 / (4 * 10 ^ 16),
    603 / (125 * 10 ^ 18), 3037 / 10 ^ 23, 3847 / 10 ^ 25]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 193 / 250000, 2931 / 10 ^ 7, 1113 / 10 ^ 7, 4227 / 10 ^ 8, 1607 / 10 ^ 8,
    1527 / (25 * 10 ^ 7)]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 7721 / 10 ^ 7, 733 / (25 * 10 ^ 5), 557 / (5 * 10 ^ 6), 1057 / (25 * 10 ^ 6),
    201 / (125 * 10 ^ 5), 6109 / 10 ^ 9]
  have hu₁ : ∀ k :
    Fin 7,
    min (wiredLan_delaySpecs s).hostTx.load ((wiredLan_delaySpecs s).hostTx.longer expNegQuad
    ((k.val : ℝ) * (911581 / 46944000))) ≤ u₁ k := by
    dsimp only [wiredLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 14357 / 10 ^ 5, 5289 / 25000
    · ml1 epRtHost_valid epRtHost u₁, 10767 / (5 * 10 ^ 5), 4539 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 19223 / (5 * 10 ^ 6), 10519 / 10 ^ 6
    · ml1 epRtHost_valid epRtHost u₁, 697 / (8 * 10 ^ 5), 2803 / 10 ^ 6
    · ml1 epRtHost_valid epRtHost u₁, 1533 / 6250000, 697 / (8 * 10 ^ 5)
    · ml1 epRtHost_valid epRtHost u₁, 329 / (4 * 10 ^ 6), 7781 / (25 * 10 ^ 6)
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (wiredLan_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (911581 / 46944000)) ≤ v₂ k := by
    dsimp only [wiredLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 78449 / 10 ^ 5, 80767 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 30771 / 50000, 65233 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 48279 / 10 ^ 5, 52687 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 18937 / 50000, 21277 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 29713 / 10 ^ 5, 3437 / 10000
    · sl1 epWiredLink_valid epWiredLink v₂, 23311 / 10 ^ 5, 27761 / 10 ^ 5
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (wiredLan_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (911581 / 46944000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 611 / 10 ^ 8 :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 wiredLan_jitterRates, wiredLan_jitterRates s, 1, 4250, 1 / 163, 22029 / 10 ^ 7,
    1163 / (25 * 10 ^ 9)
  exact obsDelay6_zeroStorm_le hD hne (wiredLan_delaySpecs s) (wiredLan_jitterRates s)
    (by fin_cases s <;> rfl) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    (by fin_cases s <;> rfl)
    (h := 911581 / 46944000) (B_jit := 1 / 163) (q_ep := 611 / 10 ^ 8) (q_jit :=
      1163 / (25 * 10 ^ 9)) (θ₀₀ := 4250)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [wiredLan_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem wl_ls_s0_d1 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior wiredLan.told (mkRegimeMember wiredLan) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember wiredLan) (D ω) 0 (wiredLan.told.host s)
        t q (1187 / 9600 - 1 / 20)} ≤ ENNReal.ofReal (7173 / 10 ^ 8) := by
  have hne : (0 : Fin 3) ≠ wiredLan.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember wiredLan).roundTrip 0 (wiredLan.told.host s) = 1 / 1000 := by
    fin_cases s <;> rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 59 / (625 * 10 ^ 6), 1079 / 10 ^ 12, 1323 / 10 ^ 14, 1959 / 10 ^ 16,
    3859 / 10 ^ 18, 1051 / 10 ^ 19]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 291 / 250000, 6651 / 10 ^ 7, 951 / (25 * 10 ^ 5), 17 / 78125, 249 / (2 * 10 ^ 6),
    89 / 1250000]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 233 / (2 * 10 ^ 5), 1663 / (25 * 10 ^ 5), 761 / (2 * 10 ^ 6), 2177 / 10 ^ 7,
    623 / (5 * 10 ^ 6), 7121 / 10 ^ 8]
  have hu₁ : ∀ k :
    Fin 7,
    min (wiredLan_delaySpecs s).hostTx.load ((wiredLan_delaySpecs s).hostTx.longer expNegQuad
    ((k.val : ℝ) * (74201 / 6624000))) ≤ u₁ k := by
    dsimp only [wiredLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 32623 / 10 ^ 5, 8163 / 20000
    · ml1 epRtHost_valid epRtHost u₁, 5333 / 50000, 16667 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 1109 / 31250, 68429 / 10 ^ 6
    · ml1 epRtHost_valid epRtHost u₁, 6189 / (5 * 10 ^ 5), 28611 / 10 ^ 6
    · ml1 epRtHost_valid epRtHost u₁, 46363 / 10 ^ 7, 6189 / (5 * 10 ^ 5)
    · ml1 epRtHost_valid epRtHost u₁, 9413 / (5 * 10 ^ 6), 28033 / (5 * 10 ^ 6)
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (wiredLan_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (74201 / 6624000)) ≤ v₂ k := by
    dsimp only [wiredLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 43467 / 50000, 88407 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 3023 / 4000, 39079 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 65701 / 10 ^ 5, 69097 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 14279 / 25000, 61087 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 49653 / 10 ^ 5, 10801 / 20000
    · sl1 epWiredLink_valid epWiredLink v₂, 21583 / 50000, 1492 / 3125
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (wiredLan_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (74201 / 6624000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 3561 / (5 * 10 ^ 7) :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 wiredLan_jitterRates, wiredLan_jitterRates s, 1, 4000, 1 / 184, 53363 / 10 ^ 7,
    5069 / 10 ^ 10
  exact obsDelay6_zeroStorm_le hD hne (wiredLan_delaySpecs s) (wiredLan_jitterRates s)
    (by fin_cases s <;> rfl) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    (by fin_cases s <;> rfl)
    (h := 74201 / 6624000) (B_jit := 1 / 184) (q_ep := 3561 / (5 * 10 ^ 7)) (q_jit :=
      5069 / 10 ^ 10) (θ₀₀ := 4000)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [wiredLan_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem wl_ls_s0_d2 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior wiredLan.told (mkRegimeMember wiredLan) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember wiredLan) (D ω) 0 (wiredLan.told.host s)
        t q (1187 / 9600 - 2 * (1 / 20))} ≤ ENNReal.ofReal (4229 / (5 * 10 ^ 6)) := by
  have hne : (0 : Fin 3) ≠ wiredLan.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember wiredLan).roundTrip 0 (wiredLan.told.host s) = 1 / 1000 := by
    fin_cases s <;> rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 2571 / 10 ^ 9, 3963 / (5 * 10 ^ 9), 489 / (2 * 10 ^ 9), 7541 / 10 ^ 11,
    2327 / 10 ^ 11, 3593 / (5 * 10 ^ 11)]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 1757 / 10 ^ 6, 1517 / 10 ^ 6, 131 / 10 ^ 5, 1131 / 10 ^ 6, 4883 / (5 * 10 ^ 6),
    8433 / 10 ^ 7]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 11 / 6250, 759 / (5 * 10 ^ 5), 1311 / 10 ^ 6, 283 / 250000, 9767 / 10 ^ 7,
    4217 / (5 * 10 ^ 6)]
  have hu₁ : ∀ k :
    Fin 7,
    min (wiredLan_delaySpecs s).hostTx.load ((wiredLan_delaySpecs s).hostTx.longer expNegQuad
    ((k.val : ℝ) * (847 / 288000))) ≤ u₁ k := by
    dsimp only [wiredLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 74521 / 10 ^ 5, 19759 / 25000
    · ml1 epRtHost_valid epRtHost u₁, 55533 / 10 ^ 5, 31233 / 50000
    · ml1 epRtHost_valid epRtHost u₁, 5173 / 12500, 4937 / 10000
    · ml1 epRtHost_valid epRtHost u₁, 30841 / 10 ^ 5, 1951 / 5000
    · ml1 epRtHost_valid epRtHost u₁, 4597 / 20000, 30841 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 3427 / 20000, 24377 / 10 ^ 5
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (wiredLan_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (847 / 288000)) ≤ v₂ k := by
    dsimp only [wiredLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 96391 / 10 ^ 5, 96817 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 5807 / 6250, 18747 / 20000
    · sl1 epWiredLink_valid epWiredLink v₂, 44779 / 50000, 90751 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 43163 / 50000, 87863 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 8321 / 10000, 42533 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 40103 / 50000, 41179 / 50000
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (wiredLan_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (847 / 288000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 1687 / (2 * 10 ^ 6) :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 wiredLan_jitterRates, wiredLan_jitterRates s, 1, 4000, 1 / 200, 77749 / 10 ^ 7,
    571 / (25 * 10 ^ 7)
  exact obsDelay6_zeroStorm_le hD hne (wiredLan_delaySpecs s) (wiredLan_jitterRates s)
    (by fin_cases s <;> rfl) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    (by fin_cases s <;> rfl)
    (h := 847 / 288000) (B_jit := 1 / 200) (q_ep := 1687 / (2 * 10 ^ 6)) (q_jit :=
      571 / (25 * 10 ^ 7)) (θ₀₀ := 4000)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [wiredLan_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem wl_ls_s1_dsym {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior wiredLan.told (mkRegimeMember wiredLan) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember wiredLan) (D ω) 0 (wiredLan.told.host s)
        t q (1091 / 9600 - 4 / 125)} ≤ ENNReal.ofReal (4907 / 10 ^ 8) := by
  have hne : (0 : Fin 3) ≠ wiredLan.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember wiredLan).roundTrip 0 (wiredLan.told.host s) = 1 / 1000 := by
    fin_cases s <;> rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 5381 / 10 ^ 11, 221 / (625 * 10 ^ 9), 329 / (125 * 10 ^ 12), 2623 / 10 ^ 17,
    121 / (3125 * 10 ^ 14), 1717 / (2 * 10 ^ 20)]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 217 / (2 * 10 ^ 5), 5781 / 10 ^ 7, 3083 / 10 ^ 7, 411 / (25 * 10 ^ 5), 8767 / 10 ^ 8,
    1169 / (25 * 10 ^ 6)]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 543 / (5 * 10 ^ 5), 2891 / (5 * 10 ^ 6), 771 / (25 * 10 ^ 5),
    329 / (2 * 10 ^ 6), 137 / 1562500, 4677 / 10 ^ 8]
  have hu₁ : ∀ k :
    Fin 7,
    min (wiredLan_delaySpecs s).hostTx.load ((wiredLan_delaySpecs s).hostTx.longer expNegQuad
    ((k.val : ℝ) * (3631 / 288000))) ≤ u₁ k := by
    dsimp only [wiredLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 14173 / 50000, 36473 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 40349 / (5 * 10 ^ 5), 6659 / 50000
    · ml1 epRtHost_valid epRtHost u₁, 237 / 10000, 49131 / 10 ^ 6
    · ml1 epRtHost_valid epRtHost u₁, 14973 / (2 * 10 ^ 6), 18691 / 10 ^ 6
    · ml1 epRtHost_valid epRtHost u₁, 26089 / 10 ^ 7, 14973 / (2 * 10 ^ 6)
    · ml1 epRtHost_valid epRtHost u₁, 629 / 625000, 31947 / 10 ^ 7
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (wiredLan_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (3631 / 288000)) ≤ v₂ k := by
    dsimp only [wiredLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 4271 / 5000, 87051 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 14593 / 20000, 37889 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 62327 / 10 ^ 5, 13193 / 20000
    · sl1 epWiredLink_valid epWiredLink v₂, 53239 / 10 ^ 5, 57423 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 45477 / 10 ^ 5, 49987 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 19423 / 50000, 21757 / 50000
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (wiredLan_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (3631 / 288000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 2339 / (5 * 10 ^ 7) :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 wiredLan_jitterRates, wiredLan_jitterRates s, 1, 4000, 1 / 200, 77749 / 10 ^ 7,
    571 / (25 * 10 ^ 7)
  exact obsDelay6_zeroStorm_le hD hne (wiredLan_delaySpecs s) (wiredLan_jitterRates s)
    (by fin_cases s <;> rfl) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    (by fin_cases s <;> rfl)
    (h := 3631 / 288000) (B_jit := 1 / 200) (q_ep := 2339 / (5 * 10 ^ 7)) (q_jit :=
      571 / (25 * 10 ^ 7)) (θ₀₀ := 4000)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [wiredLan_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem wl_ls_s1_d0 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior wiredLan.told (mkRegimeMember wiredLan) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember wiredLan) (D ω) 0 (wiredLan.told.host s)
        t q (1091 / 9600)} ≤ ENNReal.ofReal (1007 / 10 ^ 8) := by
  have hne : (0 : Fin 3) ≠ wiredLan.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember wiredLan).roundTrip 0 (wiredLan.told.host s) = 1 / 1000 := by
    fin_cases s <;> rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 3327 / (5 * 10 ^ 11), 1491 / (25 * 10 ^ 13), 9003 / 10 ^ 18, 1503 / (5 * 10 ^ 19),
    1087 / (5 * 10 ^ 21), 3007 / 10 ^ 24]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 8353 / 10 ^ 7, 3431 / 10 ^ 7, 141 / 10 ^ 6, 181 / 3125000, 2381 / 10 ^ 8,
    9793 / 10 ^ 9]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 4177 / (5 * 10 ^ 6), 429 / 1250000, 1411 / 10 ^ 7, 5793 / 10 ^ 8,
    1191 / (5 * 10 ^ 7), 4897 / (5 * 10 ^ 8)]
  have hu₁ : ∀ k :
    Fin 7,
    min (wiredLan_delaySpecs s).hostTx.load ((wiredLan_delaySpecs s).hostTx.longer expNegQuad
    ((k.val : ℝ) * (457223 / 25632000))) ≤ u₁ k := by
    dsimp only [wiredLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 16809 / 10 ^ 5, 4801 / 20000
    · ml1 epRtHost_valid epRtHost u₁, 727 / 25000, 11627 / (2 * 10 ^ 5)
    · ml1 epRtHost_valid epRtHost u₁, 7163 / 1250000, 14863 / 10 ^ 6
    · ml1 epRtHost_valid epRtHost u₁, 1721 / 1250000, 42381 / 10 ^ 7
    · ml1 epRtHost_valid epRtHost u₁, 40131 / 10 ^ 8, 1721 / 1250000
    · ml1 epRtHost_valid epRtHost u₁, 3439 / (25 * 10 ^ 6), 12659 / (25 * 10 ^ 6)
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (wiredLan_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (457223 / 25632000)) ≤ v₂ k := by
    dsimp only [wiredLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 40007 / 50000, 10273 / 12500
    · sl1 epWiredLink_valid epWiredLink v₂, 32011 / 50000, 67541 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 25613 / 50000, 13877 / 25000
    · sl1 epWiredLink_valid epWiredLink v₂, 10247 / 25000, 22809 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 32797 / 10 ^ 5, 37491 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 6561 / 25000, 7703 / 25000
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (wiredLan_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (457223 / 25632000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 1959 / (2 * 10 ^ 8) :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 wiredLan_jitterRates, wiredLan_jitterRates s, 1, 4250, 1 / 178, 34169 / 10 ^ 7,
    2693 / 10 ^ 10
  exact obsDelay6_zeroStorm_le hD hne (wiredLan_delaySpecs s) (wiredLan_jitterRates s)
    (by fin_cases s <;> rfl) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    (by fin_cases s <;> rfl)
    (h := 457223 / 25632000) (B_jit := 1 / 178) (q_ep := 1959 / (2 * 10 ^ 8)) (q_jit :=
      2693 / 10 ^ 10) (θ₀₀ := 4250)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [wiredLan_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem wl_ls_s1_d1 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior wiredLan.told (mkRegimeMember wiredLan) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember wiredLan) (D ω) 0 (wiredLan.told.host s)
        t q (1091 / 9600 - 1 / 20)} ≤ ENNReal.ofReal (1173 / 10 ^ 7) := by
  have hne : (0 : Fin 3) ≠ wiredLan.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember wiredLan).roundTrip 0 (wiredLan.told.host s) = 1 / 1000 := by
    fin_cases s <;> rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 1787 / 10 ^ 10, 3841 / 10 ^ 12, 2131 / (25 * 10 ^ 12), 2091 / 10 ^ 15,
    6111 / 10 ^ 17, 1117 / (5 * 10 ^ 17)]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 63 / 50000, 3899 / (5 * 10 ^ 6), 4829 / 10 ^ 7, 2991 / 10 ^ 7, 463 / (25 * 10 ^ 5),
    287 / (25 * 10 ^ 5)]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 1261 / 10 ^ 6, 7799 / 10 ^ 7, 483 / 10 ^ 6, 187 / 625000, 1853 / 10 ^ 7,
    1149 / 10 ^ 7]
  have hu₁ : ∀ k :
    Fin 7,
    min (wiredLan_delaySpecs s).hostTx.load ((wiredLan_delaySpecs s).hostTx.longer expNegQuad
    ((k.val : ℝ) * (2767 / 288000))) ≤ u₁ k := by
    dsimp only [wiredLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 38261 / 10 ^ 5, 23183 / 50000
    · ml1 epRtHost_valid epRtHost u₁, 14651 / 10 ^ 5, 21503 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 56547 / 10 ^ 6, 99939 / 10 ^ 6
    · ml1 epRtHost_valid epRtHost u₁, 2797 / 125000, 46853 / 10 ^ 6
    · ml1 epRtHost_valid epRtHost u₁, 46251 / (5 * 10 ^ 6), 2797 / 125000
    · ml1 epRtHost_valid epRtHost u₁, 40437 / 10 ^ 7, 687 / 62500
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (wiredLan_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (2767 / 288000)) ≤ v₂ k := by
    dsimp only [wiredLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 22171 / 25000, 89971 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 9831 / 12500, 20237 / 25000
    · sl1 epWiredLink_valid epWiredLink v₂, 17437 / 25000, 7283 / 10000
    · sl1 epWiredLink_valid epWiredLink v₂, 12371 / 20000, 32763 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 10971 / 20000, 29477 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 6081 / 12500, 26521 / 50000
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (wiredLan_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (2767 / 288000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 23 / (2 * 10 ^ 5) :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 wiredLan_jitterRates, wiredLan_jitterRates s, 1, 4000, 1 / 200, 77749 / 10 ^ 7,
    571 / (25 * 10 ^ 7)
  exact obsDelay6_zeroStorm_le hD hne (wiredLan_delaySpecs s) (wiredLan_jitterRates s)
    (by fin_cases s <;> rfl) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    (by fin_cases s <;> rfl)
    (h := 2767 / 288000) (B_jit := 1 / 200) (q_ep := 23 / (2 * 10 ^ 5)) (q_jit :=
      571 / (25 * 10 ^ 7)) (θ₀₀ := 4000)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [wiredLan_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem wl_ls_s1_d2 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior wiredLan.told (mkRegimeMember wiredLan) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember wiredLan) (D ω) 0 (wiredLan.told.host s)
        t q (1091 / 9600 - 2 * (1 / 20))} ≤ ENNReal.ofReal (697 / (5 * 10 ^ 5)) := by
  have hne : (0 : Fin 3) ≠ wiredLan.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember wiredLan).roundTrip 0 (wiredLan.told.host s) = 1 / 1000 := by
    fin_cases s <;> rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 2503 / (5 * 10 ^ 8), 3007 / 10 ^ 9, 1807 / 10 ^ 9, 217 / (2 * 10 ^ 8),
    6517 / 10 ^ 10, 783 / (2 * 10 ^ 9)]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 1909 / 10 ^ 6, 28 / 15625, 1681 / 10 ^ 6, 789 / (5 * 10 ^ 5), 1481 / 10 ^ 6,
    1389 / 10 ^ 6]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 957 / (5 * 10 ^ 5), 449 / 250000, 1683 / 10 ^ 6, 79 / 50000, 741 / (5 * 10 ^ 5),
    139 / 10 ^ 5]
  have hu₁ : ∀ k :
    Fin 7,
    min (wiredLan_delaySpecs s).hostTx.load ((wiredLan_delaySpecs s).hostTx.longer expNegQuad
    ((k.val : ℝ) * (367 / 288000))) ≤ u₁ k := by
    dsimp only [wiredLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 22009 / 25000, 22577 / 25000
    · ml1 epRtHost_valid epRtHost u₁, 77503 / 10 ^ 5, 20389 / 25000
    · ml1 epRtHost_valid epRtHost u₁, 6823 / 10000, 73651 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 60067 / 10 ^ 5, 66513 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 661 / 1250, 60067 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 46553 / 10 ^ 5, 10849 / 20000
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (wiredLan_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (367 / 288000)) ≤ v₂ k := by
    dsimp only [wiredLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 4921 / 5000, 98609 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 19373 / 20000, 24309 / 25000
    · sl1 epWiredLink_valid epWiredLink v₂, 47667 / 50000, 47941 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 23457 / 25000, 23637 / 25000
    · sl1 epWiredLink_valid epWiredLink v₂, 18469 / 20000, 5827 / 6250
    · sl1 epWiredLink_valid epWiredLink v₂, 45443 / 50000, 45967 / 50000
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (wiredLan_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (367 / 288000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 1391 / 10 ^ 6 :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 wiredLan_jitterRates, wiredLan_jitterRates s, 1, 4000, 1 / 200, 77749 / 10 ^ 7,
    571 / (25 * 10 ^ 7)
  exact obsDelay6_zeroStorm_le hD hne (wiredLan_delaySpecs s) (wiredLan_jitterRates s)
    (by fin_cases s <;> rfl) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    (by fin_cases s <;> rfl)
    (h := 367 / 288000) (B_jit := 1 / 200) (q_ep := 1391 / 10 ^ 6) (q_jit :=
      571 / (25 * 10 ^ 7)) (θ₀₀ := 4000)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [wiredLan_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private abbrev wl_ls_uR : Fin 5 → ℝ := ![
    1 / 120000, 5617 / 10 ^ 11, 77 / (2 * 10 ^ 11), 119 / (4 * 10 ^ 13), 61 / (2 * 10 ^ 15)]
private abbrev wl_ls_vR : Fin 5 → ℝ := ![1 / 500, 1091 / 10 ^ 6, 1461 / (25 * 10 ^ 5), 3133 / 10 ^ 7, 21 / 125000]
private abbrev wl_ls_rR : Fin 5 → ℝ := ![
    2009 / 10 ^ 6, 273 / 250000, 1169 / (2 * 10 ^ 6), 1567 / (5 * 10 ^ 6), 1681 / 10 ^ 7]
private abbrev wl_ls_fo1 : Fin 5 → ℝ := ![
    411 / (25 * 10 ^ 7), 307 / 10 ^ 8, 2867 / (5 * 10 ^ 8), 67 / 6250000, 1 / 50000]
private abbrev wl_ls_fo2 : Fin 5 → ℝ := ![
    271 / (2 * 10 ^ 9), 2527 / 10 ^ 10, 943 / (2 * 10 ^ 9), 4401 / (5 * 10 ^ 9),
    411 / (25 * 10 ^ 7)]
private abbrev wl_ls_fo12 : Fin 5 → ℝ := ![
    169 / (125 * 10 ^ 7), 631 / (25 * 10 ^ 8), 4713 / 10 ^ 10, 4401 / (5 * 10 ^ 9),
    411 / (25 * 10 ^ 7)]

private theorem wl_ls_prep :
    (∀ k : Fin 5, min epRtHost.load (epRtHost.longer expNegQuad ((k.val :
    ℝ) * ((1 / 20) / 4))) ≤ wl_ls_uR k) ∧ (∀ k : Fin 5, scaledLonger 1 epWiredLink expNegQuad ((k.val :
    ℝ) * ((1 / 20) / 4)) ≤ wl_ls_vR k) ∧ (∀ k : Fin 5, abelConvAt wl_ls_uR wl_ls_vR k ≤ wl_ls_rR k) ∧ (∀ k : Fin 5, epTwiceCramer epWiredOut expNegQuad (max 0 (1 / 20 - (k.val :
    ℝ) * ((1 / 20) / 4))) ≤ wl_ls_fo1 k) ∧ (∀ k : Fin 5, epTwiceCramer epWiredOut expNegQuad (max 0 (2 * (1 / 20) - (k.val :
    ℝ) * ((1 / 20) / 4))) ≤ wl_ls_fo2 k) ∧ (∀ k : Fin 5, epThreeCramer epWiredOut expNegQuad (max 0 (1 / 20 - (k.val :
    ℝ) * ((1 / 20) / 4))) (max 0 (1 / 20 - (k.val :
    ℝ) * ((1 / 20) / 4))) (max 0 (2 * (1 / 20) - (k.val : ℝ) * ((1 / 20) / 4))) ≤ wl_ls_fo12 k) := by
  let uR : Fin 5 → ℝ := wl_ls_uR
  let vR : Fin 5 → ℝ := wl_ls_vR
  let rR : Fin 5 → ℝ := wl_ls_rR
  have huR : ∀ k : Fin 5, min epRtHost.load (epRtHost.longer expNegQuad ((k.val :
    ℝ) * ((1 / 20) / 4))) ≤ uR k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost uR
    · ml1 epRtHost_valid epRtHost uR, 7163 / 25000, 36789 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost uR, 20609 / 250000, 13549 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost uR, 12219 / (5 * 10 ^ 5), 50387 / 10 ^ 6
    · ml1 epRtHost_valid epRtHost uR, 77749 / 10 ^ 7, 19303 / 10 ^ 6
  have hvR : ∀ k : Fin 5, scaledLonger 1 epWiredLink expNegQuad ((k.val :
    ℝ) * ((1 / 20) / 4)) ≤ vR k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink vR
    · sl1 epWiredLink_valid epWiredLink vR, 17107 / 20000, 43577 / 50000
    · sl1 epWiredLink_valid epWiredLink vR, 36581 / 50000, 37979 / 50000
    · sl1 epWiredLink_valid epWiredLink vR, 62579 / 10 ^ 5, 331 / 500
    · sl1 epWiredLink_valid epWiredLink vR, 53527 / 10 ^ 5, 11539 / 20000
  have hstepR : ∀ k : Fin 5, abelConvAt uR vR k ≤ rR k := by abel5 uR vR rR
  mkB0 hoB_0 ho2_0 epWiredOut, 0, 1 / 50000, 1 / 50000
  mkB1 hoB_1 ho2_1 epWiredOut_valid epWiredOut, 1 / 80, 1071 / 10 ^ 8, 10711 / 10 ^ 9,
    2677 / (25 * 10 ^ 7), 1, 21721 / 25000, 17107 / 20000, 43441 / 50000
  mkB1 hoB_2 ho2_2 epWiredOut_valid epWiredOut, 1 / 40, 57333 / 10 ^ 10, 57337 / 10 ^ 10,
    14329 / (25 * 10 ^ 8), 1, 75489 / 10 ^ 5, 36581 / 50000, 18871 / 25000
  mkB1 hoB_3 ho2_3 epWiredOut_valid epWiredOut, 3 / 80, 15347 / (5 * 10 ^ 9), 15349 / (5 * 10 ^ 9),
    767 / (25 * 10 ^ 7), 1, 16397 / 25000, 62579 / 10 ^ 5, 32791 / 50000
  mkB1 hoB_4 ho2_4 epWiredOut_valid epWiredOut, 1 / 20, 16433 / 10 ^ 10, 16437 / 10 ^ 10,
    16423 / 10 ^ 10, 99999 / 10 ^ 5, 11397 / 20000, 53527 / 10 ^ 5, 56979 / 10 ^ 5
  mkB1 hoB_5 ho2_5 epWiredOut_valid epWiredOut, 1 / 16, 3519 / (4 * 10 ^ 9), 17603 / (2 * 10 ^ 10),
    87903 / 10 ^ 11, 99999 / 10 ^ 5, 49511 / 10 ^ 5, 5723 / 12500, 1547 / 3125
  mkB1 hoB_6 ho2_6 epWiredOut_valid epWiredOut, 3 / 40, 23551 / (5 * 10 ^ 10),
    23571 / (5 * 10 ^ 10), 11763 / (25 * 10 ^ 9), 99999 / 10 ^ 5, 43017 / 10 ^ 5, 39161 / 10 ^ 5,
    4301 / 10000
  mkB1 hoB_7 ho2_7 epWiredOut_valid epWiredOut, 7 / 80, 25221 / 10 ^ 11, 25261 / 10 ^ 11,
    6297 / (25 * 10 ^ 9), 49999 / 50000, 299 / 800, 33497 / 10 ^ 5, 4671 / 12500
  mkB1 hoB_8 ho2_8 epWiredOut_valid epWiredOut, 1 / 10, 6753 / (5 * 10 ^ 10), 6773 / (5 * 10 ^ 10),
    3371 / (25 * 10 ^ 9), 49999 / 50000, 16237 / 50000, 7163 / 25000, 32467 / 10 ^ 5
  let fo1 : Fin 5 → ℝ := wl_ls_fo1
  let fo2 : Fin 5 → ℝ := wl_ls_fo2
  let fo12 : Fin 5 → ℝ := wl_ls_fo12
  have hfo1_ge : ∀ k : Fin 5, epTwiceCramer epWiredOut expNegQuad (max 0 (1 / 20 - (k.val :
    ℝ) * ((1 / 20) / 4))) ≤ fo1 k := by
    lk5_all fo1 ho2_4 ho2_3 ho2_2 ho2_1 ho2_0
  have hfo2_ge : ∀ k : Fin 5, epTwiceCramer epWiredOut expNegQuad (max 0 (2 * (1 / 20) - (k.val :
    ℝ) * ((1 / 20) / 4))) ≤ fo2 k := by
    lk5_all fo2 ho2_8 ho2_7 ho2_6 ho2_5 ho2_4
  have hfo12_ge : ∀ k : Fin 5, epThreeCramer epWiredOut expNegQuad (max 0 (1 / 20 - (k.val :
    ℝ) * ((1 / 20) / 4))) (max 0 (1 / 20 - (k.val :
    ℝ) * ((1 / 20) / 4))) (max 0 (2 * (1 / 20) - (k.val : ℝ) * ((1 / 20) / 4))) ≤ fo12 k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · ep3_fin5 epWiredOut_valid epWiredOut fo12 ho2_8 hoB_8 hoB_4
    · ep3_fin5 epWiredOut_valid epWiredOut fo12 ho2_7 hoB_7 hoB_3
    · ep3_fin5 epWiredOut_valid epWiredOut fo12 ho2_6 hoB_6 hoB_2
    · ep3_fin5 epWiredOut_valid epWiredOut fo12 ho2_5 hoB_5 hoB_1
    · ep3_fin5 epWiredOut_valid epWiredOut fo12 ho2_4 hoB_4 hoB_0
  exact ⟨huR, hvR, hstepR, hfo1_ge, hfo2_ge, hfo12_ge⟩

private theorem wl_ls_spk0_miss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior wiredLan.told (mkRegimeMember wiredLan) P D)
    {ι₀ : Type*} {st₀ : ι₀ → Time} {sq₀ : ι₀ → ℕ} {sym₀ : Fin (4 + 2) → ι₀}
    {ℓ₀ : Fin (4 + 2)} {att₀ : ℕ → ι₀} {tCap₀ : Time} {m₀ : Set Ω}
    (hsch₀ :
      EvalLinkSchedule wiredLan 0 (piecewiseGrid5 ⟨27,
      by decide⟩) 3 (1 / 20) st₀ sq₀ sym₀ ℓ₀ att₀ tCap₀ D m₀) :
    P m₀ ≤ ENNReal.ofReal (1263 / (2 * 10 ^ 8)) := by
  let uR := wl_ls_uR; let vR := wl_ls_vR; let rR := wl_ls_rR
  let fo1 := wl_ls_fo1; let fo2 := wl_ls_fo2; let fo12 := wl_ls_fo12
  obtain ⟨huR, hvR, hstepR, hfo1_ge, hfo2_ge, hfo12_ge⟩ := wl_ls_prep
  exact
  evalK3_zeroBurst_miss_le hD (wiredLan_delaySpecs 0) (wiredLan_linkEpisodes 0)
    (by norm_num [wiredLan_linkEpisodes, epWiredOut, TwoPhaseEpisodes.load,
      TwoPhaseEpisodes.mean]) (by rfl) hsch₀ (Dnet := 1187 / 9600)
    (by rw [evalSpeakerOverhead_zero]; norm_num [piecewiseGrid5]) (by norm_num)
    (hDsym := (fun j' => wl_ls_s0_dsym hD 0 _ _)) (hD0 := (wl_ls_s0_d0 hD 0 _ _))
    (hD1 := (wl_ls_s0_d1 hD 0 _ _)) (hD2 := (wl_ls_s0_d2 hD 0 _ _))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (uR := uR) (vR := vR) (rR := rR) (fo1 := fo1) (fo2 := fo2) (fo12 := fo12)
    (by fin5_p uR) (by fin5_p vR) (by fin5_p vR) (by fin5_a vR) (by fin5_p rR) huR hvR hstepR
    (by norm_num [fo1]) (by fin5_m fo1) (by norm_num [fo1, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]) hfo1_ge
    (by norm_num [fo2]) (by fin5_m fo2) (by norm_num [fo2, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]) hfo2_ge
    (by norm_num [fo12]) (by fin5_m fo12) (by norm_num [fo12, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]) hfo12_ge
    (pL01 := 207 / (125 * 10 ^ 6)) (pL02 := 349 / (25 * 10 ^ 8)) (pL012 := 1433 / 10 ^ 10)
    (pL01D2 := 267 / (25 * 10 ^ 9)) (pL02D1 := 287 / (2 * 10 ^ 11)) (pL12D0 :=
      77 / (625 * 10 ^ 9))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (abelRelBound_fin5_le (by norm_num [rR, fo1, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo2, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo12, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo1, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo2, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo1, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (by norm_num [fecArqK3MissBound, pairSelect, wiredLan, RegimeLayout.link, RegimeLayout.told,
      mkRegimeTold, wiredLink, asymLink, wiredLan_linkEpisodes, epWiredOut, epZero, epZero,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean])

private theorem wl_ls_spk1_miss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior wiredLan.told (mkRegimeMember wiredLan) P D)
    {ι₁ : Type*} {st₁ : ι₁ → Time} {sq₁ : ι₁ → ℕ} {sym₁ : Fin (4 + 2) → ι₁}
    {ℓ₁ : Fin (4 + 2)} {att₁ : ℕ → ι₁} {tCap₁ : Time} {m₁ : Set Ω}
    (hsch₁ :
      EvalLinkSchedule wiredLan 1 (piecewiseGrid5 ⟨27,
      by decide⟩) 3 (1 / 20) st₁ sq₁ sym₁ ℓ₁ att₁ tCap₁ D m₁) :
    P m₁ ≤ ENNReal.ofReal (4 / 390625) := by
  let uR := wl_ls_uR; let vR := wl_ls_vR; let rR := wl_ls_rR
  let fo1 := wl_ls_fo1; let fo2 := wl_ls_fo2; let fo12 := wl_ls_fo12
  obtain ⟨huR, hvR, hstepR, hfo1_ge, hfo2_ge, hfo12_ge⟩ := wl_ls_prep
  exact
  evalK3_zeroBurst_miss_le hD (wiredLan_delaySpecs 1) (wiredLan_linkEpisodes 1)
    (by norm_num [wiredLan_linkEpisodes, epWiredOut, TwoPhaseEpisodes.load,
      TwoPhaseEpisodes.mean]) (by rfl) hsch₁ (Dnet := 1091 / 9600)
    (by rw [evalSpeakerOverhead_one]; norm_num [piecewiseGrid5]) (by norm_num)
    (hDsym := (fun j' => wl_ls_s1_dsym hD 1 _ _)) (hD0 := (wl_ls_s1_d0 hD 1 _ _))
    (hD1 := (wl_ls_s1_d1 hD 1 _ _)) (hD2 := (wl_ls_s1_d2 hD 1 _ _))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (uR := uR) (vR := vR) (rR := rR) (fo1 := fo1) (fo2 := fo2) (fo12 := fo12)
    (by fin5_p uR) (by fin5_p vR) (by fin5_p vR) (by fin5_a vR) (by fin5_p rR) huR hvR hstepR
    (by norm_num [fo1]) (by fin5_m fo1) (by norm_num [fo1, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]) hfo1_ge
    (by norm_num [fo2]) (by fin5_m fo2) (by norm_num [fo2, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]) hfo2_ge
    (by norm_num [fo12]) (by fin5_m fo12) (by norm_num [fo12, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]) hfo12_ge
    (pL01 := 207 / (125 * 10 ^ 6)) (pL02 := 349 / (25 * 10 ^ 8)) (pL012 := 1433 / 10 ^ 10)
    (pL01D2 := 651 / (5 * 10 ^ 10)) (pL02D1 := 1173 / (5 * 10 ^ 11)) (pL12D0 :=
      1007 / (5 * 10 ^ 12))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (abelRelBound_fin5_le (by norm_num [rR, fo1, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo2, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo12, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo1, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo2, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo1, wiredLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (by norm_num [fecArqK3MissBound, pairSelect, wiredLan, RegimeLayout.link, RegimeLayout.told,
      mkRegimeTold, wiredLink, asymLink, wiredLan_linkEpisodes, epWiredOut, epZero, epZero,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean])

private theorem wl_ls_pair_miss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior wiredLan.told (mkRegimeMember wiredLan) P D)
    {ι₀ ι₁ : Type*} {st₀ : ι₀ → Time} {sq₀ : ι₀ → ℕ} {sym₀ : Fin (4 + 2) → ι₀}
    {ℓ₀ : Fin (4 + 2)} {att₀ : ℕ → ι₀} {tCap₀ : Time} {m₀ : Set Ω}
    {st₁ : ι₁ → Time} {sq₁ : ι₁ → ℕ} {sym₁ : Fin (4 + 2) → ι₁}
    {ℓ₁ : Fin (4 + 2)} {att₁ : ℕ → ι₁} {tCap₁ : Time} {m₁ : Set Ω}
    (hsch₀ :
      EvalLinkSchedule wiredLan 0 (piecewiseGrid5 ⟨27,
      by decide⟩) 3 (1 / 20) st₀ sq₀ sym₀ ℓ₀ att₀ tCap₀ D m₀)
    (hsch₁ :
      EvalLinkSchedule wiredLan 1 (piecewiseGrid5 ⟨27,
      by decide⟩) 3 (1 / 20) st₁ sq₁ sym₁ ℓ₁ att₁ tCap₁ D m₁) :
    P m₀ ≤ ENNReal.ofReal (1263 / (2 * 10 ^ 8)) ∧ P m₁ ≤ ENNReal.ofReal (4 / 390625) := by
  exact ⟨wl_ls_spk0_miss_le hD hsch₀, wl_ls_spk1_miss_le hD hsch₁⟩

/-- Certified `(4 + 2, 4)` MDS-FEC + `K = 3` ARQ per-speaker miss bounds for `wiredLan`
under `lipSyncWeights` at `piecewiseGrid5 ⟨27, _⟩ = 27 / 200` (`δ = 1 / 20`). -/
theorem wiredLan_lipSync_evalMiss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior wiredLan.told (mkRegimeMember wiredLan) P D)
    {ι₀ ι₁ : Type*} {st₀ : ι₀ → Time} {sq₀ : ι₀ → ℕ} {sym₀ : Fin (4 + 2) → ι₀}
    {ℓ₀ : Fin (4 + 2)} {att₀ : ℕ → ι₀} {tCap₀ : Time} {m₀ : Set Ω}
    {st₁ : ι₁ → Time} {sq₁ : ι₁ → ℕ} {sym₁ : Fin (4 + 2) → ι₁}
    {ℓ₁ : Fin (4 + 2)} {att₁ : ℕ → ι₁} {tCap₁ : Time} {m₁ : Set Ω}
    (hsch₀ :
      EvalLinkSchedule wiredLan 0 (piecewiseGrid5 ⟨27,
      by decide⟩) 3 (1 / 20) st₀ sq₀ sym₀ ℓ₀ att₀ tCap₀ D m₀)
    (hsch₁ :
      EvalLinkSchedule wiredLan 1 (piecewiseGrid5 ⟨27,
      by decide⟩) 3 (1 / 20) st₁ sq₁ sym₁ ℓ₁ att₁ tCap₁ D m₁) :
    P m₀ ≤ ENNReal.ofReal (1263 / (2 * 10 ^ 8)) ∧ P m₁ ≤ ENNReal.ofReal (4 / 390625) :=
  wl_ls_pair_miss_le hD hsch₀ hsch₁

/-- Certified `coupledObj` upper bound for `wiredLan` under `lipSyncWeights` on `piecewiseGrid5`
at `j = 27` (`L = 27 / 200`, `J ≤ 2087 / 2`), for constant-level and `coupledGridOpt`. -/
theorem wiredLan_lipSync_evalCoupledObj_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Dw : Ω → Draw (Fin 3) 2} (hD : Prior wiredLan.told (mkRegimeMember wiredLan) P Dw)
    {ι₀ ι₁ : Type*} {st₀ : ι₀ → Time} {sq₀ : ι₀ → ℕ} {sym₀ : Fin (4 + 2) → ι₀}
    {ℓ₀ : Fin (4 + 2)} {att₀ : ℕ → ι₀} {tCap₀ : Time} {m₀ : Set Ω}
    {st₁ : ι₁ → Time} {sq₁ : ι₁ → ℕ} {sym₁ : Fin (4 + 2) → ι₁}
    {ℓ₁ : Fin (4 + 2)} {att₁ : ℕ → ι₁} {tCap₁ : Time} {m₁ : Set Ω}
    (hsch₀ :
      EvalLinkSchedule wiredLan 0 (piecewiseGrid5 ⟨27,
      by decide⟩) 3 (1 / 20) st₀ sq₀ sym₀ ℓ₀ att₀ tCap₀ Dw m₀)
    (hsch₁ :
      EvalLinkSchedule wiredLan 1 (piecewiseGrid5 ⟨27,
      by decide⟩) 3 (1 / 20) st₁ sq₁ sym₁ ℓ₁ att₁ tCap₁ Dw m₁)
    {D : Fin 2 → ℝ → ℝ}
    (hD₀ : D 0 (piecewiseGrid5 ⟨27,
      by decide⟩) ≤ evalMissWeight wiredLan lipSyncWeights * (P m₀).toReal)
    (hD₁ : D 1 (piecewiseGrid5 ⟨27,
      by decide⟩) ≤ evalMissWeight wiredLan lipSyncWeights * (P m₁).toReal) :
    coupledObj 2 lipSyncWeights (1 / 20) D (fun _ => piecewiseGrid5 ⟨27, by decide⟩) ≤ 2087 / 2
    ∧ coupledObj 2 lipSyncWeights (1 / 20) D (coupledGridOpt lipSyncWeights
      (1 / 20) piecewiseGrid5 D) ≤ 2087 / 2 := by
  have _ := hD.prob
  obtain ⟨hm₀, hm₁⟩ := wiredLan_lipSync_evalMiss_le hD hsch₀ hsch₁
  exact evalCoupledObj_of_miss_le wiredLan lipSyncWeights ⟨27,
    by decide⟩ (by norm_num) (by norm_num) hm₀ hm₁ hD₀ hD₁
    (by rw [evalMissWeight_lipSync]; norm_num [Optimal.V2.levelPenalty, lipSyncWeights,
    piecewiseGrid5])

private theorem al_ll_s0_dsym {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior asymmetricLan.told (mkRegimeMember asymmetricLan) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember asymmetricLan) (D ω) 0
        (asymmetricLan.told.host s) t q (2051 / 9600 - 4 / 125)} ≤ ENNReal.ofReal (697 / (5 * 10 ^ 8)) := by
  have hne : (0 : Fin 3) ≠ asymmetricLan.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember asymmetricLan).roundTrip 0 (asymmetricLan.told.host s)
      = 9 / 1000 := by fin_cases s <;> rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 191 / (4 * 10 ^ 11), 4477 / 10 ^ 17, 83 / (5 * 10 ^ 18), 509 / (2 * 10 ^ 22),
    47 / (4 * 10 ^ 23), 307 / (25 * 10 ^ 25)]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 1501 / (25 * 10 ^ 5), 1773 / 10 ^ 7, 2619 / (5 * 10 ^ 7), 1549 / 10 ^ 8,
    4583 / 10 ^ 9, 1359 / 10 ^ 9]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 1201 / (2 * 10 ^ 6), 887 / (5 * 10 ^ 6), 5239 / 10 ^ 8, 31 / (2 * 10 ^ 6),
    573 / (125 * 10 ^ 6), 17 / (125 * 10 ^ 5)]
  have hu₁ : ∀ k :
    Fin 7,
    min (asymLan_delaySpecs s).hostTx.load ((asymLan_delaySpecs s).hostTx.longer expNegQuad
    ((k.val : ℝ) * (1359391 / 55584000))) ≤ u₁ k := by
    dsimp only [asymLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 17399 / (2 * 10 ^ 5), 14149 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 4279 / (5 * 10 ^ 5), 10473 / (5 * 10 ^ 5)
    · ml1 epRtHost_valid epRtHost u₁, 11867 / 10 ^ 7, 1483 / (4 * 10 ^ 5)
    · ml1 epRtHost_valid epRtHost u₁, 23467 / 10 ^ 8, 83601 / 10 ^ 8
    · ml1 epRtHost_valid epRtHost u₁, 61131 / 10 ^ 9, 23467 / 10 ^ 8
    · ml1 epRtHost_valid epRtHost u₁, 9769 / (5 * 10 ^ 8), 1571 / (2 * 10 ^ 7)
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (asymLan_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (1359391 / 55584000)) ≤ v₂ k := by
    dsimp only [asymLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 73661 / 10 ^ 5, 76413 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 54259 / 10 ^ 5, 58389 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 1249 / 3125, 44617 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 29441 / 10 ^ 5, 17047 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 2169 / 10000, 13027 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 999 / 6250, 2489 / 12500
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (asymLan_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (1359391 / 55584000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 1361 / 10 ^ 9 :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 asymLan_jitterRates, asymLan_jitterRates s, 1, 900, 5 / 193, 599 / 156250, 3213 / 10 ^ 11
  exact obsDelay6_zeroStorm_le hD hne (asymLan_delaySpecs s) (asymLan_jitterRates s)
    (by fin_cases s <;> rfl) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    (by fin_cases s <;> rfl)
    (h := 1359391 / 55584000) (B_jit := 5 / 193) (q_ep := 1361 / 10 ^ 9) (q_jit :=
      3213 / 10 ^ 11) (θ₀₀ := 900)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [asymLan_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem al_ll_s0_d0 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior asymmetricLan.told (mkRegimeMember asymmetricLan) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember asymmetricLan) (D ω) 0
        (asymmetricLan.told.host s) t q (2051 / 9600)} ≤ ENNReal.ofReal (3141 / 10 ^ 10) := by
  have hne : (0 : Fin 3) ≠ asymmetricLan.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember asymmetricLan).roundTrip 0 (asymmetricLan.told.host s)
      = 9 / 1000 := by fin_cases s <;> rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 1147 / (2 * 10 ^ 13), 287 / (25 * 10 ^ 16), 2007 / 10 ^ 22, 107 / (5 * 10 ^ 23),
    809 / 10 ^ 27, 7481 / 10 ^ 30]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 287 / 625000, 1037 / 10 ^ 7, 469 / (2 * 10 ^ 7), 5307 / 10 ^ 9, 241 / (2 * 10 ^ 8),
    2747 / 10 ^ 10]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 4593 / 10 ^ 7, 519 / (5 * 10 ^ 6), 1173 / (5 * 10 ^ 7), 1327 / (25 * 10 ^ 7),
    603 / (5 * 10 ^ 8), 687 / (25 * 10 ^ 8)]
  have hu₁ : ∀ k :
    Fin 7,
    min (asymLan_delaySpecs s).hostTx.load ((asymLan_delaySpecs s).hostTx.longer expNegQuad
    ((k.val : ℝ) * (12411 / 416000))) ≤ u₁ k := by
    dsimp only [asymLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 12803 / 250000, 23057 / 250000
    · ml1 epRtHost_valid epRtHost u₁, 4279 / 1250000, 47521 / (5 * 10 ^ 6)
    · ml1 epRtHost_valid epRtHost u₁, 19667 / (5 * 10 ^ 7), 2703 / (2 * 10 ^ 6)
    · ml1 epRtHost_valid epRtHost u₁, 2841 / (4 * 10 ^ 7), 423 / 1562500
    · ml1 epRtHost_valid epRtHost u₁, 17603 / 10 ^ 9, 2841 / (4 * 10 ^ 7)
    · ml1 epRtHost_valid epRtHost u₁, 10913 / (2 * 10 ^ 9), 57 / (25 * 10 ^ 5)
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (asymLan_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (12411 / 416000)) ≤ v₂ k := by
    dsimp only [asymLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 8609 / 12500, 9003 / 12500
    · sl1 epWiredLink_valid epWiredLink v₂, 47433 / 10 ^ 5, 83 / 160
    · sl1 epWiredLink_valid epWiredLink v₂, 32669 / 10 ^ 5, 18681 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 22503 / 10 ^ 5, 841 / 3125
    · sl1 epWiredLink_valid epWiredLink v₂, 15507 / 10 ^ 5, 19387 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 1337 / 12500, 13973 / 10 ^ 5
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (asymLan_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (12411 / 416000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 2749 / 10 ^ 10 :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 asymLan_jitterRates, asymLan_jitterRates s, 1, 900, 1 / 39, 20141 / (5 * 10 ^ 6),
    979 / (25 * 10 ^ 9)
  exact obsDelay6_zeroStorm_le hD hne (asymLan_delaySpecs s) (asymLan_jitterRates s)
    (by fin_cases s <;> rfl) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    (by fin_cases s <;> rfl)
    (h := 12411 / 416000) (B_jit := 1 / 39) (q_ep := 2749 / 10 ^ 10) (q_jit :=
      979 / (25 * 10 ^ 9)) (θ₀₀ := 900)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [asymLan_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem al_ll_s0_d1 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior asymmetricLan.told (mkRegimeMember asymmetricLan) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember asymmetricLan) (D ω) 0
        (asymmetricLan.told.host s) t q (2051 / 9600 - 2 / 25)} ≤ ENNReal.ofReal (257 / (2 * 10 ^ 7)) := by
  have hne : (0 : Fin 3) ≠ asymmetricLan.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember asymmetricLan).roundTrip 0 (asymmetricLan.told.host s)
      = 9 / 1000 := by fin_cases s <;> rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 1103 / (125 * 10 ^ 9), 1027 / 10 ^ 14, 1873 / 10 ^ 17, 7029 / 10 ^ 20,
    5459 / 10 ^ 22, 79 / 10 ^ 22]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 8653 / 10 ^ 7, 1841 / (5 * 10 ^ 6), 1567 / 10 ^ 7, 6669 / 10 ^ 8, 71 / (25 * 10 ^ 5),
    121 / 10 ^ 7]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 4327 / (5 * 10 ^ 6), 3683 / 10 ^ 7, 49 / 312500, 667 / 10 ^ 7, 2841 / 10 ^ 8,
    1211 / 10 ^ 8]
  have hu₁ : ∀ k :
    Fin 7,
    min (asymLan_delaySpecs s).hostTx.load ((asymLan_delaySpecs s).hostTx.longer expNegQuad
    ((k.val : ℝ) * (100321 / 5856000))) ≤ u₁ k := by
    dsimp only [asymLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 9019 / 50000, 25401 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 8327 / 250000, 32487 / (5 * 10 ^ 5)
    · ml1 epRtHost_valid epRtHost u₁, 68821 / 10 ^ 7, 17393 / 10 ^ 6
    · ml1 epRtHost_valid epRtHost u₁, 17027 / 10 ^ 7, 25631 / (5 * 10 ^ 6)
    · ml1 epRtHost_valid epRtHost u₁, 50521 / 10 ^ 8, 17027 / 10 ^ 7
    · ml1 epRtHost_valid epRtHost u₁, 3503 / (2 * 10 ^ 7), 63559 / 10 ^ 8
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (asymLan_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (100321 / 5856000)) ≤ v₂ k := by
    dsimp only [asymLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 20181 / 25000, 3313 / 4000
    · sl1 epWiredLink_valid epWiredLink v₂, 65163 / 10 ^ 5, 343 / 500
    · sl1 epWiredLink_valid epWiredLink v₂, 26301 / 50000, 28409 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 21231 / 50000, 47059 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 17139 / 50000, 38977 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 27671 / 10 ^ 5, 32283 / 10 ^ 5
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (asymLan_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (100321 / 5856000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 303 / (25 * 10 ^ 6) :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 asymLan_jitterRates, asymLan_jitterRates s, 1, 900, 4 / 183, 83579 / 10 ^ 7,
    3629 / (5 * 10 ^ 9)
  exact obsDelay6_zeroStorm_le hD hne (asymLan_delaySpecs s) (asymLan_jitterRates s)
    (by fin_cases s <;> rfl) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    (by fin_cases s <;> rfl)
    (h := 100321 / 5856000) (B_jit := 4 / 183) (q_ep := 303 / (25 * 10 ^ 6)) (q_jit :=
      3629 / (5 * 10 ^ 9)) (θ₀₀ := 900)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [asymLan_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem al_ll_s0_d2 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior asymmetricLan.told (mkRegimeMember asymmetricLan) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember asymmetricLan) (D ω) 0
        (asymmetricLan.told.host s) t q (2051 / 9600 - 2 * (2 / 25))} ≤ ENNReal.ofReal (1107 / (2 * 10 ^ 6)) := by
  have hne : (0 : Fin 3) ≠ asymmetricLan.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember asymmetricLan).roundTrip 0 (asymmetricLan.told.host s)
      = 9 / 1000 := by fin_cases s <;> rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 1299 / 10 ^ 9, 253 / (125 * 10 ^ 7), 631 / (2 * 10 ^ 10), 77 / (15625 * 10 ^ 6),
    3871 / (5 * 10 ^ 12), 77 / (625 * 10 ^ 9)]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 1613 / 10 ^ 6, 4 / 3125, 203 / (2 * 10 ^ 5), 1609 / (2 * 10 ^ 6), 319 / (5 * 10 ^ 5),
    253 / (5 * 10 ^ 5)]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 323 / (2 * 10 ^ 5), 1281 / 10 ^ 6, 127 / 125000, 4023 / (5 * 10 ^ 6),
    6381 / 10 ^ 7, 5061 / 10 ^ 7]
  have hu₁ : ∀ k :
    Fin 7,
    min (asymLan_delaySpecs s).hostTx.load ((asymLan_delaySpecs s).hostTx.longer expNegQuad
    ((k.val : ℝ) * (239597 / 51552000))) ≤ u₁ k := by
    dsimp only [asymLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 62829 / 10 ^ 5, 68949 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 19737 / 50000, 47539 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 6201 / 25000, 16389 / 50000
    · ml1 epRtHost_valid epRtHost u₁, 15593 / 10 ^ 5, 22603 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 12271 / 125000, 15593 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 31 / 500, 10767 / 10 ^ 5
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (asymLan_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (239597 / 51552000)) ≤ v₂ k := by
    dsimp only [asymLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 23589 / 25000, 95017 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 89031 / 10 ^ 5, 90281 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 42003 / 50000, 85781 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 15853 / 20000, 40753 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 74791 / 10 ^ 5, 19361 / 25000
    · sl1 epWiredLink_valid epWiredLink v₂, 7057 / 10000, 4599 / 6250
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (asymLan_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (239597 / 51552000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 2531 / (5 * 10 ^ 6) :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 asymLan_jitterRates, asymLan_jitterRates s, 1, 850, 3 / 179, 7313 / 250000,
    1181 / (25 * 10 ^ 6)
  exact obsDelay6_zeroStorm_le hD hne (asymLan_delaySpecs s) (asymLan_jitterRates s)
    (by fin_cases s <;> rfl) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    (by fin_cases s <;> rfl)
    (h := 239597 / 51552000) (B_jit := 3 / 179) (q_ep := 2531 / (5 * 10 ^ 6)) (q_jit :=
      1181 / (25 * 10 ^ 6)) (θ₀₀ := 850)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [asymLan_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem al_ll_s1_dsym {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior asymmetricLan.told (mkRegimeMember asymmetricLan) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember asymmetricLan) (D ω) 0
        (asymmetricLan.told.host s) t q (391 / 1920 - 4 / 125)} ≤ ENNReal.ofReal (87 / (4 * 10 ^ 7)) := by
  have hne : (0 : Fin 3) ≠ asymmetricLan.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember asymmetricLan).roundTrip 0 (asymmetricLan.told.host s)
      = 9 / 1000 := by fin_cases s <;> rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 8369 / 10 ^ 13, 77 / (625 * 10 ^ 12), 1171 / (2 * 10 ^ 19), 51 / (5 * 10 ^ 20),
    79 / (15625 * 10 ^ 19), 2761 / (5 * 10 ^ 26)]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 6443 / 10 ^ 7, 1021 / (5 * 10 ^ 6), 809 / (125 * 10 ^ 5), 2053 / 10 ^ 8,
    1303 / (2 * 10 ^ 8), 259 / (125 * 10 ^ 6)]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 1611 / (25 * 10 ^ 5), 2043 / 10 ^ 7, 6473 / 10 ^ 8, 1027 / (5 * 10 ^ 7),
    1629 / (25 * 10 ^ 7), 2073 / 10 ^ 9]
  have hu₁ : ∀ k :
    Fin 7,
    min (asymLan_delaySpecs s).hostTx.load ((asymLan_delaySpecs s).hostTx.longer expNegQuad
    ((k.val : ℝ) * (272087 / 11808000))) ≤ u₁ k := by
    dsimp only [asymLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 1001 / 10000, 15839 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 11023 / 10 ^ 6, 25951 / 10 ^ 6
    · ml1 epRtHost_valid epRtHost u₁, 8133 / (5 * 10 ^ 6), 49211 / 10 ^ 7
    · ml1 epRtHost_valid epRtHost u₁, 33211 / 10 ^ 8, 5777 / (5 * 10 ^ 6)
    · ml1 epRtHost_valid epRtHost u₁, 8807 / 10 ^ 8, 33211 / 10 ^ 8
    · ml1 epRtHost_valid epRtHost u₁, 14229 / (5 * 10 ^ 8), 2821 / (25 * 10 ^ 6)
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (asymLan_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (272087 / 11808000)) ≤ v₂ k := by
    dsimp only [asymLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 37487 / 50000, 77611 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 56211 / 10 ^ 5, 30117 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 1317 / 3125, 11687 / 25000
    · sl1 epWiredLink_valid epWiredLink v₂, 15799 / 50000, 18141 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 5923 / 25000, 176 / 625
    · sl1 epWiredLink_valid epWiredLink v₂, 17769 / 10 ^ 5, 10929 / 50000
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (asymLan_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (272087 / 11808000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 1037 / (5 * 10 ^ 8) :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 asymLan_jitterRates, asymLan_jitterRates s, 1, 900, 1 / 41, 51011 / 10 ^ 7,
    1007 / 10 ^ 10
  exact obsDelay6_zeroStorm_le hD hne (asymLan_delaySpecs s) (asymLan_jitterRates s)
    (by fin_cases s <;> rfl) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    (by fin_cases s <;> rfl)
    (h := 272087 / 11808000) (B_jit := 1 / 41) (q_ep := 1037 / (5 * 10 ^ 8)) (q_jit :=
      1007 / 10 ^ 10) (θ₀₀ := 900)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [asymLan_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem al_ll_s1_d0 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior asymmetricLan.told (mkRegimeMember asymmetricLan) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember asymmetricLan) (D ω) 0
        (asymmetricLan.told.host s) t q (391 / 1920)} ≤ ENNReal.ofReal (1311 / (25 * 10 ^ 8)) := by
  have hne : (0 : Fin 3) ≠ asymmetricLan.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember asymmetricLan).roundTrip 0 (asymmetricLan.told.host s)
      = 9 / 1000 := by fin_cases s <;> rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 1017 / 10 ^ 13, 3009 / 10 ^ 18, 6279 / 10 ^ 22, 3637 / (5 * 10 ^ 24),
    1439 / (5 * 10 ^ 26), 171 / (625 * 10 ^ 25)]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 2469 / (5 * 10 ^ 6), 3 / 25000, 729 / (25 * 10 ^ 6), 3547 / (5 * 10 ^ 8),
    173 / 10 ^ 8, 847 / (2 * 10 ^ 9)]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 4939 / 10 ^ 7, 1201 / 10 ^ 7, 2917 / 10 ^ 8, 1419 / (2 * 10 ^ 8), 1731 / 10 ^ 9,
    1059 / (25 * 10 ^ 8)]
  have hu₁ : ∀ k :
    Fin 7,
    min (asymLan_delaySpecs s).hostTx.load ((asymLan_delaySpecs s).hostTx.longer expNegQuad
    ((k.val : ℝ) * (335063 / 11808000))) ≤ u₁ k := by
    dsimp only [asymLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 11817 / (2 * 10 ^ 5), 2589 / 25000
    · ml1 epRtHost_valid epRtHost u₁, 10891 / (25 * 10 ^ 5), 11727 / 10 ^ 6
    · ml1 epRtHost_valid epRtHost u₁, 26161 / (5 * 10 ^ 7), 1099 / 625000
    · ml1 epRtHost_valid epRtHost u₁, 48229 / (5 * 10 ^ 8), 9051 / (25 * 10 ^ 6)
    · ml1 epRtHost_valid epRtHost u₁, 24177 / 10 ^ 9, 48229 / (5 * 10 ^ 8)
    · ml1 epRtHost_valid epRtHost u₁, 15093 / (2 * 10 ^ 9), 31259 / 10 ^ 9
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (asymLan_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (335063 / 11808000)) ≤ v₂ k := by
    dsimp only [asymLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 70139 / 10 ^ 5, 73189 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 9839 / 20000, 26783 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 6901 / 20000, 9801 / 25000
    · sl1 epWiredLink_valid epWiredLink v₂, 6051 / 25000, 14347 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 16983 / 10 ^ 5, 4201 / 20000
    · sl1 epWiredLink_valid epWiredLink v₂, 477 / 4000, 15381 / 10 ^ 5
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (asymLan_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (335063 / 11808000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 4237 / 10 ^ 10 :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 asymLan_jitterRates, asymLan_jitterRates s, 1, 900, 1 / 41, 51011 / 10 ^ 7,
    1007 / 10 ^ 10
  exact obsDelay6_zeroStorm_le hD hne (asymLan_delaySpecs s) (asymLan_jitterRates s)
    (by fin_cases s <;> rfl) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    (by fin_cases s <;> rfl)
    (h := 335063 / 11808000) (B_jit := 1 / 41) (q_ep := 4237 / 10 ^ 10) (q_jit :=
      1007 / 10 ^ 10) (θ₀₀ := 900)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [asymLan_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem al_ll_s1_d1 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior asymmetricLan.told (mkRegimeMember asymmetricLan) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember asymmetricLan) (D ω) 0
        (asymmetricLan.told.host s) t q (391 / 1920 - 2 / 25)} ≤ ENNReal.ofReal (1063 / (5 * 10 ^ 7)) := by
  have hne : (0 : Fin 3) ≠ asymmetricLan.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember asymmetricLan).roundTrip 0 (asymmetricLan.told.host s)
      = 9 / 1000 := by fin_cases s <;> rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 191 / (125 * 10 ^ 8), 119 / (4 * 10 ^ 12), 4017 / (5 * 10 ^ 16), 3881 / 10 ^ 19,
    3529 / 10 ^ 21, 1413 / (25 * 10 ^ 21)]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 4633 / (5 * 10 ^ 6), 2111 / (5 * 10 ^ 6), 481 / (25 * 10 ^ 5), 877 / 10 ^ 7,
    3999 / 10 ^ 8, 57 / 3125000]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 9267 / 10 ^ 7, 4223 / 10 ^ 7, 77 / (4 * 10 ^ 5), 8771 / 10 ^ 8, 1 / 25000,
    73 / (4 * 10 ^ 6)]
  have hu₁ : ∀ k :
    Fin 7,
    min (asymLan_delaySpecs s).hostTx.load ((asymLan_delaySpecs s).hostTx.longer expNegQuad
    ((k.val : ℝ) * (903097 / 57312000))) ≤ u₁ k := by
    dsimp only [asymLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 2069 / 10000, 567 / 2000
    · ml1 epRtHost_valid epRtHost u₁, 21731 / (5 * 10 ^ 5), 80723 / 10 ^ 6
    · ml1 epRtHost_valid epRtHost u₁, 49527 / (5 * 10 ^ 6), 23711 / 10 ^ 6
    · ml1 epRtHost_valid epRtHost u₁, 5221 / (2 * 10 ^ 6), 74907 / 10 ^ 7
    · ml1 epRtHost_valid epRtHost u₁, 80573 / 10 ^ 8, 5221 / (2 * 10 ^ 6)
    · ml1 epRtHost_valid epRtHost u₁, 28651 / 10 ^ 8, 10071 / 10 ^ 7
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (asymLan_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (903097 / 57312000)) ≤ v₂ k := by
    dsimp only [asymLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 41061 / 50000, 42043 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 843 / 1250, 14141 / 20000
    · sl1 epWiredLink_valid epWiredLink v₂, 55383 / 10 ^ 5, 59453 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 45481 / 10 ^ 5, 49991 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 747 / 2000, 10509 / 25000
    · sl1 epWiredLink_valid epWiredLink v₂, 15337 / 50000, 17673 / 50000
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (asymLan_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (903097 / 57312000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 913 / (5 * 10 ^ 7) :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 asymLan_jitterRates, asymLan_jitterRates s, 1, 900, 4 / 199, 2383 / (2 * 10 ^ 5),
    1499 / (5 * 10 ^ 8)
  exact obsDelay6_zeroStorm_le hD hne (asymLan_delaySpecs s) (asymLan_jitterRates s)
    (by fin_cases s <;> rfl) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    (by fin_cases s <;> rfl)
    (h := 903097 / 57312000) (B_jit := 4 / 199) (q_ep := 913 / (5 * 10 ^ 7)) (q_jit :=
      1499 / (5 * 10 ^ 8)) (θ₀₀ := 900)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [asymLan_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem al_ll_s1_d2 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior asymmetricLan.told (mkRegimeMember asymmetricLan) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember asymmetricLan) (D ω) 0
        (asymmetricLan.told.host s) t q (391 / 1920 - 2 * (2 / 25))} ≤ ENNReal.ofReal (63 / 62500) := by
  have hne : (0 : Fin 3) ≠ asymmetricLan.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember asymmetricLan).roundTrip 0 (asymmetricLan.told.host s)
      = 9 / 1000 := by fin_cases s <;> rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 1103 / (5 * 10 ^ 8), 2919 / (5 * 10 ^ 9), 309 / (2 * 10 ^ 9), 4091 / 10 ^ 11,
    271 / (25 * 10 ^ 9), 2877 / 10 ^ 12]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 431 / 250000, 73 / 50000, 1237 / 10 ^ 6, 131 / 125000, 4439 / (5 * 10 ^ 6),
    7521 / 10 ^ 7]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 1727 / 10 ^ 6, 1461 / 10 ^ 6, 619 / (5 * 10 ^ 5), 1049 / 10 ^ 6, 8879 / 10 ^ 7,
    3761 / (5 * 10 ^ 6)]
  have hu₁ : ∀ k :
    Fin 7,
    min (asymLan_delaySpecs s).hostTx.load ((asymLan_delaySpecs s).hostTx.longer expNegQuad
    ((k.val : ℝ) * (16271 / 4896000))) ≤ u₁ k := by
    dsimp only [asymLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 2869 / 4000, 15331 / 20000
    · ml1 epRtHost_valid epRtHost u₁, 10289 / 20000, 58759 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 36899 / 10 ^ 5, 22521 / 50000
    · ml1 epRtHost_valid epRtHost u₁, 6617 / 25000, 34527 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 18989 / 10 ^ 5, 6617 / 25000
    · ml1 epRtHost_valid epRtHost u₁, 1363 / 10000, 20293 / 10 ^ 5
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (asymLan_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (16271 / 4896000)) ≤ v₂ k := by
    dsimp only [asymLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 95931 / 10 ^ 5, 96411 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 23007 / 25000, 1859 / 2000
    · sl1 epWiredLink_valid epWiredLink v₂, 88283 / 10 ^ 5, 44807 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 84691 / 10 ^ 5, 86397 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 16249 / 20000, 16659 / 20000
    · sl1 epWiredLink_valid epWiredLink v₂, 77939 / 10 ^ 5, 16061 / 20000
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (asymLan_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (16271 / 4896000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 7523 / 10 ^ 7 :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 asymLan_jitterRates, asymLan_jitterRates s, 1, 850, 1 / 68, 44599 / 10 ^ 6, 2553 / 10 ^ 7
  exact obsDelay6_zeroStorm_le hD hne (asymLan_delaySpecs s) (asymLan_jitterRates s)
    (by fin_cases s <;> rfl) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    (by fin_cases s <;> rfl)
    (h := 16271 / 4896000) (B_jit := 1 / 68) (q_ep := 7523 / 10 ^ 7) (q_jit :=
      2553 / 10 ^ 7) (θ₀₀ := 850)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [asymLan_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private abbrev al_ll_uR : Fin 5 → ℝ := ![
    1 / 120000, 2809 / 10 ^ 12, 579 / (5 * 10 ^ 14), 103 / 10 ^ 17, 2519 / 10 ^ 21]
private abbrev al_ll_vR : Fin 5 → ℝ := ![
    1 / 500, 7499 / 10 ^ 7, 1383 / (5 * 10 ^ 6), 51 / (5 * 10 ^ 5), 941 / (25 * 10 ^ 6)]
private abbrev al_ll_rR : Fin 5 → ℝ := ![2009 / 10 ^ 6, 3 / 4000, 2767 / 10 ^ 7, 1021 / 10 ^ 7, 753 / (2 * 10 ^ 7)]
private abbrev al_ll_fo1 : Fin 5 → ℝ := ![
    3673 / 10 ^ 10, 9973 / 10 ^ 10, 271 / 10 ^ 8, 3681 / (5 * 10 ^ 8), 1 / 50000]
private abbrev al_ll_fo2 : Fin 5 → ℝ := ![
    7167 / 10 ^ 12, 937 / (5 * 10 ^ 10), 2507 / (5 * 10 ^ 10), 271 / (2 * 10 ^ 9), 3673 / 10 ^ 10]
private abbrev al_ll_fo12 : Fin 5 → ℝ := ![
    6781 / 10 ^ 12, 919 / (5 * 10 ^ 10), 997 / (2 * 10 ^ 10), 677 / (5 * 10 ^ 9), 3673 / 10 ^ 10]

private theorem al_ll_prep :
    (∀ k : Fin 5, min epRtHost.load (epRtHost.longer expNegQuad ((k.val :
    ℝ) * ((2 / 25) / 4))) ≤ al_ll_uR k) ∧ (∀ k : Fin 5, scaledLonger 1 epWiredLink expNegQuad ((k.val :
    ℝ) * ((2 / 25) / 4)) ≤ al_ll_vR k) ∧ (∀ k : Fin 5, abelConvAt al_ll_uR al_ll_vR k ≤ al_ll_rR k) ∧ (∀ k : Fin 5, epTwiceCramer epWiredOut expNegQuad (max 0 (2 / 25 - (k.val :
    ℝ) * ((2 / 25) / 4))) ≤ al_ll_fo1 k) ∧ (∀ k : Fin 5, epTwiceCramer epWiredOut expNegQuad (max 0 (2 * (2 / 25) - (k.val :
    ℝ) * ((2 / 25) / 4))) ≤ al_ll_fo2 k) ∧ (∀ k : Fin 5, epThreeCramer epWiredOut expNegQuad (max 0 (2 / 25 - (k.val :
    ℝ) * ((2 / 25) / 4))) (max 0 (2 / 25 - (k.val :
    ℝ) * ((2 / 25) / 4))) (max 0 (2 * (2 / 25) - (k.val : ℝ) * ((2 / 25) / 4))) ≤ al_ll_fo12 k) := by
  let uR : Fin 5 → ℝ := al_ll_uR
  let vR : Fin 5 → ℝ := al_ll_vR
  let rR : Fin 5 → ℝ := al_ll_rR
  have huR : ∀ k : Fin 5, min epRtHost.load (epRtHost.longer expNegQuad ((k.val :
    ℝ) * ((2 / 25) / 4))) ≤ uR k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost uR
    · ml1 epRtHost_valid epRtHost uR, 13549 / 10 ^ 5, 4039 / 20000
    · ml1 epRtHost_valid epRtHost uR, 19303 / 10 ^ 6, 2073 / 50000
    · ml1 epRtHost_valid epRtHost uR, 16659 / (5 * 10 ^ 6), 92817 / 10 ^ 7
    · ml1 epRtHost_valid epRtHost uR, 3703 / (5 * 10 ^ 6), 967 / (4 * 10 ^ 5)
  have hvR : ∀ k : Fin 5, scaledLonger 1 epWiredLink expNegQuad ((k.val :
    ℝ) * ((2 / 25) / 4)) ≤ vR k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink vR
    · sl1 epWiredLink_valid epWiredLink vR, 77881 / 10 ^ 5, 20063 / 25000
    · sl1 epWiredLink_valid epWiredLink vR, 30327 / 50000, 16101 / 25000
    · sl1 epWiredLink_valid epWiredLink vR, 47237 / 10 ^ 5, 25843 / 50000
    · sl1 epWiredLink_valid epWiredLink vR, 36789 / 10 ^ 5, 41479 / 10 ^ 5
  have hstepR : ∀ k : Fin 5, abelConvAt uR vR k ≤ rR k := by abel5 uR vR rR
  mkB0 hoB_0 ho2_0 epWiredOut, 0, 1 / 50000, 1 / 50000
  mkB1 hoB_1 ho2_1 epWiredOut_valid epWiredOut, 1 / 50, 73613 / 10 ^ 10, 73617 / 10 ^ 10,
    18399 / (25 * 10 ^ 8), 1, 4991 / 6250, 77881 / 10 ^ 5, 19963 / 25000
  mkB1 hoB_2 ho2_2 epWiredOut_valid epWiredOut, 1 / 25, 2709 / 10 ^ 9, 13547 / (5 * 10 ^ 9),
    6769 / (25 * 10 ^ 8), 1, 63769 / 10 ^ 5, 30327 / 50000, 63763 / 10 ^ 5
  mkB1 hoB_3 ho2_3 epWiredOut_valid epWiredOut, 3 / 50, 99681 / 10 ^ 11, 99721 / 10 ^ 11,
    24901 / (25 * 10 ^ 9), 99999 / 10 ^ 5, 50923 / 10 ^ 5, 47237 / 10 ^ 5, 12729 / 25000
  mkB1 hoB_4 ho2_4 epWiredOut_valid epWiredOut, 2 / 25, 3669 / 10 ^ 10, 3673 / 10 ^ 10,
    36647 / 10 ^ 11, 99999 / 10 ^ 5, 8133 / 20000, 36789 / 10 ^ 5, 20329 / 50000
  mkB1 hoB_5 ho2_5 epWiredOut_valid epWiredOut, 1 / 10, 6753 / (5 * 10 ^ 10), 6773 / (5 * 10 ^ 10),
    3371 / (25 * 10 ^ 9), 49999 / 50000, 16237 / 50000, 7163 / 25000, 32467 / 10 ^ 5
  mkB1 hoB_6 ho2_6 epWiredOut_valid epWiredOut, 3 / 25, 24867 / (5 * 10 ^ 11),
    25067 / (5 * 10 ^ 11), 49629 / 10 ^ 12, 49999 / 50000, 12967 / 50000, 22317 / 10 ^ 5,
    25927 / 10 ^ 5
  mkB1 hoB_7 ho2_7 epWiredOut_valid epWiredOut, 7 / 50, 4583 / (25 * 10 ^ 10),
    4683 / (25 * 10 ^ 10), 9141 / (5 * 10 ^ 11), 99997 / 10 ^ 5, 20713 / 10 ^ 5, 8693 / 50000,
    10353 / 50000
  mkB1 hoB_8 ho2_8 epWiredOut_valid epWiredOut, 4 / 25, 33831 / (5 * 10 ^ 12),
    35831 / (5 * 10 ^ 12), 6743 / 10 ^ 12, 99997 / 10 ^ 5, 8273 / 50000, 13549 / 10 ^ 5, 827 / 5000
  let fo1 : Fin 5 → ℝ := al_ll_fo1
  let fo2 : Fin 5 → ℝ := al_ll_fo2
  let fo12 : Fin 5 → ℝ := al_ll_fo12
  have hfo1_ge : ∀ k : Fin 5, epTwiceCramer epWiredOut expNegQuad (max 0 (2 / 25 - (k.val :
    ℝ) * ((2 / 25) / 4))) ≤ fo1 k := by
    lk5_all fo1 ho2_4 ho2_3 ho2_2 ho2_1 ho2_0
  have hfo2_ge : ∀ k : Fin 5, epTwiceCramer epWiredOut expNegQuad (max 0 (2 * (2 / 25) - (k.val :
    ℝ) * ((2 / 25) / 4))) ≤ fo2 k := by
    lk5_all fo2 ho2_8 ho2_7 ho2_6 ho2_5 ho2_4
  have hfo12_ge : ∀ k : Fin 5, epThreeCramer epWiredOut expNegQuad (max 0 (2 / 25 - (k.val :
    ℝ) * ((2 / 25) / 4))) (max 0 (2 / 25 - (k.val :
    ℝ) * ((2 / 25) / 4))) (max 0 (2 * (2 / 25) - (k.val : ℝ) * ((2 / 25) / 4))) ≤ fo12 k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · ep3_fin5 epWiredOut_valid epWiredOut fo12 ho2_8 hoB_8 hoB_4
    · ep3_fin5 epWiredOut_valid epWiredOut fo12 ho2_7 hoB_7 hoB_3
    · ep3_fin5 epWiredOut_valid epWiredOut fo12 ho2_6 hoB_6 hoB_2
    · ep3_fin5 epWiredOut_valid epWiredOut fo12 ho2_5 hoB_5 hoB_1
    · ep3_fin5 epWiredOut_valid epWiredOut fo12 ho2_4 hoB_4 hoB_0
  exact ⟨huR, hvR, hstepR, hfo1_ge, hfo2_ge, hfo12_ge⟩

private theorem al_ll_spk0_miss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior asymmetricLan.told (mkRegimeMember asymmetricLan) P D)
    {ι₀ : Type*} {st₀ : ι₀ → Time} {sq₀ : ι₀ → ℕ} {sym₀ : Fin (4 + 2) → ι₀}
    {ℓ₀ : Fin (4 + 2)} {att₀ : ℕ → ι₀} {tCap₀ : Time} {m₀ : Set Ω}
    (hsch₀ :
      EvalLinkSchedule asymmetricLan 0 (piecewiseGrid5 ⟨41,
      by decide⟩) 3 (2 / 25) st₀ sq₀ sym₀ ℓ₀ att₀ tCap₀ D m₀) :
    P m₀ ≤ ENNReal.ofReal (409 / (125 * 10 ^ 7)) := by
  let uR := al_ll_uR; let vR := al_ll_vR; let rR := al_ll_rR
  let fo1 := al_ll_fo1; let fo2 := al_ll_fo2; let fo12 := al_ll_fo12
  obtain ⟨huR, hvR, hstepR, hfo1_ge, hfo2_ge, hfo12_ge⟩ := al_ll_prep
  exact
  evalK3_zeroBurst_miss_le hD (asymLan_delaySpecs 0) (asymLan_linkEpisodes 0)
    (by norm_num [asymLan_linkEpisodes, epWiredOut, TwoPhaseEpisodes.load,
      TwoPhaseEpisodes.mean]) (by rfl) hsch₀ (Dnet := 2051 / 9600)
    (by rw [evalSpeakerOverhead_zero]; norm_num [piecewiseGrid5]) (by norm_num)
    (hDsym := (fun j' => al_ll_s0_dsym hD 0 _ _)) (hD0 := (al_ll_s0_d0 hD 0 _ _))
    (hD1 := (al_ll_s0_d1 hD 0 _ _)) (hD2 := (al_ll_s0_d2 hD 0 _ _))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (uR := uR) (vR := vR) (rR := rR) (fo1 := fo1) (fo2 := fo2) (fo12 := fo12)
    (by fin5_p uR) (by fin5_p vR) (by fin5_p vR) (by fin5_a vR) (by fin5_p rR) huR hvR hstepR
    (by norm_num [fo1]) (by fin5_m fo1) (by norm_num [fo1, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]) hfo1_ge
    (by norm_num [fo2]) (by fin5_m fo2) (by norm_num [fo2, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]) hfo2_ge
    (by norm_num [fo12]) (by fin5_m fo12) (by norm_num [fo12, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]) hfo12_ge
    (pL01 := 149 / (4 * 10 ^ 8)) (pL02 := 8001 / 10 ^ 12) (pL012 := 33 / 3906250000)
    (pL01D2 := 2039 / (5 * 10 ^ 11)) (pL02D1 := 257 / 10 ^ 12) (pL12D0 := 3141 / (5 * 10 ^ 14))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (abelRelBound_fin5_le (by norm_num [rR, fo1, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo2, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo12, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo1, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo2, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo1, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (by norm_num [fecArqK3MissBound, pairSelect, asymmetricLan, RegimeLayout.link, RegimeLayout.told,
      mkRegimeTold, wiredLink, asymLink, asymLan_linkEpisodes, epWiredOut, epZero, epZero,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean])

private theorem al_ll_spk1_miss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior asymmetricLan.told (mkRegimeMember asymmetricLan) P D)
    {ι₁ : Type*} {st₁ : ι₁ → Time} {sq₁ : ι₁ → ℕ} {sym₁ : Fin (4 + 2) → ι₁}
    {ℓ₁ : Fin (4 + 2)} {att₁ : ℕ → ι₁} {tCap₁ : Time} {m₁ : Set Ω}
    (hsch₁ :
      EvalLinkSchedule asymmetricLan 1 (piecewiseGrid5 ⟨41,
      by decide⟩) 3 (2 / 25) st₁ sq₁ sym₁ ℓ₁ att₁ tCap₁ D m₁) :
    P m₁ ≤ ENNReal.ofReal (5387 / 10 ^ 10) := by
  let uR := al_ll_uR; let vR := al_ll_vR; let rR := al_ll_rR
  let fo1 := al_ll_fo1; let fo2 := al_ll_fo2; let fo12 := al_ll_fo12
  obtain ⟨huR, hvR, hstepR, hfo1_ge, hfo2_ge, hfo12_ge⟩ := al_ll_prep
  exact
  evalK3_zeroBurst_miss_le hD (asymLan_delaySpecs 1) (asymLan_linkEpisodes 1)
    (by norm_num [asymLan_linkEpisodes, epWiredOut, TwoPhaseEpisodes.load,
      TwoPhaseEpisodes.mean]) (by rfl) hsch₁ (Dnet := 391 / 1920)
    (by rw [evalSpeakerOverhead_one]; norm_num [piecewiseGrid5]) (by norm_num)
    (hDsym := (fun j' => al_ll_s1_dsym hD 1 _ _)) (hD0 := (al_ll_s1_d0 hD 1 _ _))
    (hD1 := (al_ll_s1_d1 hD 1 _ _)) (hD2 := (al_ll_s1_d2 hD 1 _ _))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (uR := uR) (vR := vR) (rR := rR) (fo1 := fo1) (fo2 := fo2) (fo12 := fo12)
    (by fin5_p uR) (by fin5_p vR) (by fin5_p vR) (by fin5_a vR) (by fin5_p rR) huR hvR hstepR
    (by norm_num [fo1]) (by fin5_m fo1) (by norm_num [fo1, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]) hfo1_ge
    (by norm_num [fo2]) (by fin5_m fo2) (by norm_num [fo2, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]) hfo2_ge
    (by norm_num [fo12]) (by fin5_m fo12) (by norm_num [fo12, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]) hfo12_ge
    (pL01 := 149 / (4 * 10 ^ 8)) (pL02 := 8001 / 10 ^ 12) (pL012 := 33 / 3906250000)
    (pL01D2 := 1217 / (25 * 10 ^ 10)) (pL02D1 := 1063 / (25 * 10 ^ 11)) (pL12D0 := 1049 / 10 ^ 14)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (abelRelBound_fin5_le (by norm_num [rR, fo1, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo2, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo12, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo1, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo2, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo1, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (by norm_num [fecArqK3MissBound, pairSelect, asymmetricLan, RegimeLayout.link, RegimeLayout.told,
      mkRegimeTold, wiredLink, asymLink, asymLan_linkEpisodes, epWiredOut, epZero, epZero,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean])

private theorem al_ll_pair_miss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior asymmetricLan.told (mkRegimeMember asymmetricLan) P D)
    {ι₀ ι₁ : Type*} {st₀ : ι₀ → Time} {sq₀ : ι₀ → ℕ} {sym₀ : Fin (4 + 2) → ι₀}
    {ℓ₀ : Fin (4 + 2)} {att₀ : ℕ → ι₀} {tCap₀ : Time} {m₀ : Set Ω}
    {st₁ : ι₁ → Time} {sq₁ : ι₁ → ℕ} {sym₁ : Fin (4 + 2) → ι₁}
    {ℓ₁ : Fin (4 + 2)} {att₁ : ℕ → ι₁} {tCap₁ : Time} {m₁ : Set Ω}
    (hsch₀ :
      EvalLinkSchedule asymmetricLan 0 (piecewiseGrid5 ⟨41,
      by decide⟩) 3 (2 / 25) st₀ sq₀ sym₀ ℓ₀ att₀ tCap₀ D m₀)
    (hsch₁ :
      EvalLinkSchedule asymmetricLan 1 (piecewiseGrid5 ⟨41,
      by decide⟩) 3 (2 / 25) st₁ sq₁ sym₁ ℓ₁ att₁ tCap₁ D m₁) :
    P m₀ ≤ ENNReal.ofReal (409 / (125 * 10 ^ 7)) ∧ P m₁ ≤ ENNReal.ofReal (5387 / 10 ^ 10) := by
  exact ⟨al_ll_spk0_miss_le hD hsch₀, al_ll_spk1_miss_le hD hsch₁⟩

/-- Certified `(4 + 2, 4)` MDS-FEC + `K = 3` ARQ per-speaker miss bounds for `asymmetricLan`
under `lowLatencyWeights` at `piecewiseGrid5 ⟨41, _⟩ = 9 / 40` (`δ = 2 / 25`). -/
theorem asymmetricLan_lowLatency_evalMiss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior asymmetricLan.told (mkRegimeMember asymmetricLan) P D)
    {ι₀ ι₁ : Type*} {st₀ : ι₀ → Time} {sq₀ : ι₀ → ℕ} {sym₀ : Fin (4 + 2) → ι₀}
    {ℓ₀ : Fin (4 + 2)} {att₀ : ℕ → ι₀} {tCap₀ : Time} {m₀ : Set Ω}
    {st₁ : ι₁ → Time} {sq₁ : ι₁ → ℕ} {sym₁ : Fin (4 + 2) → ι₁}
    {ℓ₁ : Fin (4 + 2)} {att₁ : ℕ → ι₁} {tCap₁ : Time} {m₁ : Set Ω}
    (hsch₀ :
      EvalLinkSchedule asymmetricLan 0 (piecewiseGrid5 ⟨41,
      by decide⟩) 3 (2 / 25) st₀ sq₀ sym₀ ℓ₀ att₀ tCap₀ D m₀)
    (hsch₁ :
      EvalLinkSchedule asymmetricLan 1 (piecewiseGrid5 ⟨41,
      by decide⟩) 3 (2 / 25) st₁ sq₁ sym₁ ℓ₁ att₁ tCap₁ D m₁) :
    P m₀ ≤ ENNReal.ofReal (409 / (125 * 10 ^ 7)) ∧ P m₁ ≤ ENNReal.ofReal (5387 / 10 ^ 10) :=
  al_ll_pair_miss_le hD hsch₀ hsch₁

/-- Certified `coupledObj` upper bound for `asymmetricLan` under `lowLatencyWeights` on
`piecewiseGrid5`
at `j = 41` (`L = 9 / 40`, `J ≤ 28679 / 100`), for constant-level and `coupledGridOpt`. -/
theorem asymmetricLan_lowLatency_evalCoupledObj_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Dw : Ω → Draw (Fin 3) 2} (hD : Prior asymmetricLan.told (mkRegimeMember asymmetricLan) P Dw)
    {ι₀ ι₁ : Type*} {st₀ : ι₀ → Time} {sq₀ : ι₀ → ℕ} {sym₀ : Fin (4 + 2) → ι₀}
    {ℓ₀ : Fin (4 + 2)} {att₀ : ℕ → ι₀} {tCap₀ : Time} {m₀ : Set Ω}
    {st₁ : ι₁ → Time} {sq₁ : ι₁ → ℕ} {sym₁ : Fin (4 + 2) → ι₁}
    {ℓ₁ : Fin (4 + 2)} {att₁ : ℕ → ι₁} {tCap₁ : Time} {m₁ : Set Ω}
    (hsch₀ :
      EvalLinkSchedule asymmetricLan 0 (piecewiseGrid5 ⟨41,
      by decide⟩) 3 (2 / 25) st₀ sq₀ sym₀ ℓ₀ att₀ tCap₀ Dw m₀)
    (hsch₁ :
      EvalLinkSchedule asymmetricLan 1 (piecewiseGrid5 ⟨41,
      by decide⟩) 3 (2 / 25) st₁ sq₁ sym₁ ℓ₁ att₁ tCap₁ Dw m₁)
    {D : Fin 2 → ℝ → ℝ}
    (hD₀ : D 0 (piecewiseGrid5 ⟨41,
      by decide⟩) ≤ evalMissWeight asymmetricLan lowLatencyWeights * (P m₀).toReal)
    (hD₁ : D 1 (piecewiseGrid5 ⟨41,
      by decide⟩) ≤ evalMissWeight asymmetricLan lowLatencyWeights * (P m₁).toReal) :
    coupledObj 2 lowLatencyWeights (1 / 20) D (fun _ => piecewiseGrid5 ⟨41,
      by decide⟩) ≤ 28679 / 100
    ∧ coupledObj 2 lowLatencyWeights (1 / 20) D (coupledGridOpt lowLatencyWeights
      (1 / 20) piecewiseGrid5 D) ≤ 28679 / 100 := by
  have _ := hD.prob
  obtain ⟨hm₀, hm₁⟩ := asymmetricLan_lowLatency_evalMiss_le hD hsch₀ hsch₁
  exact evalCoupledObj_of_miss_le asymmetricLan lowLatencyWeights ⟨41,
    by decide⟩ (by norm_num) (by norm_num) hm₀ hm₁ hD₀ hD₁
    (by rw [evalMissWeight_lowLatency]; norm_num [Optimal.V2.levelPenalty, lowLatencyWeights,
    piecewiseGrid5])

private theorem al_ls_s0_dsym {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior asymmetricLan.told (mkRegimeMember asymmetricLan) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember asymmetricLan) (D ω) 0
        (asymmetricLan.told.host s) t q (1379 / 9600 - 4 / 125)} ≤ ENNReal.ofReal (1801 / (5 * 10 ^ 7)) := by
  have hne : (0 : Fin 3) ≠ asymmetricLan.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember asymmetricLan).roundTrip 0 (asymmetricLan.told.host s)
      = 9 / 1000 := by fin_cases s <;> rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 3493 / 10 ^ 11, 301 / (2 * 10 ^ 12), 3887 / (5 * 10 ^ 15), 1179 / (2 * 10 ^ 17),
    1801 / (25 * 10 ^ 18), 351 / (25 * 10 ^ 19)]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 257 / 250000, 519 / 10 ^ 6, 1311 / (5 * 10 ^ 6), 53 / (4 * 10 ^ 5),
    1339 / (2 * 10 ^ 7), 677 / (2 * 10 ^ 7)]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 1029 / 10 ^ 6, 5191 / 10 ^ 7, 2623 / 10 ^ 7, 663 / (5 * 10 ^ 6),
    837 / (125 * 10 ^ 5), 1693 / (5 * 10 ^ 7)]
  have hu₁ : ∀ k :
    Fin 7,
    min (asymLan_delaySpecs s).hostTx.load ((asymLan_delaySpecs s).hostTx.longer expNegQuad
    ((k.val : ℝ) * (51251 / 3744000))) ≤ u₁ k := by
    dsimp only [asymLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 12721 / 50000, 8363 / 25000
    · ml1 epRtHost_valid epRtHost u₁, 32591 / (5 * 10 ^ 5), 11211 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 273 / 15625, 38167 / 10 ^ 6
    · ml1 epRtHost_valid epRtHost u₁, 10309 / (2 * 10 ^ 6), 6783 / (5 * 10 ^ 5)
    · ml1 epRtHost_valid epRtHost u₁, 4283 / (25 * 10 ^ 5), 10309 / (2 * 10 ^ 6)
    · ml1 epRtHost_valid epRtHost u₁, 63981 / 10 ^ 8, 21149 / 10 ^ 7
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (asymLan_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (51251 / 3744000)) ≤ v₂ k := by
    dsimp only [asymLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 84273 / 10 ^ 5, 43011 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 3551 / 5000, 73997 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 1197 / 2000, 63653 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 25219 / 50000, 10951 / 20000
    · sl1 epWiredLink_valid epWiredLink v₂, 8501 / 20000, 47101 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 35821 / 10 ^ 5, 40517 / 10 ^ 5
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (asymLan_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (51251 / 3744000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 3387 / 10 ^ 8 :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 asymLan_jitterRates, asymLan_jitterRates s, 1, 900, 4 / 195, 2191 / (2 * 10 ^ 5),
    2143 / 10 ^ 9
  exact obsDelay6_zeroStorm_le hD hne (asymLan_delaySpecs s) (asymLan_jitterRates s)
    (by fin_cases s <;> rfl) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    (by fin_cases s <;> rfl)
    (h := 51251 / 3744000) (B_jit := 4 / 195) (q_ep := 3387 / 10 ^ 8) (q_jit :=
      2143 / 10 ^ 9) (θ₀₀ := 900)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [asymLan_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem al_ls_s0_d0 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior asymmetricLan.told (mkRegimeMember asymmetricLan) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember asymmetricLan) (D ω) 0
        (asymmetricLan.told.host s) t q (1379 / 9600)} ≤ ENNReal.ofReal (2047 / (25 * 10 ^ 7)) := by
  have hne : (0 : Fin 3) ≠ asymmetricLan.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember asymmetricLan).roundTrip 0 (asymmetricLan.told.host s)
      = 9 / 1000 := by fin_cases s <;> rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 507 / 10 ^ 11, 709 / (2 * 10 ^ 14), 1123 / (25 * 10 ^ 16), 27 / (2 * 10 ^ 18),
    4583 / (5 * 10 ^ 22), 1219 / 10 ^ 24]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 4037 / (5 * 10 ^ 6), 1603 / (5 * 10 ^ 6), 1273 / 10 ^ 7, 79 / 1562500, 201 / 10 ^ 7,
    799 / 10 ^ 8]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 323 / (4 * 10 ^ 5), 3207 / 10 ^ 7, 637 / (5 * 10 ^ 6), 5057 / 10 ^ 8,
    2011 / 10 ^ 8, 7991 / 10 ^ 9]
  have hu₁ : ∀ k :
    Fin 7,
    min (asymLan_delaySpecs s).hostTx.load ((asymLan_delaySpecs s).hostTx.longer expNegQuad
    ((k.val : ℝ) * (90671 / 4896000))) ≤ u₁ k := by
    dsimp only [asymLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 1963 / 12500, 22733 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 25533 / 10 ^ 6, 653 / 12500
    · ml1 epRtHost_valid epRtHost u₁, 48159 / 10 ^ 7, 1599 / 125000
    · ml1 epRtHost_valid epRtHost u₁, 1127 / 10 ^ 6, 35389 / 10 ^ 7
    · ml1 epRtHost_valid epRtHost u₁, 6467 / (2 * 10 ^ 7), 1127 / 10 ^ 6
    · ml1 epRtHost_valid epRtHost u₁, 5487 / (5 * 10 ^ 7), 8181 / (2 * 10 ^ 7)
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (asymLan_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (90671 / 4896000)) ≤ v₂ k := by
    dsimp only [asymLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 15867 / 20000, 8157 / 10000
    · sl1 epWiredLink_valid epWiredLink v₂, 62941 / 10 ^ 5, 66537 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 24967 / 50000, 27137 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 7923 / 20000, 44271 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 3143 / 10000, 2257 / 6250
    · sl1 epWiredLink_valid epWiredLink v₂, 24937 / 10 ^ 5, 29457 / 10 ^ 5
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (asymLan_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (90671 / 4896000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 999 / (125 * 10 ^ 6) :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 asymLan_jitterRates, asymLan_jitterRates s, 1, 900, 2 / 85, 60193 / 10 ^ 7,
    1953 / 10 ^ 10
  exact obsDelay6_zeroStorm_le hD hne (asymLan_delaySpecs s) (asymLan_jitterRates s)
    (by fin_cases s <;> rfl) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    (by fin_cases s <;> rfl)
    (h := 90671 / 4896000) (B_jit := 2 / 85) (q_ep := 999 / (125 * 10 ^ 6)) (q_jit :=
      1953 / 10 ^ 10) (θ₀₀ := 900)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [asymLan_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem al_ls_s0_d1 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior asymmetricLan.told (mkRegimeMember asymmetricLan) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember asymmetricLan) (D ω) 0
        (asymmetricLan.told.host s) t q (1379 / 9600 - 1 / 20)} ≤ ENNReal.ofReal (8433 / 10 ^ 8) := by
  have hne : (0 : Fin 3) ≠ asymmetricLan.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember asymmetricLan).roundTrip 0 (asymmetricLan.told.host s)
      = 9 / 1000 := by fin_cases s <;> rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 263 / (25 * 10 ^ 8), 1337 / 10 ^ 12, 1807 / 10 ^ 14, 1451 / (5 * 10 ^ 15),
    3039 / (5 * 10 ^ 17), 173 / 10 ^ 18]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 1179 / 10 ^ 6, 427 / 625000, 99 / 250000, 287 / 1250000, 1331 / 10 ^ 7, 7717 / 10 ^ 8]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 59 / 50000, 6833 / 10 ^ 7, 3961 / 10 ^ 7, 2297 / 10 ^ 7, 333 / (25 * 10 ^ 5),
    3859 / (5 * 10 ^ 7)]
  have hu₁ : ∀ k :
    Fin 7,
    min (asymLan_delaySpecs s).hostTx.load ((asymLan_delaySpecs s).hostTx.longer expNegQuad
    ((k.val : ℝ) * (2449 / 224000))) ≤ u₁ k := by
    dsimp only [asymLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 4189 / 12500, 20851 / 50000
    · ml1 epRtHost_valid epRtHost u₁, 2813 / 25000, 8699 / 50000
    · ml1 epRtHost_valid epRtHost u₁, 38367 / 10 ^ 6, 2279 / 31250
    · ml1 epRtHost_valid epRtHost u₁, 1707 / 125000, 3107 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 25971 / (5 * 10 ^ 6), 1707 / 125000
    · ml1 epRtHost_valid epRtHost u₁, 1333 / 625000, 62643 / 10 ^ 7
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (asymLan_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (2449 / 224000)) ≤ v₂ k := by
    dsimp only [asymLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 87227 / 10 ^ 5, 88669 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 15217 / 20000, 39311 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 33183 / 50000, 69713 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 57889 / 10 ^ 5, 30907 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 10099 / 20000, 54809 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 8809 / 20000, 48599 / 10 ^ 5
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (asymLan_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (2449 / 224000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 7719 / 10 ^ 8 :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 asymLan_jitterRates, asymLan_jitterRates s, 1, 900, 2 / 105, 37 / 2500, 223 / 31250000
  exact obsDelay6_zeroStorm_le hD hne (asymLan_delaySpecs s) (asymLan_jitterRates s)
    (by fin_cases s <;> rfl) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    (by fin_cases s <;> rfl)
    (h := 2449 / 224000) (B_jit := 2 / 105) (q_ep := 7719 / 10 ^ 8) (q_jit :=
      223 / 31250000) (θ₀₀ := 900)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [asymLan_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem al_ls_s0_d2 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior asymmetricLan.told (mkRegimeMember asymmetricLan) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember asymmetricLan) (D ω) 0
        (asymmetricLan.told.host s) t q (1379 / 9600 - 2 * (1 / 20))} ≤ ENNReal.ofReal (63 / 62500) := by
  have hne : (0 : Fin 3) ≠ asymmetricLan.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember asymmetricLan).roundTrip 0 (asymmetricLan.told.host s)
      = 9 / 1000 := by fin_cases s <;> rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 1103 / (5 * 10 ^ 8), 2919 / (5 * 10 ^ 9), 309 / (2 * 10 ^ 9), 4091 / 10 ^ 11,
    271 / (25 * 10 ^ 9), 2877 / 10 ^ 12]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 431 / 250000, 73 / 50000, 1237 / 10 ^ 6, 131 / 125000, 4439 / (5 * 10 ^ 6),
    7521 / 10 ^ 7]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 1727 / 10 ^ 6, 1461 / 10 ^ 6, 619 / (5 * 10 ^ 5), 1049 / 10 ^ 6, 8879 / 10 ^ 7,
    3761 / (5 * 10 ^ 6)]
  have hu₁ : ∀ k :
    Fin 7,
    min (asymLan_delaySpecs s).hostTx.load ((asymLan_delaySpecs s).hostTx.longer expNegQuad
    ((k.val : ℝ) * (16271 / 4896000))) ≤ u₁ k := by
    dsimp only [asymLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 2869 / 4000, 15331 / 20000
    · ml1 epRtHost_valid epRtHost u₁, 10289 / 20000, 58759 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 36899 / 10 ^ 5, 22521 / 50000
    · ml1 epRtHost_valid epRtHost u₁, 6617 / 25000, 34527 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 18989 / 10 ^ 5, 6617 / 25000
    · ml1 epRtHost_valid epRtHost u₁, 1363 / 10000, 20293 / 10 ^ 5
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (asymLan_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (16271 / 4896000)) ≤ v₂ k := by
    dsimp only [asymLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 95931 / 10 ^ 5, 96411 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 23007 / 25000, 1859 / 2000
    · sl1 epWiredLink_valid epWiredLink v₂, 88283 / 10 ^ 5, 44807 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 84691 / 10 ^ 5, 86397 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 16249 / 20000, 16659 / 20000
    · sl1 epWiredLink_valid epWiredLink v₂, 77939 / 10 ^ 5, 16061 / 20000
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (asymLan_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (16271 / 4896000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 7523 / 10 ^ 7 :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 asymLan_jitterRates, asymLan_jitterRates s, 1, 850, 1 / 68, 44599 / 10 ^ 6, 2553 / 10 ^ 7
  exact obsDelay6_zeroStorm_le hD hne (asymLan_delaySpecs s) (asymLan_jitterRates s)
    (by fin_cases s <;> rfl) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    (by fin_cases s <;> rfl)
    (h := 16271 / 4896000) (B_jit := 1 / 68) (q_ep := 7523 / 10 ^ 7) (q_jit :=
      2553 / 10 ^ 7) (θ₀₀ := 850)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [asymLan_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem al_ls_s1_dsym {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior asymmetricLan.told (mkRegimeMember asymmetricLan) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember asymmetricLan) (D ω) 0
        (asymmetricLan.told.host s) t q (1283 / 9600 - 4 / 125)} ≤ ENNReal.ofReal (5829 / 10 ^ 8) := by
  have hne : (0 : Fin 3) ≠ asymmetricLan.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember asymmetricLan).roundTrip 0 (asymmetricLan.told.host s)
      = 9 / 1000 := by fin_cases s <;> rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 6947 / 10 ^ 11, 2933 / (5 * 10 ^ 12), 5461 / 10 ^ 15, 6477 / 10 ^ 17,
    271 / (25 * 10 ^ 16), 2623 / 10 ^ 20]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 7 / 6250, 3081 / (5 * 10 ^ 6), 53 / 156250, 1867 / 10 ^ 7, 257 / (25 * 10 ^ 5),
    5661 / 10 ^ 8]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 1121 / 10 ^ 6, 6163 / 10 ^ 7, 3393 / 10 ^ 7, 467 / (25 * 10 ^ 5), 1029 / 10 ^ 7,
    2831 / (5 * 10 ^ 7)]
  have hu₁ : ∀ k :
    Fin 7,
    min (asymLan_delaySpecs s).hostTx.load ((asymLan_delaySpecs s).hostTx.longer expNegQuad
    ((k.val : ℝ) * (383 / 32000))) ≤ u₁ k := by
    dsimp only [asymLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 6043 / 20000, 19193 / 50000
    · ml1 epRtHost_valid epRtHost u₁, 22897 / 250000, 14747 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 14223 / (5 * 10 ^ 5), 57093 / 10 ^ 6
    · ml1 epRtHost_valid epRtHost u₁, 46929 / (5 * 10 ^ 6), 11327 / (5 * 10 ^ 5)
    · ml1 epRtHost_valid epRtHost u₁, 6749 / (2 * 10 ^ 6), 46929 / (5 * 10 ^ 6)
    · ml1 epRtHost_valid epRtHost u₁, 6653 / (5 * 10 ^ 6), 41101 / 10 ^ 7
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (asymLan_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (383 / 32000)) ≤ v₂ k := by
    dsimp only [asymLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 17221 / 20000, 17533 / 20000
    · sl1 epWiredLink_valid epWiredLink v₂, 3707 / 5000, 76851 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 31919 / 50000, 67371 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 54967 / 10 ^ 5, 2953 / 5000
    · sl1 epWiredLink_valid epWiredLink v₂, 4733 / 10000, 2071 / 4000
    · sl1 epWiredLink_valid epWiredLink v₂, 40753 / 10 ^ 5, 11347 / 25000
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (asymLan_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (383 / 32000)) ≤ u₁ k := fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 5663 / 10 ^ 8 :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 asymLan_jitterRates, asymLan_jitterRates s, 1, 900, 1 / 48, 5133 / (5 * 10 ^ 5),
    413 / (25 * 10 ^ 7)
  exact obsDelay6_zeroStorm_le hD hne (asymLan_delaySpecs s) (asymLan_jitterRates s)
    (by fin_cases s <;> rfl) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    (by fin_cases s <;> rfl)
    (h := 383 / 32000) (B_jit := 1 / 48) (q_ep := 5663 / 10 ^ 8) (q_jit :=
      413 / (25 * 10 ^ 7)) (θ₀₀ := 900)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [asymLan_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem al_ls_s1_d0 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior asymmetricLan.told (mkRegimeMember asymmetricLan) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember asymmetricLan) (D ω) 0
        (asymmetricLan.told.host s) t q (1283 / 9600)} ≤ ENNReal.ofReal (257 / (2 * 10 ^ 7)) := by
  have hne : (0 : Fin 3) ≠ asymmetricLan.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember asymmetricLan).roundTrip 0 (asymmetricLan.told.host s)
      = 9 / 1000 := by fin_cases s <;> rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 1103 / (125 * 10 ^ 9), 1027 / 10 ^ 14, 1873 / 10 ^ 17, 7029 / 10 ^ 20,
    5459 / 10 ^ 22, 79 / 10 ^ 22]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 8653 / 10 ^ 7, 1841 / (5 * 10 ^ 6), 1567 / 10 ^ 7, 6669 / 10 ^ 8, 71 / (25 * 10 ^ 5),
    121 / 10 ^ 7]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 4327 / (5 * 10 ^ 6), 3683 / 10 ^ 7, 49 / 312500, 667 / 10 ^ 7, 2841 / 10 ^ 8,
    1211 / 10 ^ 8]
  have hu₁ : ∀ k :
    Fin 7,
    min (asymLan_delaySpecs s).hostTx.load ((asymLan_delaySpecs s).hostTx.longer expNegQuad
    ((k.val : ℝ) * (100321 / 5856000))) ≤ u₁ k := by
    dsimp only [asymLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 9019 / 50000, 25401 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 8327 / 250000, 32487 / (5 * 10 ^ 5)
    · ml1 epRtHost_valid epRtHost u₁, 68821 / 10 ^ 7, 17393 / 10 ^ 6
    · ml1 epRtHost_valid epRtHost u₁, 17027 / 10 ^ 7, 25631 / (5 * 10 ^ 6)
    · ml1 epRtHost_valid epRtHost u₁, 50521 / 10 ^ 8, 17027 / 10 ^ 7
    · ml1 epRtHost_valid epRtHost u₁, 3503 / (2 * 10 ^ 7), 63559 / 10 ^ 8
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (asymLan_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (100321 / 5856000)) ≤ v₂ k := by
    dsimp only [asymLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 20181 / 25000, 3313 / 4000
    · sl1 epWiredLink_valid epWiredLink v₂, 65163 / 10 ^ 5, 343 / 500
    · sl1 epWiredLink_valid epWiredLink v₂, 26301 / 50000, 28409 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 21231 / 50000, 47059 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 17139 / 50000, 38977 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 27671 / 10 ^ 5, 32283 / 10 ^ 5
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (asymLan_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (100321 / 5856000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 303 / (25 * 10 ^ 6) :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 asymLan_jitterRates, asymLan_jitterRates s, 1, 900, 4 / 183, 83579 / 10 ^ 7,
    3629 / (5 * 10 ^ 9)
  exact obsDelay6_zeroStorm_le hD hne (asymLan_delaySpecs s) (asymLan_jitterRates s)
    (by fin_cases s <;> rfl) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    (by fin_cases s <;> rfl)
    (h := 100321 / 5856000) (B_jit := 4 / 183) (q_ep := 303 / (25 * 10 ^ 6)) (q_jit :=
      3629 / (5 * 10 ^ 9)) (θ₀₀ := 900)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [asymLan_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem al_ls_s1_d1 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior asymmetricLan.told (mkRegimeMember asymmetricLan) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember asymmetricLan) (D ω) 0
        (asymmetricLan.told.host s) t q (1283 / 9600 - 1 / 20)} ≤ ENNReal.ofReal (337 / (25 * 10 ^ 5)) := by
  have hne : (0 : Fin 3) ≠ asymmetricLan.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember asymmetricLan).roundTrip 0 (asymmetricLan.told.host s)
      = 9 / 1000 := by fin_cases s <;> rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 249 / (125 * 10 ^ 7), 4773 / 10 ^ 12, 47 / (4 * 10 ^ 11), 3159 / 10 ^ 15,
    9951 / 10 ^ 17, 771 / (2 * 10 ^ 17)]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 1277 / 10 ^ 6, 8013 / 10 ^ 7, 503 / 10 ^ 6, 1579 / (5 * 10 ^ 6), 1983 / 10 ^ 7,
    249 / (2 * 10 ^ 6)]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 639 / (5 * 10 ^ 5), 4007 / (5 * 10 ^ 6), 5031 / 10 ^ 7, 3159 / 10 ^ 7,
    31 / 156250, 623 / (5 * 10 ^ 6)]
  have hu₁ : ∀ k :
    Fin 7,
    min (asymLan_delaySpecs s).hostTx.load ((asymLan_delaySpecs s).hostTx.longer expNegQuad
    ((k.val : ℝ) * (432863 / 46368000))) ≤ u₁ k := by
    dsimp only [asymLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 39317 / 10 ^ 5, 47387 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 15469 / 10 ^ 5, 22459 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 7659 / 125000, 2133 / 20000
    · ml1 epRtHost_valid epRtHost u₁, 3101 / 125000, 6377 / 125000
    · ml1 epRtHost_valid epRtHost u₁, 209 / 20000, 3101 / 125000
    · ml1 epRtHost_valid epRtHost u₁, 46351 / 10 ^ 7, 99 / 8000
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (asymLan_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (432863 / 46368000)) ≤ v₂ k := by
    dsimp only [asymLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 44493 / 50000, 90241 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 15837 / 20000, 40717 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 2202 / 3125, 73487 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 62703 / 10 ^ 5, 13263 / 20000
    · sl1 epWiredLink_valid epWiredLink v₂, 55797 / 10 ^ 5, 59843 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 49651 / 10 ^ 5, 54003 / 10 ^ 5
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (asymLan_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (432863 / 46368000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 1247 / 10 ^ 7 :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 asymLan_jitterRates, asymLan_jitterRates s, 1, 900, 3 / 161, 4033 / 250000, 63 / 6250000
  exact obsDelay6_zeroStorm_le hD hne (asymLan_delaySpecs s) (asymLan_jitterRates s)
    (by fin_cases s <;> rfl) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    (by fin_cases s <;> rfl)
    (h := 432863 / 46368000) (B_jit := 3 / 161) (q_ep := 1247 / 10 ^ 7) (q_jit :=
      63 / 6250000) (θ₀₀ := 900)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [asymLan_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem al_ls_s1_d2 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior asymmetricLan.told (mkRegimeMember asymmetricLan) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember asymmetricLan) (D ω) 0
        (asymmetricLan.told.host s) t q (1283 / 9600 - 2 * (1 / 20))} ≤ ENNReal.ofReal (1151 / 125000) := by
  have hne : (0 : Fin 3) ≠ asymmetricLan.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember asymmetricLan).roundTrip 0 (asymmetricLan.told.host s)
      = 9 / 1000 := by fin_cases s <;> rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 81 / (25 * 10 ^ 6), 63 / (5 * 10 ^ 7), 979 / (2 * 10 ^ 9), 1903 / 10 ^ 10,
    1849 / (25 * 10 ^ 9), 719 / (25 * 10 ^ 9)]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 113 / 62500, 1607 / 10 ^ 6, 1429 / 10 ^ 6, 127 / 10 ^ 5, 1129 / 10 ^ 6, 1003 / 10 ^ 6]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 453 / 250000, 1609 / 10 ^ 6, 143 / 10 ^ 5, 1271 / 10 ^ 6, 113 / 10 ^ 5,
    251 / 250000]
  have hu₁ : ∀ k :
    Fin 7,
    min (asymLan_delaySpecs s).hostTx.load ((asymLan_delaySpecs s).hostTx.longer expNegQuad
    ((k.val : ℝ) * (129953 / 55008000))) ≤ u₁ k := by
    dsimp only [asymLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 78959 / 10 ^ 5, 4139 / 5000
    · ml1 epRtHost_valid epRtHost u₁, 12469 / 20000, 17131 / 25000
    · ml1 epRtHost_valid epRtHost u₁, 49227 / 10 ^ 5, 14181 / 25000
    · ml1 epRtHost_valid epRtHost u₁, 3887 / 10000, 11739 / 25000
    · ml1 epRtHost_valid epRtHost u₁, 7673 / 25000, 3887 / 10000
    · ml1 epRtHost_valid epRtHost u₁, 6059 / 25000, 32177 / 10 ^ 5
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (asymLan_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (129953 / 55008000)) ≤ v₂ k := by
    dsimp only [asymLan_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 97091 / 10 ^ 5, 19487 / 20000
    · sl1 epWiredLink_valid epWiredLink v₂, 18853 / 20000, 11867 / 12500
    · sl1 epWiredLink_valid epWiredLink v₂, 45761 / 50000, 92501 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 88859 / 10 ^ 5, 5633 / 6250
    · sl1 epWiredLink_valid epWiredLink v₂, 43137 / 50000, 10977 / 12500
    · sl1 epWiredLink_valid epWiredLink v₂, 83763 / 10 ^ 5, 85563 / 10 ^ 5
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (asymLan_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (129953 / 55008000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 201 / (2 * 10 ^ 5) :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 asymLan_jitterRates, asymLan_jitterRates s, 1, 800, 2 / 191, 2467 / 20000, 8203 / 10 ^ 6
  exact obsDelay6_zeroStorm_le hD hne (asymLan_delaySpecs s) (asymLan_jitterRates s)
    (by fin_cases s <;> rfl) (by fin_cases s <;> rfl) (by fin_cases s <;> rfl)
    (by fin_cases s <;> rfl)
    (h := 129953 / 55008000) (B_jit := 2 / 191) (q_ep := 201 / (2 * 10 ^ 5)) (q_jit :=
      8203 / 10 ^ 6) (θ₀₀ := 800)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [asymLan_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private abbrev al_ls_uR : Fin 5 → ℝ := ![
    1 / 120000, 5617 / 10 ^ 11, 77 / (2 * 10 ^ 11), 119 / (4 * 10 ^ 13), 61 / (2 * 10 ^ 15)]
private abbrev al_ls_vR : Fin 5 → ℝ := ![1 / 500, 1091 / 10 ^ 6, 1461 / (25 * 10 ^ 5), 3133 / 10 ^ 7, 21 / 125000]
private abbrev al_ls_rR : Fin 5 → ℝ := ![
    2009 / 10 ^ 6, 273 / 250000, 1169 / (2 * 10 ^ 6), 1567 / (5 * 10 ^ 6), 1681 / 10 ^ 7]
private abbrev al_ls_fo1 : Fin 5 → ℝ := ![
    411 / (25 * 10 ^ 7), 307 / 10 ^ 8, 2867 / (5 * 10 ^ 8), 67 / 6250000, 1 / 50000]
private abbrev al_ls_fo2 : Fin 5 → ℝ := ![
    271 / (2 * 10 ^ 9), 2527 / 10 ^ 10, 943 / (2 * 10 ^ 9), 4401 / (5 * 10 ^ 9),
    411 / (25 * 10 ^ 7)]
private abbrev al_ls_fo12 : Fin 5 → ℝ := ![
    169 / (125 * 10 ^ 7), 631 / (25 * 10 ^ 8), 4713 / 10 ^ 10, 4401 / (5 * 10 ^ 9),
    411 / (25 * 10 ^ 7)]

private theorem al_ls_prep :
    (∀ k : Fin 5, min epRtHost.load (epRtHost.longer expNegQuad ((k.val :
    ℝ) * ((1 / 20) / 4))) ≤ al_ls_uR k) ∧ (∀ k : Fin 5, scaledLonger 1 epWiredLink expNegQuad ((k.val :
    ℝ) * ((1 / 20) / 4)) ≤ al_ls_vR k) ∧ (∀ k : Fin 5, abelConvAt al_ls_uR al_ls_vR k ≤ al_ls_rR k) ∧ (∀ k : Fin 5, epTwiceCramer epWiredOut expNegQuad (max 0 (1 / 20 - (k.val :
    ℝ) * ((1 / 20) / 4))) ≤ al_ls_fo1 k) ∧ (∀ k : Fin 5, epTwiceCramer epWiredOut expNegQuad (max 0 (2 * (1 / 20) - (k.val :
    ℝ) * ((1 / 20) / 4))) ≤ al_ls_fo2 k) ∧ (∀ k : Fin 5, epThreeCramer epWiredOut expNegQuad (max 0 (1 / 20 - (k.val :
    ℝ) * ((1 / 20) / 4))) (max 0 (1 / 20 - (k.val :
    ℝ) * ((1 / 20) / 4))) (max 0 (2 * (1 / 20) - (k.val : ℝ) * ((1 / 20) / 4))) ≤ al_ls_fo12 k) := by
  let uR : Fin 5 → ℝ := al_ls_uR
  let vR : Fin 5 → ℝ := al_ls_vR
  let rR : Fin 5 → ℝ := al_ls_rR
  have huR : ∀ k : Fin 5, min epRtHost.load (epRtHost.longer expNegQuad ((k.val :
    ℝ) * ((1 / 20) / 4))) ≤ uR k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost uR
    · ml1 epRtHost_valid epRtHost uR, 7163 / 25000, 36789 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost uR, 20609 / 250000, 13549 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost uR, 12219 / (5 * 10 ^ 5), 50387 / 10 ^ 6
    · ml1 epRtHost_valid epRtHost uR, 77749 / 10 ^ 7, 19303 / 10 ^ 6
  have hvR : ∀ k : Fin 5, scaledLonger 1 epWiredLink expNegQuad ((k.val :
    ℝ) * ((1 / 20) / 4)) ≤ vR k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink vR
    · sl1 epWiredLink_valid epWiredLink vR, 17107 / 20000, 43577 / 50000
    · sl1 epWiredLink_valid epWiredLink vR, 36581 / 50000, 37979 / 50000
    · sl1 epWiredLink_valid epWiredLink vR, 62579 / 10 ^ 5, 331 / 500
    · sl1 epWiredLink_valid epWiredLink vR, 53527 / 10 ^ 5, 11539 / 20000
  have hstepR : ∀ k : Fin 5, abelConvAt uR vR k ≤ rR k := by abel5 uR vR rR
  mkB0 hoB_0 ho2_0 epWiredOut, 0, 1 / 50000, 1 / 50000
  mkB1 hoB_1 ho2_1 epWiredOut_valid epWiredOut, 1 / 80, 1071 / 10 ^ 8, 10711 / 10 ^ 9,
    2677 / (25 * 10 ^ 7), 1, 21721 / 25000, 17107 / 20000, 43441 / 50000
  mkB1 hoB_2 ho2_2 epWiredOut_valid epWiredOut, 1 / 40, 57333 / 10 ^ 10, 57337 / 10 ^ 10,
    14329 / (25 * 10 ^ 8), 1, 75489 / 10 ^ 5, 36581 / 50000, 18871 / 25000
  mkB1 hoB_3 ho2_3 epWiredOut_valid epWiredOut, 3 / 80, 15347 / (5 * 10 ^ 9), 15349 / (5 * 10 ^ 9),
    767 / (25 * 10 ^ 7), 1, 16397 / 25000, 62579 / 10 ^ 5, 32791 / 50000
  mkB1 hoB_4 ho2_4 epWiredOut_valid epWiredOut, 1 / 20, 16433 / 10 ^ 10, 16437 / 10 ^ 10,
    16423 / 10 ^ 10, 99999 / 10 ^ 5, 11397 / 20000, 53527 / 10 ^ 5, 56979 / 10 ^ 5
  mkB1 hoB_5 ho2_5 epWiredOut_valid epWiredOut, 1 / 16, 3519 / (4 * 10 ^ 9), 17603 / (2 * 10 ^ 10),
    87903 / 10 ^ 11, 99999 / 10 ^ 5, 49511 / 10 ^ 5, 5723 / 12500, 1547 / 3125
  mkB1 hoB_6 ho2_6 epWiredOut_valid epWiredOut, 3 / 40, 23551 / (5 * 10 ^ 10),
    23571 / (5 * 10 ^ 10), 11763 / (25 * 10 ^ 9), 99999 / 10 ^ 5, 43017 / 10 ^ 5, 39161 / 10 ^ 5,
    4301 / 10000
  mkB1 hoB_7 ho2_7 epWiredOut_valid epWiredOut, 7 / 80, 25221 / 10 ^ 11, 25261 / 10 ^ 11,
    6297 / (25 * 10 ^ 9), 49999 / 50000, 299 / 800, 33497 / 10 ^ 5, 4671 / 12500
  mkB1 hoB_8 ho2_8 epWiredOut_valid epWiredOut, 1 / 10, 6753 / (5 * 10 ^ 10), 6773 / (5 * 10 ^ 10),
    3371 / (25 * 10 ^ 9), 49999 / 50000, 16237 / 50000, 7163 / 25000, 32467 / 10 ^ 5
  let fo1 : Fin 5 → ℝ := al_ls_fo1
  let fo2 : Fin 5 → ℝ := al_ls_fo2
  let fo12 : Fin 5 → ℝ := al_ls_fo12
  have hfo1_ge : ∀ k : Fin 5, epTwiceCramer epWiredOut expNegQuad (max 0 (1 / 20 - (k.val :
    ℝ) * ((1 / 20) / 4))) ≤ fo1 k := by
    lk5_all fo1 ho2_4 ho2_3 ho2_2 ho2_1 ho2_0
  have hfo2_ge : ∀ k : Fin 5, epTwiceCramer epWiredOut expNegQuad (max 0 (2 * (1 / 20) - (k.val :
    ℝ) * ((1 / 20) / 4))) ≤ fo2 k := by
    lk5_all fo2 ho2_8 ho2_7 ho2_6 ho2_5 ho2_4
  have hfo12_ge : ∀ k : Fin 5, epThreeCramer epWiredOut expNegQuad (max 0 (1 / 20 - (k.val :
    ℝ) * ((1 / 20) / 4))) (max 0 (1 / 20 - (k.val :
    ℝ) * ((1 / 20) / 4))) (max 0 (2 * (1 / 20) - (k.val : ℝ) * ((1 / 20) / 4))) ≤ fo12 k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · ep3_fin5 epWiredOut_valid epWiredOut fo12 ho2_8 hoB_8 hoB_4
    · ep3_fin5 epWiredOut_valid epWiredOut fo12 ho2_7 hoB_7 hoB_3
    · ep3_fin5 epWiredOut_valid epWiredOut fo12 ho2_6 hoB_6 hoB_2
    · ep3_fin5 epWiredOut_valid epWiredOut fo12 ho2_5 hoB_5 hoB_1
    · ep3_fin5 epWiredOut_valid epWiredOut fo12 ho2_4 hoB_4 hoB_0
  exact ⟨huR, hvR, hstepR, hfo1_ge, hfo2_ge, hfo12_ge⟩

private theorem al_ls_spk0_miss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior asymmetricLan.told (mkRegimeMember asymmetricLan) P D)
    {ι₀ : Type*} {st₀ : ι₀ → Time} {sq₀ : ι₀ → ℕ} {sym₀ : Fin (4 + 2) → ι₀}
    {ℓ₀ : Fin (4 + 2)} {att₀ : ℕ → ι₀} {tCap₀ : Time} {m₀ : Set Ω}
    (hsch₀ :
      EvalLinkSchedule asymmetricLan 0 (piecewiseGrid5 ⟨31,
      by decide⟩) 3 (1 / 20) st₀ sq₀ sym₀ ℓ₀ att₀ tCap₀ D m₀) :
    P m₀ ≤ ENNReal.ofReal (8347 / 10 ^ 9) := by
  let uR := al_ls_uR; let vR := al_ls_vR; let rR := al_ls_rR
  let fo1 := al_ls_fo1; let fo2 := al_ls_fo2; let fo12 := al_ls_fo12
  obtain ⟨huR, hvR, hstepR, hfo1_ge, hfo2_ge, hfo12_ge⟩ := al_ls_prep
  exact
  evalK3_zeroBurst_miss_le hD (asymLan_delaySpecs 0) (asymLan_linkEpisodes 0)
    (by norm_num [asymLan_linkEpisodes, epWiredOut, TwoPhaseEpisodes.load,
      TwoPhaseEpisodes.mean]) (by rfl) hsch₀ (Dnet := 1379 / 9600)
    (by rw [evalSpeakerOverhead_zero]; norm_num [piecewiseGrid5]) (by norm_num)
    (hDsym := (fun j' => al_ls_s0_dsym hD 0 _ _)) (hD0 := (al_ls_s0_d0 hD 0 _ _))
    (hD1 := (al_ls_s0_d1 hD 0 _ _)) (hD2 := (al_ls_s0_d2 hD 0 _ _))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (uR := uR) (vR := vR) (rR := rR) (fo1 := fo1) (fo2 := fo2) (fo12 := fo12)
    (by fin5_p uR) (by fin5_p vR) (by fin5_p vR) (by fin5_a vR) (by fin5_p rR) huR hvR hstepR
    (by norm_num [fo1]) (by fin5_m fo1) (by norm_num [fo1, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]) hfo1_ge
    (by norm_num [fo2]) (by fin5_m fo2) (by norm_num [fo2, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]) hfo2_ge
    (by norm_num [fo12]) (by fin5_m fo12) (by norm_num [fo12, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]) hfo12_ge
    (pL01 := 207 / (125 * 10 ^ 6)) (pL02 := 349 / (25 * 10 ^ 8)) (pL012 := 1433 / 10 ^ 10)
    (pL01D2 := 1161 / 10 ^ 11) (pL02D1 := 1687 / 10 ^ 12) (pL12D0 := 819 / (5 * 10 ^ 12))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (abelRelBound_fin5_le (by norm_num [rR, fo1, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo2, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo12, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo1, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo2, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo1, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (by norm_num [fecArqK3MissBound, pairSelect, asymmetricLan, RegimeLayout.link, RegimeLayout.told,
      mkRegimeTold, wiredLink, asymLink, asymLan_linkEpisodes, epWiredOut, epZero, epZero,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean])

private theorem al_ls_spk1_miss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior asymmetricLan.told (mkRegimeMember asymmetricLan) P D)
    {ι₁ : Type*} {st₁ : ι₁ → Time} {sq₁ : ι₁ → ℕ} {sym₁ : Fin (4 + 2) → ι₁}
    {ℓ₁ : Fin (4 + 2)} {att₁ : ℕ → ι₁} {tCap₁ : Time} {m₁ : Set Ω}
    (hsch₁ :
      EvalLinkSchedule asymmetricLan 1 (piecewiseGrid5 ⟨31,
      by decide⟩) 3 (1 / 20) st₁ sq₁ sym₁ ℓ₁ att₁ tCap₁ D m₁) :
    P m₁ ≤ ENNReal.ofReal (1303 / 10 ^ 8) := by
  let uR := al_ls_uR; let vR := al_ls_vR; let rR := al_ls_rR
  let fo1 := al_ls_fo1; let fo2 := al_ls_fo2; let fo12 := al_ls_fo12
  obtain ⟨huR, hvR, hstepR, hfo1_ge, hfo2_ge, hfo12_ge⟩ := al_ls_prep
  exact
  evalK3_zeroBurst_miss_le hD (asymLan_delaySpecs 1) (asymLan_linkEpisodes 1)
    (by norm_num [asymLan_linkEpisodes, epWiredOut, TwoPhaseEpisodes.load,
      TwoPhaseEpisodes.mean]) (by rfl) hsch₁ (Dnet := 1283 / 9600)
    (by rw [evalSpeakerOverhead_one]; norm_num [piecewiseGrid5]) (by norm_num)
    (hDsym := (fun j' => al_ls_s1_dsym hD 1 _ _)) (hD0 := (al_ls_s1_d0 hD 1 _ _))
    (hD1 := (al_ls_s1_d1 hD 1 _ _)) (hD2 := (al_ls_s1_d2 hD 1 _ _))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (uR := uR) (vR := vR) (rR := rR) (fo1 := fo1) (fo2 := fo2) (fo12 := fo12)
    (by fin5_p uR) (by fin5_p vR) (by fin5_p vR) (by fin5_a vR) (by fin5_p rR) huR hvR hstepR
    (by norm_num [fo1]) (by fin5_m fo1) (by norm_num [fo1, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]) hfo1_ge
    (by norm_num [fo2]) (by fin5_m fo2) (by norm_num [fo2, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]) hfo2_ge
    (by norm_num [fo12]) (by fin5_m fo12) (by norm_num [fo12, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]) hfo12_ge
    (pL01 := 207 / (125 * 10 ^ 6)) (pL02 := 349 / (25 * 10 ^ 8)) (pL012 := 1433 / 10 ^ 10)
    (pL01D2 := 1337 / (5 * 10 ^ 10)) (pL02D1 := 337 / (125 * 10 ^ 9)) (pL12D0 := 257 / 10 ^ 12)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (abelRelBound_fin5_le (by norm_num [rR, fo1, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo2, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo12, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo1, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo2, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (abelRelBound_fin5_le (by norm_num [rR, fo1, asymLan_linkEpisodes, epWiredOut,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
    (by norm_num [fecArqK3MissBound, pairSelect, asymmetricLan, RegimeLayout.link, RegimeLayout.told,
      mkRegimeTold, wiredLink, asymLink, asymLan_linkEpisodes, epWiredOut, epZero, epZero,
      TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean])

private theorem al_ls_pair_miss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior asymmetricLan.told (mkRegimeMember asymmetricLan) P D)
    {ι₀ ι₁ : Type*} {st₀ : ι₀ → Time} {sq₀ : ι₀ → ℕ} {sym₀ : Fin (4 + 2) → ι₀}
    {ℓ₀ : Fin (4 + 2)} {att₀ : ℕ → ι₀} {tCap₀ : Time} {m₀ : Set Ω}
    {st₁ : ι₁ → Time} {sq₁ : ι₁ → ℕ} {sym₁ : Fin (4 + 2) → ι₁}
    {ℓ₁ : Fin (4 + 2)} {att₁ : ℕ → ι₁} {tCap₁ : Time} {m₁ : Set Ω}
    (hsch₀ :
      EvalLinkSchedule asymmetricLan 0 (piecewiseGrid5 ⟨31,
      by decide⟩) 3 (1 / 20) st₀ sq₀ sym₀ ℓ₀ att₀ tCap₀ D m₀)
    (hsch₁ :
      EvalLinkSchedule asymmetricLan 1 (piecewiseGrid5 ⟨31,
      by decide⟩) 3 (1 / 20) st₁ sq₁ sym₁ ℓ₁ att₁ tCap₁ D m₁) :
    P m₀ ≤ ENNReal.ofReal (8347 / 10 ^ 9) ∧ P m₁ ≤ ENNReal.ofReal (1303 / 10 ^ 8) := by
  exact ⟨al_ls_spk0_miss_le hD hsch₀, al_ls_spk1_miss_le hD hsch₁⟩

/-- Certified `(4 + 2, 4)` MDS-FEC + `K = 3` ARQ per-speaker miss bounds for `asymmetricLan`
under `lipSyncWeights` at `piecewiseGrid5 ⟨31, _⟩ = 31 / 200` (`δ = 1 / 20`). -/
theorem asymmetricLan_lipSync_evalMiss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior asymmetricLan.told (mkRegimeMember asymmetricLan) P D)
    {ι₀ ι₁ : Type*} {st₀ : ι₀ → Time} {sq₀ : ι₀ → ℕ} {sym₀ : Fin (4 + 2) → ι₀}
    {ℓ₀ : Fin (4 + 2)} {att₀ : ℕ → ι₀} {tCap₀ : Time} {m₀ : Set Ω}
    {st₁ : ι₁ → Time} {sq₁ : ι₁ → ℕ} {sym₁ : Fin (4 + 2) → ι₁}
    {ℓ₁ : Fin (4 + 2)} {att₁ : ℕ → ι₁} {tCap₁ : Time} {m₁ : Set Ω}
    (hsch₀ :
      EvalLinkSchedule asymmetricLan 0 (piecewiseGrid5 ⟨31,
      by decide⟩) 3 (1 / 20) st₀ sq₀ sym₀ ℓ₀ att₀ tCap₀ D m₀)
    (hsch₁ :
      EvalLinkSchedule asymmetricLan 1 (piecewiseGrid5 ⟨31,
      by decide⟩) 3 (1 / 20) st₁ sq₁ sym₁ ℓ₁ att₁ tCap₁ D m₁) :
    P m₀ ≤ ENNReal.ofReal (8347 / 10 ^ 9) ∧ P m₁ ≤ ENNReal.ofReal (1303 / 10 ^ 8) :=
  al_ls_pair_miss_le hD hsch₀ hsch₁

/-- Certified `coupledObj` upper bound for `asymmetricLan` under `lipSyncWeights` on
`piecewiseGrid5`
at `j = 31` (`L = 31 / 200`, `J ≤ 1517`), for constant-level and `coupledGridOpt`. -/
theorem asymmetricLan_lipSync_evalCoupledObj_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Dw : Ω → Draw (Fin 3) 2} (hD : Prior asymmetricLan.told (mkRegimeMember asymmetricLan) P Dw)
    {ι₀ ι₁ : Type*} {st₀ : ι₀ → Time} {sq₀ : ι₀ → ℕ} {sym₀ : Fin (4 + 2) → ι₀}
    {ℓ₀ : Fin (4 + 2)} {att₀ : ℕ → ι₀} {tCap₀ : Time} {m₀ : Set Ω}
    {st₁ : ι₁ → Time} {sq₁ : ι₁ → ℕ} {sym₁ : Fin (4 + 2) → ι₁}
    {ℓ₁ : Fin (4 + 2)} {att₁ : ℕ → ι₁} {tCap₁ : Time} {m₁ : Set Ω}
    (hsch₀ :
      EvalLinkSchedule asymmetricLan 0 (piecewiseGrid5 ⟨31,
      by decide⟩) 3 (1 / 20) st₀ sq₀ sym₀ ℓ₀ att₀ tCap₀ Dw m₀)
    (hsch₁ :
      EvalLinkSchedule asymmetricLan 1 (piecewiseGrid5 ⟨31,
      by decide⟩) 3 (1 / 20) st₁ sq₁ sym₁ ℓ₁ att₁ tCap₁ Dw m₁)
    {D : Fin 2 → ℝ → ℝ}
    (hD₀ : D 0 (piecewiseGrid5 ⟨31,
      by decide⟩) ≤ evalMissWeight asymmetricLan lipSyncWeights * (P m₀).toReal)
    (hD₁ : D 1 (piecewiseGrid5 ⟨31,
      by decide⟩) ≤ evalMissWeight asymmetricLan lipSyncWeights * (P m₁).toReal) :
    coupledObj 2 lipSyncWeights (1 / 20) D (fun _ => piecewiseGrid5 ⟨31, by decide⟩) ≤ 1517
    ∧ coupledObj 2 lipSyncWeights (1 / 20) D (coupledGridOpt lipSyncWeights
      (1 / 20) piecewiseGrid5 D) ≤ 1517 := by
  have _ := hD.prob
  obtain ⟨hm₀, hm₁⟩ := asymmetricLan_lipSync_evalMiss_le hD hsch₀ hsch₁
  exact evalCoupledObj_of_miss_le asymmetricLan lipSyncWeights ⟨31,
    by decide⟩ (by norm_num) (by norm_num) hm₀ hm₁ hD₀ hD₁
    (by rw [evalMissWeight_lipSync]; norm_num [Optimal.V2.levelPenalty, lipSyncWeights,
    piecewiseGrid5])

private theorem mx0_ll_s0_dsym {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) P D)
    (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember mixedSpeakerWifi) (D ω) 0
        (mixedSpeakerWifi.told.host 0) t q (2647 / 1920 - 4 / 125)} ≤ ENNReal.ofReal (2461 / 10 ^ 26) := by
  have hne : (0 : Fin 3) ≠ mixedSpeakerWifi.told.host 0 := by decide
  have hrtt : (mkRegimeMember mixedSpeakerWifi).roundTrip 0 (mixedSpeakerWifi.told.host 0)
      = 1 / 1000 := rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 31 / (78125 * 10 ^ 25), 99 / (3125 * 10 ^ 35), 2353 / (5 * 10 ^ 44),
    419 / (25 * 10 ^ 46), 867 / (25 * 10 ^ 49), 11 / (5 * 10 ^ 50)]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 3901 / 10 ^ 11, 1697 / 10 ^ 15, 277 / (625 * 10 ^ 15), 2901 / (5 * 10 ^ 21),
    1233 / (5 * 10 ^ 23), 2453 / 10 ^ 26]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 87 / (15625 * 10 ^ 5), 2023 / 10 ^ 15, 2287 / (5 * 10 ^ 18), 5839 / 10 ^ 22,
    2471 / 10 ^ 24, 307 / (125 * 10 ^ 23)]
  have hu₁ : ∀ k :
    Fin 7,
    min (mixed0_delaySpecs).hostTx.load ((mixed0_delaySpecs).hostTx.longer expNegQuad ((k.val :
    ℝ) * (7494329 / 34272000))) ≤ u₁ k := by
    dsimp only [mixed0_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 14719 / 10 ^ 10, 63327 / 10 ^ 10
    · ml1 epRtHost_valid epRtHost u₁, 13901 / 10 ^ 12, 63337 / 10 ^ 12
    · ml1 epRtHost_valid epRtHost u₁, 43137 / (5 * 10 ^ 13), 999 / (25 * 10 ^ 10)
    · ml1 epRtHost_valid epRtHost u₁, 237 / (2 * 10 ^ 12), 55309 / 10 ^ 14
    · ml1 epRtHost_valid epRtHost u₁, 3159 / (125 * 10 ^ 12), 237 / (2 * 10 ^ 12)
    · ml1 epRtHost_valid epRtHost u₁, 71319 / 10 ^ 16, 16769 / (5 * 10 ^ 14)
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (mixed0_delaySpecs).linkPause expNegQuad ((k.val :
    ℝ) * (7494329 / 34272000)) ≤ v₂ k := by
    dsimp only [mixed0_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 65463 / 10 ^ 6, 90537 / 10 ^ 6
    · sl1 epWiredLink_valid epWiredLink v₂, 51929 / 10 ^ 7, 91929 / 10 ^ 7
    · sl1 epWiredLink_valid epWiredLink v₂, 32277 / (5 * 10 ^ 7), 12967 / 10 ^ 7
    · sl1 epWiredLink_valid epWiredLink v₂, 6049 / (5 * 10 ^ 7), 25867 / 10 ^ 8
    · sl1 epWiredLink_valid epWiredLink v₂, 30597 / 10 ^ 9, 67707 / 10 ^ 9
    · sl1 epWiredLink_valid epWiredLink v₂, 96027 / 10 ^ 10, 2713 / (125 * 10 ^ 6)
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (mixed0_delaySpecs).hostRx expNegQuad ((k.val :
    ℝ) * (7494329 / 34272000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 2459 / 10 ^ 26 :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 mixed0_jitterRates, mixed0_jitterRates, 1, 4250, 4 / 119, 11021 / (2 * 10 ^ 11),
    911 / (5 * 10 ^ 28)
  exact obsDelay6_zeroStorm_le hD hne (mixed0_delaySpecs) (mixed0_jitterRates)
    (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    fromHost]) (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    incidentTo]) (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    fromHost]) (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    incidentTo])
    (h := 7494329 / 34272000) (B_jit := 4 / 119) (q_ep := 2459 / 10 ^ 26) (q_jit :=
      911 / (5 * 10 ^ 28)) (θ₀₀ := 4250)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [mixed0_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem mx0_ll_s0_d0 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) P D)
    (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember mixedSpeakerWifi) (D ω) 0
        (mixedSpeakerWifi.told.host 0) t q (2647 / 1920)} ≤ ENNReal.ofReal (27 / (2 * 10 ^ 24)) :=
          by
  have hne : (0 : Fin 3) ≠ mixedSpeakerWifi.told.host 0 := by decide
  have hrtt : (mkRegimeMember mixedSpeakerWifi).roundTrip 0 (mixedSpeakerWifi.told.host 0)
      = 1 / 1000 := rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 267 / (125 * 10 ^ 29), 1671 / 10 ^ 40, 2467 / 10 ^ 45, 219 / (25 * 10 ^ 46),
    181 / 10 ^ 50, 1147 / 10 ^ 53]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 3027 / 10 ^ 11, 11 / 10 ^ 13, 1317 / (5 * 10 ^ 18), 1653 / (5 * 10 ^ 21),
    343 / (25 * 10 ^ 22), 269 / (2 * 10 ^ 25)]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 2347 / (5 * 10 ^ 10), 1353 / 10 ^ 15, 1363 / (5 * 10 ^ 18),
    13 / (390625 * 10 ^ 14), 11 / (8 * 10 ^ 21), 1347 / 10 ^ 26]
  have hu₁ : ∀ k :
    Fin 7,
    min (mixed0_delaySpecs).hostTx.load ((mixed0_delaySpecs).hostTx.longer expNegQuad ((k.val :
    ℝ) * (1869683 / 8352000))) ≤ u₁ k := by
    dsimp only [mixed0_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 12607 / 10 ^ 10, 54399 / 10 ^ 10
    · ml1 epRtHost_valid epRtHost u₁, 5923 / (5 * 10 ^ 11), 13509 / (25 * 10 ^ 10)
    · ml1 epRtHost_valid epRtHost u₁, 73409 / 10 ^ 14, 17013 / (5 * 10 ^ 12)
    · ml1 epRtHost_valid epRtHost u₁, 2519 / (25 * 10 ^ 12), 47053 / 10 ^ 14
    · ml1 epRtHost_valid epRtHost u₁, 537 / (25 * 10 ^ 12), 2519 / (25 * 10 ^ 12)
    · ml1 epRtHost_valid epRtHost u₁, 303 / (5 * 10 ^ 13), 28507 / 10 ^ 15
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (mixed0_delaySpecs).linkPause expNegQuad ((k.val :
    ℝ) * (1869683 / 8352000)) ≤ v₂ k := by
    dsimp only [mixed0_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 30707 / (5 * 10 ^ 5), 42779 / (5 * 10 ^ 5)
    · sl1 epWiredLink_valid epWiredLink v₂, 5817 / 1250000, 8307 / 10 ^ 6
    · sl1 epWiredLink_valid epWiredLink v₂, 11321 / (2 * 10 ^ 7), 5719 / (5 * 10 ^ 6)
    · sl1 epWiredLink_valid epWiredLink v₂, 10499 / 10 ^ 8, 1127 / (5 * 10 ^ 6)
    · sl1 epWiredLink_valid epWiredLink v₂, 13201 / (5 * 10 ^ 8), 29301 / (5 * 10 ^ 8)
    · sl1 epWiredLink_valid epWiredLink v₂, 41287 / (5 * 10 ^ 9), 18707 / 10 ^ 9
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (mixed0_delaySpecs).hostRx expNegQuad ((k.val :
    ℝ) * (1869683 / 8352000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 1349 / 10 ^ 26 :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 mixed0_jitterRates, mixed0_jitterRates, 1, 4250, 1 / 29, 11587 / (25 * 10 ^ 10),
    2279 / (25 * 10 ^ 28)
  exact obsDelay6_zeroStorm_le hD hne (mixed0_delaySpecs) (mixed0_jitterRates)
    (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    fromHost]) (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    incidentTo]) (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    fromHost]) (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    incidentTo])
    (h := 1869683 / 8352000) (B_jit := 1 / 29) (q_ep := 1349 / 10 ^ 26) (q_jit :=
      2279 / (25 * 10 ^ 28)) (θ₀₀ := 4250)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [mixed0_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem mx0_ll_s0_d1 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) P D)
    (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember mixedSpeakerWifi) (D ω) 0
        (mixedSpeakerWifi.told.host 0) t q (2647 / 1920 - 3 / 5)} ≤ ENNReal.ofReal (1683 / 10 ^ 20) := by
  have hne : (0 : Fin 3) ≠ mixedSpeakerWifi.told.host 0 := by decide
  have hrtt : (mkRegimeMember mixedSpeakerWifi).roundTrip 0 (mixedSpeakerWifi.told.host 0)
      = 1 / 1000 := rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 5209 / 10 ^ 26, 8521 / 10 ^ 34, 387 / (25 * 10 ^ 36), 6051 / 10 ^ 42,
    1323 / 10 ^ 44, 1737 / (2 * 10 ^ 46)]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 187 / (5 * 10 ^ 7), 3721 / (5 * 10 ^ 11), 131 / (625 * 10 ^ 10),
    133 / (125 * 10 ^ 13), 1011 / 10 ^ 18, 419 / (25 * 10 ^ 18)]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 3757 / 10 ^ 9, 3737 / (5 * 10 ^ 11), 2103 / 10 ^ 14, 533 / (5 * 10 ^ 15),
    253 / (25 * 10 ^ 16), 1677 / 10 ^ 20]
  have hu₁ : ∀ k :
    Fin 7,
    min (mixed0_delaySpecs).hostTx.load ((mixed0_delaySpecs).hostTx.longer expNegQuad ((k.val :
    ℝ) * (3748681 / 29664000))) ≤ u₁ k := by
    dsimp only [mixed0_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 12471 / (25 * 10 ^ 7), 19327 / 10 ^ 8
    · ml1 epRtHost_valid epRtHost u₁, 28167 / (5 * 10 ^ 10), 12323 / (5 * 10 ^ 9)
    · ml1 epRtHost_valid epRtHost u₁, 36757 / 10 ^ 12, 3323 / (2 * 10 ^ 10)
    · ml1 epRtHost_valid epRtHost u₁, 51673 / 10 ^ 13, 4741 / (2 * 10 ^ 11)
    · ml1 epRtHost_valid epRtHost u₁, 1117 / 10 ^ 12, 51673 / 10 ^ 13
    · ml1 epRtHost_valid epRtHost u₁, 31797 / 10 ^ 14, 1479 / 10 ^ 12
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (mixed0_delaySpecs).linkPause expNegQuad ((k.val :
    ℝ) * (3748681 / 29664000)) ≤ v₂ k := by
    dsimp only [mixed0_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 2061 / 10000, 6227 / 25000
    · sl1 epWiredLink_valid epWiredLink v₂, 8627 / (2 * 10 ^ 5), 62517 / 10 ^ 6
    · sl1 epWiredLink_valid epWiredLink v₂, 12253 / 1250000, 16469 / 10 ^ 6
    · sl1 epWiredLink_valid epWiredLink v₂, 5157 / (2 * 10 ^ 6), 1919 / (4 * 10 ^ 5)
    · sl1 epWiredLink_valid epWiredLink v₂, 79487 / 10 ^ 8, 1581 / 10 ^ 6
    · sl1 epWiredLink_valid epWiredLink v₂, 28243 / 10 ^ 8, 29353 / (5 * 10 ^ 7)
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (mixed0_delaySpecs).hostRx expNegQuad ((k.val :
    ℝ) * (3748681 / 29664000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 839 / (5 * 10 ^ 19) :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 mixed0_jitterRates, mixed0_jitterRates, 1, 4250, 2 / 103, 21591 / 10 ^ 10, 4293 / 10 ^ 23
  exact obsDelay6_zeroStorm_le hD hne (mixed0_delaySpecs) (mixed0_jitterRates)
    (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    fromHost]) (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    incidentTo]) (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    fromHost]) (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    incidentTo])
    (h := 3748681 / 29664000) (B_jit := 2 / 103) (q_ep := 839 / (5 * 10 ^ 19)) (q_jit :=
      4293 / 10 ^ 23) (θ₀₀ := 4250)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [mixed0_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem mx0_ll_s0_d2 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) P D)
    (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember mixedSpeakerWifi) (D ω) 0
        (mixedSpeakerWifi.told.host 0) t q (2647 / 1920 - 2 * (3 / 5))} ≤ ENNReal.ofReal (2277 / (5 * 10 ^ 9)) :=
          by
  have hne : (0 : Fin 3) ≠ mixedSpeakerWifi.told.host 0 := by decide
  have hrtt : (mkRegimeMember mixedSpeakerWifi).roundTrip 0 (mixedSpeakerWifi.told.host 0)
      = 1 / 1000 := rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 559 / (5 * 10 ^ 12), 3541 / 10 ^ 18, 61 / (8 * 10 ^ 19), 8967 / 10 ^ 25,
    143 / (4 * 10 ^ 25), 3417 / 10 ^ 29]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 2499 / (5 * 10 ^ 6), 1229 / 10 ^ 7, 189 / 6250000, 3723 / (5 * 10 ^ 8),
    919 / (5 * 10 ^ 8), 4551 / 10 ^ 10]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 4999 / 10 ^ 7, 123 / 10 ^ 6, 121 / (4 * 10 ^ 6), 7447 / 10 ^ 9, 1839 / 10 ^ 9,
    569 / (125 * 10 ^ 7)]
  have hu₁ : ∀ k :
    Fin 7,
    min (mixed0_delaySpecs).hostTx.load ((mixed0_delaySpecs).hostTx.longer expNegQuad ((k.val :
    ℝ) * (915551 / 32544000))) ≤ u₁ k := by
    dsimp only [mixed0_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 30257 / (5 * 10 ^ 5), 5279 / 50000
    · ml1 epRtHost_valid epRtHost u₁, 709 / 156250, 12149 / 10 ^ 6
    · ml1 epRtHost_valid epRtHost u₁, 27463 / (5 * 10 ^ 7), 18387 / 10 ^ 7
    · ml1 epRtHost_valid epRtHost u₁, 2541 / (25 * 10 ^ 6), 19021 / (5 * 10 ^ 7)
    · ml1 epRtHost_valid epRtHost u₁, 12763 / (5 * 10 ^ 8), 2541 / (25 * 10 ^ 6)
    · ml1 epRtHost_valid epRtHost u₁, 39887 / (5 * 10 ^ 9), 1031 / 31250000
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (mixed0_delaySpecs).linkPause expNegQuad ((k.val :
    ℝ) * (915551 / 32544000)) ≤ v₂ k := by
    dsimp only [mixed0_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 70353 / 10 ^ 5, 14677 / 20000
    · sl1 epWiredLink_valid epWiredLink v₂, 9899 / 20000, 53853 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 34821 / 10 ^ 5, 247 / 625
    · sl1 epWiredLink_valid epWiredLink v₂, 49 / 200, 29003 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 17243 / 10 ^ 5, 21287 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 12143 / 10 ^ 5, 15629 / 10 ^ 5
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (mixed0_delaySpecs).hostRx expNegQuad ((k.val :
    ℝ) * (915551 / 32544000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 4553 / 10 ^ 10 :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 mixed0_jitterRates, mixed0_jitterRates, 1, 4250, 1 / 113, 1849 / 6250000,
    757 / (5 * 10 ^ 13)
  exact obsDelay6_zeroStorm_le hD hne (mixed0_delaySpecs) (mixed0_jitterRates)
    (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    fromHost]) (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    incidentTo]) (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    fromHost]) (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    incidentTo])
    (h := 915551 / 32544000) (B_jit := 1 / 113) (q_ep := 4553 / 10 ^ 10) (q_jit :=
      757 / (5 * 10 ^ 13)) (θ₀₀ := 4250)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [mixed0_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private abbrev mx0_ll_spk0_miss_le_uR : Fin 5 → ℝ := ![
    1 / 120000, 3513 / (5 * 10 ^ 27), 541 / (625 * 10 ^ 32), 291 / (2 * 10 ^ 39),
    1097 / (2 * 10 ^ 43)]
private abbrev mx0_ll_spk0_miss_le_vR : Fin 5 → ℝ := ![
    1 / 500, 289 / (25 * 10 ^ 7), 7813 / 10 ^ 13, 1001 / 10 ^ 15, 3091 / 10 ^ 18]
private abbrev mx0_ll_spk0_miss_le_rR : Fin 5 → ℝ := ![
    2009 / 10 ^ 6, 1173 / 10 ^ 9, 791 / 10 ^ 12, 63 / (625 * 10 ^ 11), 31 / 10 ^ 16]
private abbrev mx0_ll_spk0_miss_le_fo1 : Fin 5 → ℝ := ![
    4001 / 10 ^ 13, 4001 / 10 ^ 13, 4073 / 10 ^ 13, 577 / (5 * 10 ^ 10), 1 / 50000]
private abbrev mx0_ll_spk0_miss_le_fo2 : Fin 5 → ℝ := ![
    4001 / 10 ^ 13, 4001 / 10 ^ 13, 4001 / 10 ^ 13, 4001 / 10 ^ 13, 4001 / 10 ^ 13]
private abbrev mx0_ll_spk0_miss_le_fo12 : Fin 5 → ℝ := ![
    8001 / 10 ^ 18, 8001 / 10 ^ 18, 829 / 10 ^ 17, 2267 / (5 * 10 ^ 15), 4001 / 10 ^ 13]

private theorem mx0_ll_spk0_miss_le_prep :
    (∀ k : Fin 5, min epRtHost.load (epRtHost.longer expNegQuad ((k.val :
    ℝ) * ((3 / 5) / 4))) ≤ mx0_ll_spk0_miss_le_uR k) ∧ (∀ k : Fin 5, scaledLonger 1 epWiredLink expNegQuad ((k.val :
    ℝ) * ((3 / 5) / 4)) ≤ mx0_ll_spk0_miss_le_vR k) ∧ (∀ k : Fin 5, abelConvAt mx0_ll_spk0_miss_le_uR mx0_ll_spk0_miss_le_vR k ≤ mx0_ll_spk0_miss_le_rR k) ∧ (∀ k : Fin 5, epTwiceCramer epWiredOut expNegQuad (max 0 (3 / 5 - (k.val :
    ℝ) * ((3 / 5) / 4))) ≤ mx0_ll_spk0_miss_le_fo1 k) ∧ (∀ k : Fin 5, epTwiceCramer epWiredOut expNegQuad (max 0 (2 * (3 / 5) - (k.val :
    ℝ) * ((3 / 5) / 4))) ≤ mx0_ll_spk0_miss_le_fo2 k) ∧ (∀ k : Fin 5, epThreeCramer epWiredOut expNegQuad (max 0 (3 / 5 - (k.val :
    ℝ) * ((3 / 5) / 4))) (max 0 (3 / 5 - (k.val :
    ℝ) * ((3 / 5) / 4))) (max 0 (2 * (3 / 5) - (k.val : ℝ) * ((3 / 5) / 4))) ≤ mx0_ll_spk0_miss_le_fo12 k) := by
  let uR : Fin 5 → ℝ := mx0_ll_spk0_miss_le_uR
  let vR : Fin 5 → ℝ := mx0_ll_spk0_miss_le_vR
  let rR : Fin 5 → ℝ := mx0_ll_spk0_miss_le_rR
  have huR : ∀ k : Fin 5, min epRtHost.load (epRtHost.longer expNegQuad ((k.val :
    ℝ) * ((3 / 5) / 4))) ≤ uR k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost uR
    · ml1 epRtHost_valid epRtHost uR, 16993 / 10 ^ 9, 68647 / 10 ^ 9
    · ml1 epRtHost_valid epRtHost uR, 447 / (25 * 10 ^ 8), 79477 / 10 ^ 11
    · ml1 epRtHost_valid epRtHost uR, 5721 / (5 * 10 ^ 11), 52209 / 10 ^ 12
    · ml1 epRtHost_valid epRtHost uR, 7971 / (5 * 10 ^ 12), 3681 / (5 * 10 ^ 11)
  have hvR : ∀ k : Fin 5, scaledLonger 1 epWiredLink expNegQuad ((k.val :
    ℝ) * ((3 / 5) / 4)) ≤ vR k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink vR
    · sl1 epWiredLink_valid epWiredLink vR, 15347 / 10 ^ 5, 4803 / 25000
    · sl1 epWiredLink_valid epWiredLink vR, 12219 / (5 * 10 ^ 5), 9407 / 250000
    · sl1 epWiredLink_valid epWiredLink vR, 9087 / (2 * 10 ^ 6), 81251 / 10 ^ 7
    · sl1 epWiredLink_valid epWiredLink vR, 10543 / 10 ^ 7, 323 / 156250
  have hstepR : ∀ k : Fin 5, abelConvAt uR vR k ≤ rR k := by abel5 uR vR rR
  mkB0 hoB_0 ho2_0 epWiredOut, 0, 1 / 50000, 1 / 50000
  mkB1 hoB_1 ho2_1 epWiredOut_valid epWiredOut, 3 / 20, 5567 / (5 * 10 ^ 11), 5767 / (5 * 10 ^ 11),
    111 / 10 ^ 10, 99997 / 10 ^ 5, 1157 / 6250, 15347 / 10 ^ 5, 3701 / 20000
  mkB1 hoB_2 ho2_2 epWiredOut_valid epWiredOut, 3 / 10, 72277 / 10 ^ 16, 40723 / 10 ^ 14,
    35697 / (5 * 10 ^ 15), 99993 / 10 ^ 5, 35019 / 10 ^ 6, 12219 / (5 * 10 ^ 5), 8749 / 250000
  mkB1 hoB_3 ho2_3 epWiredOut_valid epWiredOut, 9 / 20, 43981 / (5 * 10 ^ 18), 40001 / 10 ^ 14,
    21337 / (25 * 10 ^ 17), 99989 / 10 ^ 5, 14733 / (2 * 10 ^ 6), 9087 / (2 * 10 ^ 6), 23 / 3125
  mkB1 hoB_4 ho2_4 epWiredOut_valid epWiredOut, 3 / 5, 26129 / 10 ^ 21, 40001 / 10 ^ 14,
    24757 / 10 ^ 21, 49993 / 50000, 144 / 78125, 10543 / 10 ^ 7, 18413 / 10 ^ 7
  mkB1 hoB_5 ho2_5 epWiredOut_valid epWiredOut, 3 / 4, 4453 / (25 * 10 ^ 21), 40001 / 10 ^ 14,
    16443 / 10 ^ 23, 49991 / 50000, 55073 / 10 ^ 8, 6019 / (2 * 10 ^ 7), 55011 / 10 ^ 8
  mkB1 hoB_6 ho2_6 epWiredOut_valid epWiredOut, 9 / 10, 23959 / 10 ^ 25, 40001 / 10 ^ 14,
    10771 / (5 * 10 ^ 24), 49989 / 50000, 9589 / (5 * 10 ^ 7), 10181 / 10 ^ 8, 3831 / (2 * 10 ^ 7)
  mkB1 hoB_7 ho2_7 epWiredOut_valid epWiredOut, 21 / 20, 11049 / (2 * 10 ^ 26), 40001 / 10 ^ 14,
    12099 / (25 * 10 ^ 25), 49987 / 50000, 75703 / 10 ^ 9, 19707 / (5 * 10 ^ 8), 7561 / 10 ^ 8
  mkB1 hoB_8 ho2_8 epWiredOut_valid epWiredOut, 6 / 5, 153 / (78125 * 10 ^ 21), 40001 / 10 ^ 14,
    669 / (4 * 10 ^ 26), 99971 / 10 ^ 5, 33091 / 10 ^ 9, 16993 / 10 ^ 9, 33049 / 10 ^ 9
  let fo1 : Fin 5 → ℝ := mx0_ll_spk0_miss_le_fo1
  let fo2 : Fin 5 → ℝ := mx0_ll_spk0_miss_le_fo2
  let fo12 : Fin 5 → ℝ := mx0_ll_spk0_miss_le_fo12
  have hfo1_ge : ∀ k : Fin 5, epTwiceCramer epWiredOut expNegQuad (max 0 (3 / 5 - (k.val :
    ℝ) * ((3 / 5) / 4))) ≤ fo1 k := by
    lk5_all fo1 ho2_4 ho2_3 ho2_2 ho2_1 ho2_0
  have hfo2_ge : ∀ k : Fin 5, epTwiceCramer epWiredOut expNegQuad (max 0 (2 * (3 / 5) - (k.val :
    ℝ) * ((3 / 5) / 4))) ≤ fo2 k := by
    lk5_all fo2 ho2_8 ho2_7 ho2_6 ho2_5 ho2_4
  have hfo12_ge : ∀ k : Fin 5, epThreeCramer epWiredOut expNegQuad (max 0 (3 / 5 - (k.val :
    ℝ) * ((3 / 5) / 4))) (max 0 (3 / 5 - (k.val :
    ℝ) * ((3 / 5) / 4))) (max 0 (2 * (3 / 5) - (k.val : ℝ) * ((3 / 5) / 4))) ≤ fo12 k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · ep3_fin5 epWiredOut_valid epWiredOut fo12 ho2_8 hoB_8 hoB_4
    · ep3_fin5 epWiredOut_valid epWiredOut fo12 ho2_7 hoB_7 hoB_3
    · ep3_fin5 epWiredOut_valid epWiredOut fo12 ho2_6 hoB_6 hoB_2
    · ep3_fin5 epWiredOut_valid epWiredOut fo12 ho2_5 hoB_5 hoB_1
    · ep3_fin5 epWiredOut_valid epWiredOut fo12 ho2_4 hoB_4 hoB_0
  exact ⟨huR, hvR, hstepR, hfo1_ge, hfo2_ge, hfo12_ge⟩

private theorem mx0_ll_spk0_miss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD :
      Prior mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) P D)
    {ι : Type*} {st : ι → Time} {sq : ι → ℕ} {sym : Fin (4 + 2) → ι}
    {ℓ : Fin (4 + 2)} {att : ℕ → ι} {tCap : Time} {missed : Set Ω}
    (hsch :
      EvalLinkSchedule mixedSpeakerWifi 0 (piecewiseGrid5 ⟨82,
      by decide⟩) 3 (3 / 5) st sq sym ℓ att tCap D missed) :
    P missed ≤ ENNReal.ofReal (1187 / (125 * 10 ^ 15)) := by
  let uR := mx0_ll_spk0_miss_le_uR
  let vR := mx0_ll_spk0_miss_le_vR
  let rR := mx0_ll_spk0_miss_le_rR
  let fo1 := mx0_ll_spk0_miss_le_fo1
  let fo2 := mx0_ll_spk0_miss_le_fo2
  let fo12 := mx0_ll_spk0_miss_le_fo12
  obtain ⟨huR, hvR, hstepR, hfo1_ge, hfo2_ge, hfo12_ge⟩ := mx0_ll_spk0_miss_le_prep
  exact
    evalK3_zeroBurst_miss_le hD (mixed0_delaySpecs) (mixed0_linkEpisodes)
      (by norm_num [mixed0_linkEpisodes, epWiredOut, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean]) (by rfl) hsch (Dnet := 2647 / 1920)
      (by rw [evalSpeakerOverhead_zero]; norm_num [piecewiseGrid5]) (by norm_num)
      (hDsym := (fun j' => mx0_ll_s0_dsym hD _ _)) (hD0 := (mx0_ll_s0_d0 hD _ _))
      (hD1 := (mx0_ll_s0_d1 hD _ _)) (hD2 := (mx0_ll_s0_d2 hD _ _))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (uR := uR) (vR := vR) (rR := rR) (fo1 := fo1) (fo2 := fo2) (fo12 := fo12)
      (by fin5_p uR) (by fin5_p vR) (by fin5_p vR) (by fin5_a vR) (by fin5_p rR) huR hvR hstepR
      (by norm_num [fo1]) (by fin5_m fo1) (by norm_num [fo1, mixed0_linkEpisodes, epWiredOut,
        TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]) hfo1_ge
      (by norm_num [fo2]) (by fin5_m fo2) (by norm_num [fo2, mixed0_linkEpisodes, epWiredOut,
        TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]) hfo2_ge
      (by norm_num [fo12]) (by fin5_m fo12) (by norm_num [fo12, mixed0_linkEpisodes, epWiredOut,
        TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]) hfo12_ge
      (pL01 := 2001 / (5 * 10 ^ 12)) (pL02 := 2001 / (5 * 10 ^ 12)) (pL012 := 4001 / (5 * 10 ^ 17))
      (pL01D2 := 429 / (2 * 10 ^ 18)) (pL02D1 := 1683 / (5 * 10 ^ 24)) (pL12D0 := 27 / 10 ^ 29)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (abelRelBound_fin5_le (by norm_num [rR, fo1, mixed0_linkEpisodes, epWiredOut,
        TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
      (abelRelBound_fin5_le (by norm_num [rR, fo2, mixed0_linkEpisodes, epWiredOut,
        TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
      (abelRelBound_fin5_le (by norm_num [rR, fo12, mixed0_linkEpisodes, epWiredOut,
        TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
      (abelRelBound_fin5_le (by norm_num [rR, fo1, mixed0_linkEpisodes, epWiredOut,
        TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
      (abelRelBound_fin5_le (by norm_num [rR, fo2, mixed0_linkEpisodes, epWiredOut,
        TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
      (abelRelBound_fin5_le (by norm_num [rR, fo1, mixed0_linkEpisodes, epWiredOut,
        TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
      (by norm_num [fecArqK3MissBound, pairSelect, mixedSpeakerWifi, RegimeLayout.link, RegimeLayout.told,
        mkRegimeTold, wiredLink, asymLink, mixed0_linkEpisodes, epWiredOut, epZero, epWifiStorm,
        TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean])

private theorem mx1_ll_s1_dsym {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) P D)
    (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember mixedSpeakerWifi) (D ω) 0
        (mixedSpeakerWifi.told.host 1) t q (13139 / 9600 - 4 / 125)} ≤ ENNReal.ofReal (257 /
          (3125 * 10 ^ 6)) := by
  have hne : (0 : Fin 3) ≠ mixedSpeakerWifi.told.host 1 := by decide
  have hrtt : (mkRegimeMember mixedSpeakerWifi).roundTrip 0 (mixedSpeakerWifi.told.host 1)
      = 1 / 125 := rfl
  have hcc :
    (mkRegimeMember mixedSpeakerWifi).channelCoupling 0 (mixedSpeakerWifi.told.host 1) = 1 := by
    norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold, incidentTo]
  have hcf :
    (mkRegimeMember mixedSpeakerWifi).channelJitterFactor 0 (mixedSpeakerWifi.told.host 1) = 1 := by
    norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold, incidentTo]
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 221 / 10 ^ 30, 3 / (16 * 10 ^ 35), 1417 / (5 * 10 ^ 43), 509 / (5 * 10 ^ 46),
    529 / (25 * 10 ^ 48), 1347 / 10 ^ 52]
  let v₂ : Fin 7 → ℝ := ![
    1 / 100, 1861 / 10 ^ 7, 1763 / (5 * 10 ^ 8), 1543 / (2 * 10 ^ 10), 529 / (25 * 10 ^ 10),
    1867 / (25 * 10 ^ 12), 3349 / 10 ^ 15]
  let u₂ : Fin 7 → ℝ := ![
    1001 / 10 ^ 5, 931 / (5 * 10 ^ 6), 441 / (125 * 10 ^ 6), 3859 / (5 * 10 ^ 10), 2117 / 10 ^ 12,
    747 / 10 ^ 13, 67 / (2 * 10 ^ 13)]
  let v₄ : Fin 7 → ℝ := ![
    1 / 100, 87 / 62500, 1861 / 10 ^ 7, 253 / 10 ^ 7, 1763 / (5 * 10 ^ 8), 1273 / (25 * 10 ^ 8),
    1543 / (2 * 10 ^ 10)]
  let u₄ : Fin 7 → ℝ := ![
    1991 / 10 ^ 5, 1663 / 10 ^ 6, 2033 / 10 ^ 7, 109 / (4 * 10 ^ 6), 3781 / 10 ^ 9, 5443 / 10 ^ 10,
    4107 / (5 * 10 ^ 10)]
  have hu₁ : ∀ k :
    Fin 7,
    min (mixed1_delaySpecs).hostTx.load ((mixed1_delaySpecs).hostTx.longer expNegQuad ((k.val :
    ℝ) * (450761 / 2200320))) ≤ u₁ k := by
    dsimp only [mixed1_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 4523 / (2 * 10 ^ 9), 96461 / 10 ^ 10
    · ml1 epRtHost_valid epRtHost u₁, 10841 / (5 * 10 ^ 11), 98447 / 10 ^ 12
    · ml1 epRtHost_valid epRtHost u₁, 3379 / (25 * 10 ^ 11), 62467 / 10 ^ 13
    · ml1 epRtHost_valid epRtHost u₁, 18601 / 10 ^ 14, 86691 / 10 ^ 14
    · ml1 epRtHost_valid epRtHost u₁, 993 / (25 * 10 ^ 12), 18601 / 10 ^ 14
    · ml1 epRtHost_valid epRtHost u₁, 5609 / (5 * 10 ^ 14), 527 / 10 ^ 13
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (mixed1_delaySpecs).linkPause expNegQuad ((k.val :
    ℝ) * (450761 / 2200320)) ≤ v₂ k := by
    dsimp only [mixed1_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWifiLink v₂
    · sl1 epWifiLink_valid epWifiLink v₂, 7181 / 20000, 11017 / 25000
    · sl1 epWifiLink_valid epWifiLink v₂, 3227 / 25000, 9713 / 50000
    · sl1 epWifiLink_valid epWifiLink v₂, 23461 / (5 * 10 ^ 5), 21477 / 250000
    · sl1 epWifiLink_valid epWifiLink v₂, 8813 / (5 * 10 ^ 5), 19223 / (5 * 10 ^ 5)
    · sl1 epWifiLink_valid epWifiLink v₂, 699 / 10 ^ 5, 8813 / (5 * 10 ^ 5)
    · sl1 epWifiLink_valid epWifiLink v₂, 5921 / (2 * 10 ^ 6), 83679 / 10 ^ 7
  have hv₄ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember mixedSpeakerWifi).channelCoupling 0
    (mixedSpeakerWifi.told.host 1)) (mixed1_delaySpecs).channelStorm expNegQuad ((k.val :
    ℝ) * (450761 / 2200320)) ≤ v₄ k := by
    rw [hcc]; dsimp only [mixed1_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWifiStorm v₄
    · sl1 epWifiStorm_valid epWifiStorm v₄, 59921 / 10 ^ 5, 4149 / 6250
    · sl1 epWifiStorm_valid epWifiStorm v₄, 7181 / 20000, 11017 / 25000
    · sl1 epWifiStorm_valid epWifiStorm v₄, 21519 / 10 ^ 5, 5851 / 20000
    · sl1 epWifiStorm_valid epWifiStorm v₄, 3227 / 25000, 9713 / 50000
    · sl1 epWifiStorm_valid epWifiStorm v₄, 621 / 8000, 3227 / 25000
    · sl1 epWifiStorm_valid epWifiStorm v₄, 23461 / (5 * 10 ^ 5), 21477 / 250000
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (mixed1_delaySpecs).hostRx expNegQuad ((k.val :
    ℝ) * (450761 / 2200320)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep4 : ∀ k : Fin 7, abelConvAt u₂ v₄ k ≤ u₄ k := by abel7 u₂ v₄ u₄
  have hstep5 : abelConvAt u₄ u₁ (Fin.last 6) ≤ 1643 / (2 * 10 ^ 10) :=
    abelConvAt_last_fin7 (by norm_num [u₄, u₁])
  mkj hj00 mixed1_jitterRates, mixed1_jitterRates, 1, 450, 19 / 191, 1051 / 10 ^ 7,
    1219 / (5 * 10 ^ 16)
  mkj hj01 mixed1_jitterRates, mixed1_jitterRates, 2, 475 / 2, 19 / 191, 35969 / 10 ^ 7,
    439 / (5 * 10 ^ 10)
  exact obsDelay6_chanStorm_le hD hne (mixed1_delaySpecs) (mixed1_jitterRates)
    (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    fromHost]) (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    fromHost])
    (h := 450761 / 2200320) (B_jit := 19 / 191) (q_ep := 1643 / (2 * 10 ^ 10)) (q_jit :=
      8783 / 10 ^ 14) (θ₀₀ := 450) (θ₀₁ := 475 / 2)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p v₄) (by fin7_p v₄) (by fin7_a v₄) (by fin7_p u₄)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₄ hstep4 hv₅ hstep5
    (by norm_num [mixed1_jitterRates]) (by rw [hcf]; norm_num [mixed1_jitterRates])
    (by
      rw [hcf]; norm_num only
      have hl : (mixed1_delaySpecs).channelStorm.load = 1 / 100 := by
        norm_num [mixed1_delaySpecs, epWifiStorm, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      rw [hl]; linarith [hj00, hj01])
    (by norm_num) t q

private theorem mx1_ll_s1_d0 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) P D)
    (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember mixedSpeakerWifi) (D ω) 0
        (mixedSpeakerWifi.told.host 1) t q (13139 / 9600)} ≤ ENNReal.ofReal (789 /
          (125 * 10 ^ 8)) := by
  have hne : (0 : Fin 3) ≠ mixedSpeakerWifi.told.host 1 := by decide
  have hrtt : (mkRegimeMember mixedSpeakerWifi).roundTrip 0 (mixedSpeakerWifi.told.host 1)
      = 1 / 125 := rfl
  have hcc :
    (mkRegimeMember mixedSpeakerWifi).channelCoupling 0 (mixedSpeakerWifi.told.host 1) = 1 := by
    norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold, incidentTo]
  have hcf :
    (mkRegimeMember mixedSpeakerWifi).channelJitterFactor 0 (mixedSpeakerWifi.told.host 1) = 1 := by
    norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold, incidentTo]
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 1187 / 10 ^ 31, 9839 / 10 ^ 40, 1479 / 10 ^ 44, 5289 / 10 ^ 48, 1099 / 10 ^ 50,
    349 / (5 * 10 ^ 51)]
  let v₂ : Fin 7 → ℝ := ![
    1 / 100, 1691 / 10 ^ 7, 117 / (4 * 10 ^ 7), 5909 / 10 ^ 11, 1519 / 10 ^ 12,
    159 / (3125 * 10 ^ 9), 273 / (125 * 10 ^ 12)]
  let u₂ : Fin 7 → ℝ := ![
    1001 / 10 ^ 5, 423 / (25 * 10 ^ 5), 2927 / 10 ^ 9, 739 / (125 * 10 ^ 8), 19 / (125 * 10 ^ 8),
    509 / 10 ^ 13, 437 / (2 * 10 ^ 14)]
  let v₄ : Fin 7 → ℝ := ![
    1 / 100, 663 / (5 * 10 ^ 5), 1691 / 10 ^ 7, 1097 / (5 * 10 ^ 7), 117 / (4 * 10 ^ 7),
    1013 / (25 * 10 ^ 8), 5909 / 10 ^ 11]
  let u₄ : Fin 7 → ℝ := ![
    1991 / 10 ^ 5, 1581 / 10 ^ 6, 1851 / 10 ^ 7, 237 / 10 ^ 7, 1573 / (5 * 10 ^ 8), 4343 / 10 ^ 10,
    1261 / (2 * 10 ^ 10)]
  have hu₁ : ∀ k :
    Fin 7,
    min (mixed1_delaySpecs).hostTx.load ((mixed1_delaySpecs).hostTx.longer expNegQuad ((k.val :
    ℝ) * (2960239 / 14112000))) ≤ u₁ k := by
    dsimp only [mixed1_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 19357 / 10 ^ 10, 82833 / 10 ^ 10
    · ml1 epRtHost_valid epRtHost u₁, 3691 / (2 * 10 ^ 11), 83903 / 10 ^ 12
    · ml1 epRtHost_valid epRtHost u₁, 5743 / (5 * 10 ^ 12), 26563 / (5 * 10 ^ 12)
    · ml1 epRtHost_valid epRtHost u₁, 3159 / (2 * 10 ^ 13), 36827 / (5 * 10 ^ 13)
    · ml1 epRtHost_valid epRtHost u₁, 33713 / 10 ^ 15, 3159 / (2 * 10 ^ 13)
    · ml1 epRtHost_valid epRtHost u₁, 5949 / (625 * 10 ^ 12), 44733 / 10 ^ 15
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (mixed1_delaySpecs).linkPause expNegQuad ((k.val :
    ℝ) * (2960239 / 14112000)) ≤ v₂ k := by
    dsimp only [mixed1_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWifiLink v₂
    · sl1 epWifiLink_valid epWifiLink v₂, 7007 / 20000, 10803 / 25000
    · sl1 epWifiLink_valid epWifiLink v₂, 12293 / 10 ^ 5, 18679 / 10 ^ 5
    · sl1 epWifiLink_valid epWifiLink v₂, 21837 / (5 * 10 ^ 5), 81043 / 10 ^ 6
    · sl1 epWifiLink_valid epWifiLink v₂, 1609 / 10 ^ 5, 17817 / (5 * 10 ^ 5)
    · sl1 epWifiLink_valid epWifiLink v₂, 31421 / (5 * 10 ^ 6), 1609 / 10 ^ 5
    · sl1 epWifiLink_valid epWifiLink v₂, 13157 / (5 * 10 ^ 6), 37717 / (5 * 10 ^ 6)
  have hv₄ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember mixedSpeakerWifi).channelCoupling 0
    (mixedSpeakerWifi.told.host 1)) (mixed1_delaySpecs).channelStorm expNegQuad ((k.val :
    ℝ) * (2960239 / 14112000)) ≤ v₄ k := by
    rw [hcc]; dsimp only [mixed1_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWifiStorm v₄
    · sl1 epWifiStorm_valid epWifiStorm v₄, 5919 / 10000, 8217 / 12500
    · sl1 epWifiStorm_valid epWifiStorm v₄, 7007 / 20000, 10803 / 25000
    · sl1 epWifiStorm_valid epWifiStorm v₄, 10371 / 50000, 28407 / 10 ^ 5
    · sl1 epWifiStorm_valid epWifiStorm v₄, 12293 / 10 ^ 5, 18679 / 10 ^ 5
    · sl1 epWifiStorm_valid epWifiStorm v₄, 3653 / 50000, 12293 / 10 ^ 5
    · sl1 epWifiStorm_valid epWifiStorm v₄, 21837 / (5 * 10 ^ 5), 81043 / 10 ^ 6
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (mixed1_delaySpecs).hostRx expNegQuad ((k.val :
    ℝ) * (2960239 / 14112000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep4 : ∀ k : Fin 7, abelConvAt u₂ v₄ k ≤ u₄ k := by abel7 u₂ v₄ u₄
  have hstep5 : abelConvAt u₄ u₁ (Fin.last 6) ≤ 3153 / (5 * 10 ^ 10) :=
    abelConvAt_last_fin7 (by norm_num [u₄, u₁])
  mkj hj00 mixed1_jitterRates, mixed1_jitterRates, 1, 450, 5 / 49, 45019 / (5 * 10 ^ 8),
    657 / (5 * 10 ^ 16)
  mkj hj01 mixed1_jitterRates, mixed1_jitterRates, 2, 475 / 2, 5 / 49, 15883 / (5 * 10 ^ 6),
    5341 / 10 ^ 12
  exact obsDelay6_chanStorm_le hD hne (mixed1_delaySpecs) (mixed1_jitterRates)
    (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    fromHost]) (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    fromHost])
    (h := 2960239 / 14112000) (B_jit := 5 / 49) (q_ep := 3153 / (5 * 10 ^ 10)) (q_jit :=
      5343 / 10 ^ 14) (θ₀₀ := 450) (θ₀₁ := 475 / 2)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p v₄) (by fin7_p v₄) (by fin7_a v₄) (by fin7_p u₄)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₄ hstep4 hv₅ hstep5
    (by norm_num [mixed1_jitterRates]) (by rw [hcf]; norm_num [mixed1_jitterRates])
    (by
      rw [hcf]; norm_num only
      have hl : (mixed1_delaySpecs).channelStorm.load = 1 / 100 := by
        norm_num [mixed1_delaySpecs, epWifiStorm, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      rw [hl]; linarith [hj00, hj01])
    (by norm_num) t q

private theorem mx1_ll_s1_d1 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) P D)
    (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember mixedSpeakerWifi) (D ω) 0
        (mixedSpeakerWifi.told.host 1) t q (13139 / 9600 - 3 / 5)} ≤ ENNReal.ofReal (1179 / 10 ^ 8) := by
  have hne : (0 : Fin 3) ≠ mixedSpeakerWifi.told.host 1 := by decide
  have hrtt : (mkRegimeMember mixedSpeakerWifi).roundTrip 0 (mixedSpeakerWifi.told.host 1)
      = 1 / 125 := rfl
  have hcc :
    (mkRegimeMember mixedSpeakerWifi).channelCoupling 0 (mixedSpeakerWifi.told.host 1) = 1 := by
    norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold, incidentTo]
  have hcf :
    (mkRegimeMember mixedSpeakerWifi).channelJitterFactor 0 (mixedSpeakerWifi.told.host 1) = 1 := by
    norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold, incidentTo]
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 3279 / 10 ^ 25, 6209 / 10 ^ 33, 587 / (5 * 10 ^ 36), 73 / (15625 * 10 ^ 35),
    129 / (125 * 10 ^ 40), 341 / (5 * 10 ^ 44)]
  let v₂ : Fin 7 → ℝ := ![
    1 / 100, 1039 / 10 ^ 6, 521 / (5 * 10 ^ 6), 1071 / 10 ^ 8, 1143 / 10 ^ 9, 1291 / 10 ^ 10,
    1567 / 10 ^ 11]
  let u₂ : Fin 7 → ℝ := ![
    1001 / 10 ^ 5, 13 / 12500, 1043 / 10 ^ 7, 67 / 6250000, 143 / (125 * 10 ^ 6),
    323 / (25 * 10 ^ 8), 49 / (3125 * 10 ^ 6)]
  let v₄ : Fin 7 → ℝ := ![
    1 / 100, 1651 / (5 * 10 ^ 5), 1039 / 10 ^ 6, 3281 / 10 ^ 7, 521 / (5 * 10 ^ 6),
    1663 / (5 * 10 ^ 7), 1071 / 10 ^ 8]
  let u₄ : Fin 7 → ℝ := ![
    1991 / 10 ^ 5, 4399 / 10 ^ 6, 293 / 250000, 3489 / 10 ^ 7, 1087 / 10 ^ 7, 861 / (25 * 10 ^ 6),
    553 / (5 * 10 ^ 7)]
  have hu₁ : ∀ k :
    Fin 7,
    min (mixed1_delaySpecs).hostTx.load ((mixed1_delaySpecs).hostTx.longer expNegQuad ((k.val :
    ℝ) * (6518623 / 55584000))) ≤ u₁ k := by
    dsimp only [mixed1_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 79027 / 10 ^ 9, 7491 / (25 * 10 ^ 6)
    · ml1 epRtHost_valid epRtHost u₁, 18513 / (2 * 10 ^ 10), 20083 / (5 * 10 ^ 9)
    · ml1 epRtHost_valid epRtHost u₁, 30499 / (5 * 10 ^ 11), 27439 / 10 ^ 11
    · ml1 epRtHost_valid epRtHost u₁, 86137 / 10 ^ 13, 39383 / 10 ^ 12
    · ml1 epRtHost_valid epRtHost u₁, 4667 / (25 * 10 ^ 11), 86137 / 10 ^ 13
    · ml1 epRtHost_valid epRtHost u₁, 5323 / 10 ^ 13, 6177 / (25 * 10 ^ 11)
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (mixed1_delaySpecs).linkPause expNegQuad ((k.val :
    ℝ) * (6518623 / 55584000)) ≤ v₂ k := by
    dsimp only [mixed1_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWifiLink v₂
    · sl1 epWifiLink_valid epWifiLink v₂, 11127 / 20000, 62557 / 10 ^ 5
    · sl1 epWifiLink_valid epWifiLink v₂, 30953 / 10 ^ 5, 19567 / 50000
    · sl1 epWifiLink_valid epWifiLink v₂, 4307 / 25000, 24483 / 10 ^ 5
    · sl1 epWifiLink_valid epWifiLink v₂, 96079 / 10 ^ 6, 7663 / 50000
    · sl1 epWifiLink_valid epWifiLink v₂, 53863 / 10 ^ 6, 96079 / 10 ^ 6
    · sl1 epWifiLink_valid epWifiLink v₂, 3811 / 125000, 12087 / (2 * 10 ^ 5)
  have hv₄ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember mixedSpeakerWifi).channelCoupling 0
    (mixedSpeakerWifi.told.host 1)) (mixed1_delaySpecs).channelStorm expNegQuad ((k.val :
    ℝ) * (6518623 / 55584000)) ≤ v₄ k := by
    rw [hcc]; dsimp only [mixed1_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWifiStorm v₄
    · sl1 epWifiStorm_valid epWifiStorm v₄, 74589 / 10 ^ 5, 79093 / 10 ^ 5
    · sl1 epWifiStorm_valid epWifiStorm v₄, 11127 / 20000, 62557 / 10 ^ 5
    · sl1 epWifiStorm_valid epWifiStorm v₄, 41497 / 10 ^ 5, 24739 / 50000
    · sl1 epWifiStorm_valid epWifiStorm v₄, 30953 / 10 ^ 5, 19567 / 50000
    · sl1 epWifiStorm_valid epWifiStorm v₄, 2309 / 10000, 30953 / 10 ^ 5
    · sl1 epWifiStorm_valid epWifiStorm v₄, 4307 / 25000, 24483 / 10 ^ 5
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (mixed1_delaySpecs).hostRx expNegQuad ((k.val :
    ℝ) * (6518623 / 55584000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep4 : ∀ k : Fin 7, abelConvAt u₂ v₄ k ≤ u₄ k := by abel7 u₂ v₄ u₄
  have hstep5 : abelConvAt u₄ u₁ (Fin.last 6) ≤ 1107 / 10 ^ 8 :=
    abelConvAt_last_fin7 (by norm_num [u₄, u₁])
  mkj hj00 mixed1_jitterRates, mixed1_jitterRates, 1, 450, 11 / 193, 23949 / 10 ^ 7, 6573 / 10 ^ 12
  mkj hj01 mixed1_jitterRates, mixed1_jitterRates, 2, 225, 11 / 193, 41221 / 10 ^ 6, 7093 / 10 ^ 8
  exact obsDelay6_chanStorm_le hD hne (mixed1_delaySpecs) (mixed1_jitterRates)
    (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    fromHost]) (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    fromHost])
    (h := 6518623 / 55584000) (B_jit := 11 / 193) (q_ep := 1107 / 10 ^ 8) (q_jit :=
      7159 / 10 ^ 10) (θ₀₀ := 450) (θ₀₁ := 225)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p v₄) (by fin7_p v₄) (by fin7_a v₄) (by fin7_p u₄)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₄ hstep4 hv₅ hstep5
    (by norm_num [mixed1_jitterRates]) (by rw [hcf]; norm_num [mixed1_jitterRates])
    (by
      rw [hcf]; norm_num only
      have hl : (mixed1_delaySpecs).channelStorm.load = 1 / 100 := by
        norm_num [mixed1_delaySpecs, epWifiStorm, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      rw [hl]; linarith [hj00, hj01])
    (by norm_num) t q

private theorem mx1_ll_s1_d2 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) P D)
    (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember mixedSpeakerWifi) (D ω) 0
        (mixedSpeakerWifi.told.host 1) t q (13139 / 9600 - 2 * (3 / 5))} ≤ ENNReal.ofReal (2043 / (5 * 10 ^ 5)) :=
          by
  have hne : (0 : Fin 3) ≠ mixedSpeakerWifi.told.host 1 := by decide
  have hrtt : (mkRegimeMember mixedSpeakerWifi).roundTrip 0 (mixedSpeakerWifi.told.host 1)
      = 1 / 125 := rfl
  have hcc :
    (mkRegimeMember mixedSpeakerWifi).channelCoupling 0 (mixedSpeakerWifi.told.host 1) = 1 := by
    norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold, incidentTo]
  have hcf :
    (mkRegimeMember mixedSpeakerWifi).channelJitterFactor 0 (mixedSpeakerWifi.told.host 1) = 1 := by
    norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold, incidentTo]
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 1591 / 10 ^ 12, 501 / (125 * 10 ^ 13), 1307 / (5 * 10 ^ 18), 5387 / 10 ^ 22,
    2937 / 10 ^ 24, 3401 / 10 ^ 26]
  let v₂ : Fin 7 → ℝ := ![
    1 / 100, 6889 / 10 ^ 6, 451 / 10 ^ 5, 1477 / (5 * 10 ^ 5), 387 / (2 * 10 ^ 5), 1269 / 10 ^ 6,
    4159 / (5 * 10 ^ 6)]
  let u₂ : Fin 7 → ℝ := ![
    1001 / 10 ^ 5, 689 / 10 ^ 5, 4511 / 10 ^ 6, 591 / (2 * 10 ^ 5), 121 / 62500, 127 / 10 ^ 5,
    8319 / 10 ^ 7]
  let v₄ : Fin 7 → ℝ := ![
    1 / 100, 2129 / 250000, 6889 / 10 ^ 6, 5573 / 10 ^ 6, 451 / 10 ^ 5, 3649 / 10 ^ 6,
    1477 / (5 * 10 ^ 5)]
  let u₄ : Fin 7 → ℝ := ![
    1991 / 10 ^ 5, 48 / 3125, 1139 / 10 ^ 5, 853 / 10 ^ 5, 6459 / 10 ^ 6, 617 / 125000,
    761 / (2 * 10 ^ 5)]
  have hu₁ : ∀ k :
    Fin 7,
    min (mixed1_delaySpecs).hostTx.load ((mixed1_delaySpecs).hostTx.longer expNegQuad ((k.val :
    ℝ) * (1153957 / 53856000))) ≤ u₁ k := by
    dsimp only [mixed1_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 5877 / 50000, 901 / 5000
    · ml1 epRtHost_valid epRtHost u₁, 2961 / (2 * 10 ^ 5), 8311 / 250000
    · ml1 epRtHost_valid epRtHost u₁, 23647 / 10 ^ 7, 68641 / 10 ^ 7
    · ml1 epRtHost_valid epRtHost u₁, 25177 / (5 * 10 ^ 7), 679 / (4 * 10 ^ 5)
    · ml1 epRtHost_valid epRtHost u₁, 547 / (4 * 10 ^ 6), 25177 / (5 * 10 ^ 7)
    · ml1 epRtHost_valid epRtHost u₁, 44839 / 10 ^ 9, 8727 / (5 * 10 ^ 7)
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (mixed1_delaySpecs).linkPause expNegQuad ((k.val :
    ℝ) * (1153957 / 53856000)) ≤ v₂ k := by
    dsimp only [mixed1_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWifiLink v₂
    · sl1 epWifiLink_valid epWifiLink v₂, 89841 / 10 ^ 5, 91787 / 10 ^ 5
    · sl1 epWifiLink_valid epWifiLink v₂, 40357 / 50000, 10531 / 12500
    · sl1 epWifiLink_valid epWifiLink v₂, 36257 / 50000, 4833 / 6250
    · sl1 epWifiLink_valid epWifiLink v₂, 65147 / 10 ^ 5, 70977 / 10 ^ 5
    · sl1 epWifiLink_valid epWifiLink v₂, 1829 / 3125, 65147 / 10 ^ 5
    · sl1 epWifiLink_valid epWifiLink v₂, 26291 / 50000, 14949 / 25000
  have hv₄ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember mixedSpeakerWifi).channelCoupling 0
    (mixedSpeakerWifi.told.host 1)) (mixed1_delaySpecs).channelStorm expNegQuad ((k.val :
    ℝ) * (1153957 / 53856000)) ≤ v₄ k := by
    rw [hcc]; dsimp only [mixed1_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWifiStorm v₄
    · sl1 epWifiStorm_valid epWifiStorm v₄, 18957 / 20000, 47903 / 50000
    · sl1 epWifiStorm_valid epWifiStorm v₄, 89841 / 10 ^ 5, 91787 / 10 ^ 5
    · sl1 epWifiStorm_valid epWifiStorm v₄, 17031 / 20000, 87937 / 10 ^ 5
    · sl1 epWifiStorm_valid epWifiStorm v₄, 40357 / 50000, 10531 / 12500
    · sl1 epWifiStorm_valid epWifiStorm v₄, 9563 / 12500, 40357 / 50000
    · sl1 epWifiStorm_valid epWifiStorm v₄, 36257 / 50000, 4833 / 6250
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (mixed1_delaySpecs).hostRx expNegQuad ((k.val :
    ℝ) * (1153957 / 53856000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep4 : ∀ k : Fin 7, abelConvAt u₂ v₄ k ≤ u₄ k := by abel7 u₂ v₄ u₄
  have hstep5 : abelConvAt u₄ u₁ (Fin.last 6) ≤ 1903 / (5 * 10 ^ 5) :=
    abelConvAt_last_fin7 (by norm_num [u₄, u₁])
  mkj hj00 mixed1_jitterRates, mixed1_jitterRates, 1, 425, 6 / 187, 4233 / 125000, 1111 / 10 ^ 7
  mkj hj01 mixed1_jitterRates, mixed1_jitterRates, 2, 425 / 2, 6 / 187, 18193 / 10 ^ 5, 337 / 20000
  exact obsDelay6_chanStorm_le hD hne (mixed1_delaySpecs) (mixed1_jitterRates)
    (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    fromHost]) (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    fromHost])
    (h := 1153957 / 53856000) (B_jit := 6 / 187) (q_ep := 1903 / (5 * 10 ^ 5)) (q_jit :=
      699 / (25 * 10 ^ 5)) (θ₀₀ := 425) (θ₀₁ := 425 / 2)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p v₄) (by fin7_p v₄) (by fin7_a v₄) (by fin7_p u₄)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₄ hstep4 hv₅ hstep5
    (by norm_num [mixed1_jitterRates]) (by rw [hcf]; norm_num [mixed1_jitterRates])
    (by
      rw [hcf]; norm_num only
      have hl : (mixed1_delaySpecs).channelStorm.load = 1 / 100 := by
        norm_num [mixed1_delaySpecs, epWifiStorm, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      rw [hl]; linarith [hj00, hj01])
    (by norm_num) t q

private theorem mx1_ll_spk1_miss_le_ho_cramer :
    epBusyCramer epWifiOut expNegQuad (0) ≤ 3 / 400 ∧
    epTwiceCramer epWifiOut expNegQuad (0) ≤ 3 / 400 ∧
    epBusyCramer epWifiOut expNegQuad (3 / 20) ≤ 14919 / (5 * 10 ^ 6) ∧
    epTwiceCramer epWifiOut expNegQuad (3 / 20) ≤ 30401 / 10 ^ 7 ∧
    epBusyCramer epWifiOut expNegQuad (3 / 10) ≤ 5861 / (5 * 10 ^ 6) ∧
    epTwiceCramer epWifiOut expNegQuad (3 / 10) ≤ 2457 / (2 * 10 ^ 6) ∧
    epBusyCramer epWifiOut expNegQuad (9 / 20) ≤ 47291 / 10 ^ 8 ∧
    epTwiceCramer epWifiOut expNegQuad (9 / 20) ≤ 13229 / (25 * 10 ^ 6) ∧
    epBusyCramer epWifiOut expNegQuad (3 / 5) ≤ 4917 / (25 * 10 ^ 6) ∧
    epTwiceCramer epWifiOut expNegQuad (3 / 5) ≤ 25293 / 10 ^ 8 ∧
    epBusyCramer epWifiOut expNegQuad (3 / 4) ≤ 84451 / 10 ^ 9 ∧
    epTwiceCramer epWifiOut expNegQuad (3 / 4) ≤ 14071 / 10 ^ 8 ∧
    epBusyCramer epWifiOut expNegQuad (9 / 10) ≤ 1497 / (4 * 10 ^ 7) ∧
    epTwiceCramer epWifiOut expNegQuad (9 / 10) ≤ 3747 / (4 * 10 ^ 7) ∧
    epBusyCramer epWifiOut expNegQuad (21 / 20) ≤ 17069 / 10 ^ 9 ∧
    epTwiceCramer epWifiOut expNegQuad (21 / 20) ≤ 73319 / 10 ^ 9 ∧
    epBusyCramer epWifiOut expNegQuad (6 / 5) ≤ 4987 / (625 * 10 ^ 6) ∧
    epTwiceCramer epWifiOut expNegQuad (6 / 5) ≤ 6423 / 10 ^ 8 := by
  mkB0 hoB_0 ho2_0 epWifiOut, 0, 3 / 400, 3 / 400
  mkB1 hoB_1 ho2_1 epWifiOut_valid epWifiOut, 3 / 20, 14919 / (5 * 10 ^ 6), 30401 / 10 ^ 7,
    14403 / (5 * 10 ^ 6), 99813 / 10 ^ 5, 82833 / 10 ^ 5, 77881 / 10 ^ 5, 20571 / 25000
  mkB1 hoB_2 ho2_2 epWifiOut_valid epWifiOut, 3 / 10, 5861 / (5 * 10 ^ 6), 2457 / (2 * 10 ^ 6),
    2677 / (25 * 10 ^ 5), 49813 / 50000, 17153 / 25000, 30327 / 50000, 33853 / 50000
  mkB1 hoB_3 ho2_3 epWifiOut_valid epWifiOut, 9 / 20, 47291 / 10 ^ 8, 13229 / (25 * 10 ^ 6),
    9973 / (25 * 10 ^ 6), 1243 / 1250, 56833 / 10 ^ 5, 47237 / 10 ^ 5, 55711 / 10 ^ 5
  mkB1 hoB_4 ho2_4 epWifiOut_valid epWifiOut, 3 / 5, 4917 / (25 * 10 ^ 6), 25293 / 10 ^ 8,
    3727 / (25 * 10 ^ 6), 99253 / 10 ^ 5, 11769 / 25000, 36789 / 10 ^ 5, 45841 / 10 ^ 5
  mkB1 hoB_5 ho2_5 epWifiOut_valid epWifiOut, 3 / 4, 84451 / 10 ^ 9, 14071 / 10 ^ 8,
    1747 / 31250000, 99067 / 10 ^ 5, 7799 / 20000, 7163 / 25000, 943 / 2500
  mkB1 hoB_6 ho2_6 epWifiOut_valid epWifiOut, 9 / 10, 1497 / (4 * 10 ^ 7), 3747 / (4 * 10 ^ 7),
    21061 / 10 ^ 9, 49441 / 50000, 32301 / 10 ^ 5, 22317 / 10 ^ 5, 15519 / 50000
  mkB1 hoB_7 ho2_7 epWifiOut_valid epWifiOut, 21 / 20, 17069 / 10 ^ 9, 73319 / 10 ^ 9,
    4987 / (625 * 10 ^ 6), 98697 / 10 ^ 5, 26757 / 10 ^ 5, 8693 / 50000, 25541 / 10 ^ 5
  mkB1 hoB_8 ho2_8 epWifiOut_valid epWifiOut, 6 / 5, 4987 / (625 * 10 ^ 6), 6423 / 10 ^ 8,
    15221 / (5 * 10 ^ 9), 6157 / 6250, 11083 / 50000, 13549 / 10 ^ 5, 21019 / 10 ^ 5
  exact ⟨hoB_0, ho2_0, hoB_1, ho2_1, hoB_2, ho2_2, hoB_3, ho2_3, hoB_4, ho2_4, hoB_5, ho2_5, hoB_6, ho2_6, hoB_7, ho2_7, hoB_8, ho2_8⟩

private theorem mx1_ll_spk1_miss_le_hc_cramer :
    epBusyCramer epWifiStorm expNegQuad (0) ≤ 1 / 100 ∧
    epTwiceCramer epWifiStorm expNegQuad (0) ≤ 1 / 100 ∧
    epBusyCramer epWifiStorm expNegQuad (3 / 20) ≤ 26069 / 10 ^ 7 ∧
    epTwiceCramer epWifiStorm expNegQuad (3 / 20) ≤ 27069 / 10 ^ 7 ∧
    epBusyCramer epWifiStorm expNegQuad (3 / 10) ≤ 69103 / 10 ^ 8 ∧
    epTwiceCramer epWifiStorm expNegQuad (3 / 10) ≤ 79103 / 10 ^ 8 ∧
    epBusyCramer epWifiStorm expNegQuad (9 / 20) ≤ 19747 / 10 ^ 8 ∧
    epTwiceCramer epWifiStorm expNegQuad (9 / 20) ≤ 29747 / 10 ^ 8 ∧
    epBusyCramer epWifiStorm expNegQuad (3 / 5) ≤ 12097 / (2 * 10 ^ 8) ∧
    epTwiceCramer epWifiStorm expNegQuad (3 / 5) ≤ 16049 / 10 ^ 8 ∧
    epBusyCramer epWifiStorm expNegQuad (3 / 4) ≤ 19573 / 10 ^ 9 ∧
    epTwiceCramer epWifiStorm expNegQuad (3 / 4) ≤ 5979 / (5 * 10 ^ 7) ∧
    epBusyCramer epWifiStorm expNegQuad (9 / 10) ≤ 16439 / (25 * 10 ^ 8) ∧
    epTwiceCramer epWifiStorm expNegQuad (9 / 10) ≤ 5329 / (5 * 10 ^ 7) ∧
    epBusyCramer epWifiStorm expNegQuad (21 / 20) ≤ 22609 / 10 ^ 10 ∧
    epTwiceCramer epWifiStorm expNegQuad (21 / 20) ≤ 10227 / 10 ^ 8 ∧
    epBusyCramer epWifiStorm expNegQuad (6 / 5) ≤ 39373 / (5 * 10 ^ 10) ∧
    epTwiceCramer epWifiStorm expNegQuad (6 / 5) ≤ 10079 / 10 ^ 8 := by
  mkB0 hcB_0 hc2_0 epWifiStorm, 0, 1 / 100, 1 / 100
  mkB1 hcB_1 hc2_1 epWifiStorm_valid epWifiStorm, 3 / 20, 26069 / 10 ^ 7, 27069 / 10 ^ 7,
    23899 / 10 ^ 7, 49813 / 50000, 37601 / 50000, 68729 / 10 ^ 5, 37041 / 50000
  mkB1 hcB_2 hc2_2 epWifiStorm_valid epWifiStorm, 3 / 10, 69103 / 10 ^ 8, 79103 / 10 ^ 8,
    13641 / (25 * 10 ^ 6), 99253 / 10 ^ 5, 56553 / 10 ^ 5, 47237 / 10 ^ 5, 27441 / 50000
  mkB1 hcB_3 hc2_3 epWifiStorm_valid epWifiStorm, 9 / 20, 19747 / 10 ^ 8, 29747 / 10 ^ 8,
    251 / (2 * 10 ^ 6), 49441 / 50000, 42529 / 10 ^ 5, 32467 / 10 ^ 5, 20329 / 50000
  mkB1 hcB_4 hc2_4 epWifiStorm_valid epWifiStorm, 3 / 5, 12097 / (2 * 10 ^ 8), 16049 / 10 ^ 8,
    14569 / (5 * 10 ^ 8), 6157 / 6250, 31983 / 10 ^ 5, 22317 / 10 ^ 5, 30121 / 10 ^ 5
  mkB1 hcB_5 hc2_5 epWifiStorm_valid epWifiStorm, 3 / 4, 19573 / 10 ^ 9, 5979 / (5 * 10 ^ 7),
    6853 / 10 ^ 9, 98143 / 10 ^ 5, 12027 / 50000, 15347 / 10 ^ 5, 22317 / 10 ^ 5
  mkB1 hcB_6 hc2_6 epWifiStorm_valid epWifiStorm, 9 / 10, 16439 / (25 * 10 ^ 8),
    5329 / (5 * 10 ^ 7), 8197 / (5 * 10 ^ 9), 6111 / 6250, 9047 / 50000, 2641 / 25000, 827 / 5000
  mkB1 hcB_7 hc2_7 epWifiStorm_valid epWifiStorm, 21 / 20, 22609 / 10 ^ 10, 10227 / 10 ^ 8,
    20037 / (5 * 10 ^ 10), 9741 / 10000, 13617 / 10 ^ 5, 72851 / 10 ^ 6, 1533 / 12500
  mkB1 hcB_8 hc2_8 epWifiStorm_valid epWifiStorm, 6 / 5, 39373 / (5 * 10 ^ 10), 10079 / 10 ^ 8,
    10059 / 10 ^ 11, 19409 / 20000, 5127 / 50000, 50387 / 10 ^ 6, 45511 / (5 * 10 ^ 5)
  exact ⟨hcB_0, hc2_0, hcB_1, hc2_1, hcB_2, hc2_2, hcB_3, hc2_3, hcB_4, hc2_4, hcB_5, hc2_5, hcB_6, hc2_6, hcB_7, hc2_7, hcB_8, hc2_8⟩

private theorem mx1_ll_spk1_miss_le_hl_cramer :
    epBusyCramer epWifiBurst expNegQuad (0) ≤ 1 / 50 ∧
    epTwiceCramer epWifiBurst expNegQuad (0) ≤ 1 / 50 ∧
    epBusyCramer epWifiBurst expNegQuad (3 / 20) ≤ 687 / 625000 ∧
    epTwiceCramer epWifiBurst expNegQuad (3 / 20) ≤ 937 / 625000 ∧
    epBusyCramer epWifiBurst expNegQuad (3 / 10) ≤ 44803 / (5 * 10 ^ 8) ∧
    epTwiceCramer epWifiBurst expNegQuad (3 / 10) ≤ 48961 / 10 ^ 8 ∧
    epBusyCramer epWifiBurst expNegQuad (9 / 20) ≤ 9019 / (125 * 10 ^ 7) ∧
    epTwiceCramer epWifiBurst expNegQuad (9 / 20) ≤ 20361 / (5 * 10 ^ 7) ∧
    epBusyCramer epWifiBurst expNegQuad (3 / 5) ≤ 9629 / (2 * 10 ^ 10) ∧
    epTwiceCramer epWifiBurst expNegQuad (3 / 5) ≤ 40049 / 10 ^ 8 ∧
    epBusyCramer epWifiBurst expNegQuad (3 / 4) ≤ 3403 / 10 ^ 11 ∧
    epTwiceCramer epWifiBurst expNegQuad (3 / 4) ≤ 10001 / (25 * 10 ^ 6) ∧
    epBusyCramer epWifiBurst expNegQuad (9 / 10) ≤ 25953 / 10 ^ 13 ∧
    epTwiceCramer epWifiBurst expNegQuad (9 / 10) ≤ 40001 / 10 ^ 8 ∧
    epBusyCramer epWifiBurst expNegQuad (21 / 20) ≤ 21793 / 10 ^ 14 ∧
    epTwiceCramer epWifiBurst expNegQuad (21 / 20) ≤ 40001 / 10 ^ 8 ∧
    epBusyCramer epWifiBurst expNegQuad (6 / 5) ≤ 4091 / (2 * 10 ^ 14) ∧
    epTwiceCramer epWifiBurst expNegQuad (6 / 5) ≤ 40001 / 10 ^ 8 := by
  mkB0 hlB_0 hl2_0 epWifiBurst, 0, 1 / 50, 1 / 50
  mkB1 hlB_1 hl2_1 epWifiBurst_valid epWifiBurst, 3 / 20, 687 / 625000, 937 / 625000,
    29051 / (5 * 10 ^ 7), 98143 / 10 ^ 5, 12729 / 25000, 39161 / 10 ^ 5, 47237 / 10 ^ 5
  mkB1 hlB_2 hl2_2 epWifiBurst_valid epWifiBurst, 3 / 10, 44803 / (5 * 10 ^ 8), 48961 / 10 ^ 8,
    519 / 31250000, 602 / 625, 25927 / 10 ^ 5, 15347 / 10 ^ 5, 22317 / 10 ^ 5
  mkB1 hlB_3 hl2_3 epWifiBurst_valid epWifiBurst, 9 / 20, 9019 / (125 * 10 ^ 7),
    20361 / (5 * 10 ^ 7), 27289 / (5 * 10 ^ 10), 94531 / 10 ^ 5, 413 / 3125, 757 / 12500,
    2641 / 25000
  mkB1 hlB_4 hl2_4 epWifiBurst_valid epWifiBurst, 3 / 5, 9629 / (2 * 10 ^ 10), 40049 / 10 ^ 8,
    10729 / (5 * 10 ^ 11), 3711 / 4000, 33827 / (5 * 10 ^ 5), 12219 / (5 * 10 ^ 5), 50387 / 10 ^ 6
  mkB1 hlB_5 hl2_5 epWifiBurst_valid epWifiBurst, 3 / 4, 3403 / 10 ^ 11, 10001 / (25 * 10 ^ 6),
    2537 / (25 * 10 ^ 11), 22763 / 25000, 8749 / 250000, 5133 / (5 * 10 ^ 5), 12219 / (5 * 10 ^ 5)
  mkB1 hlB_6 hl2_6 epWifiBurst_valid epWifiBurst, 9 / 10, 25953 / 10 ^ 13, 40001 / 10 ^ 8,
    57159 / 10 ^ 15, 1117 / 1250, 18421 / 10 ^ 6, 9087 / (2 * 10 ^ 6), 12163 / 10 ^ 6
  mkB1 hlB_7 hl2_7 epWifiBurst_valid epWifiBurst, 21 / 20, 21793 / 10 ^ 14, 40001 / 10 ^ 8,
    4759 / (125 * 10 ^ 13), 877 / 1000, 19851 / (2 * 10 ^ 6), 5321 / (25 * 10 ^ 5), 62527 / 10 ^ 7
  mkB1 hlB_8 hl2_8 epWifiBurst_valid epWifiBurst, 6 / 5, 4091 / (2 * 10 ^ 14), 40001 / 10 ^ 8,
    933 / (3125 * 10 ^ 12), 86071 / 10 ^ 5, 5497 / 10 ^ 6, 10543 / 10 ^ 7, 16659 / (5 * 10 ^ 6)
  exact ⟨hlB_0, hl2_0, hlB_1, hl2_1, hlB_2, hl2_2, hlB_3, hl2_3, hlB_4, hl2_4, hlB_5, hl2_5, hlB_6, hl2_6, hlB_7, hl2_7, hlB_8, hl2_8⟩

private abbrev mx1_ll_spk1_miss_le_uR : Fin 5 → ℝ := ![
    1 / 120000, 3513 / (5 * 10 ^ 27), 541 / (625 * 10 ^ 32), 291 / (2 * 10 ^ 39),
    1097 / (2 * 10 ^ 43)]
private abbrev mx1_ll_spk1_miss_le_vR : Fin 5 → ℝ := ![
    1 / 100, 5457 / 10 ^ 7, 1457 / (5 * 10 ^ 7), 41 / (25 * 10 ^ 6), 503 / (5 * 10 ^ 9)]
private abbrev mx1_ll_spk1_miss_le_rR : Fin 5 → ℝ := ![
    1001 / 10 ^ 5, 2729 / (5 * 10 ^ 6), 583 / (2 * 10 ^ 7), 1641 / 10 ^ 9, 1007 / 10 ^ 10]
private abbrev mx1_ll_spk1_miss_le_fL01 : Fin 5 → ℝ := ![4 / 15625, 5323 / 10 ^ 7, 77 / 62500, 381 / 125000, 77 / 10000]
private abbrev mx1_ll_spk1_miss_le_fL02 : Fin 5 → ℝ := ![
    841 / (125 * 10 ^ 5), 1909 / (25 * 10 ^ 6), 1209 / (125 * 10 ^ 5), 719 / (5 * 10 ^ 6),
    4 / 15625]
private abbrev mx1_ll_spk1_miss_le_fL012 : Fin 5 → ℝ := ![
    1147 / 10 ^ 8, 1241 / (5 * 10 ^ 7), 1119 / (2 * 10 ^ 7), 131 / 10 ^ 6, 4 / 15625]
private abbrev mx1_ll_spk1_miss_le_fS01 : Fin 5 → ℝ := ![
    321 / (2 * 10 ^ 6), 119 / (4 * 10 ^ 5), 7911 / 10 ^ 7, 2707 / 10 ^ 6, 1 / 100]
private abbrev mx1_ll_spk1_miss_le_fS02 : Fin 5 → ℝ := ![
    63 / 625000, 1023 / 10 ^ 7, 533 / (5 * 10 ^ 6), 299 / (25 * 10 ^ 5), 321 / (2 * 10 ^ 6)]
private abbrev mx1_ll_spk1_miss_le_fo1 : Fin 5 → ℝ := ![
    253 / 10 ^ 6, 1323 / (25 * 10 ^ 5), 1229 / 10 ^ 6, 3041 / 10 ^ 6, 3 / 400]
private abbrev mx1_ll_spk1_miss_le_fo2 : Fin 5 → ℝ := ![
    6423 / 10 ^ 8, 1833 / (25 * 10 ^ 6), 1171 / (125 * 10 ^ 5), 11 / 78125, 253 / 10 ^ 6]
private abbrev mx1_ll_spk1_miss_le_fl1 : Fin 5 → ℝ := ![801 / (2 * 10 ^ 6), 4073 / 10 ^ 7, 4897 / 10 ^ 7, 3 / 2000, 1 / 50]
private abbrev mx1_ll_spk1_miss_le_fl2 : Fin 5 → ℝ := ![
    4001 / 10 ^ 7, 4001 / 10 ^ 7, 4001 / 10 ^ 7, 4001 / 10 ^ 7, 801 / (2 * 10 ^ 6)]

private theorem mx1_ll_spk1_miss_le_prep :
    (∀ k : Fin 5, min epRtHost.load (epRtHost.longer expNegQuad ((k.val :
    ℝ) * ((3 / 5) / 4))) ≤ mx1_ll_spk1_miss_le_uR k) ∧ (∀ k : Fin 5, scaledLonger 1 epWifiLink expNegQuad ((k.val :
    ℝ) * ((3 / 5) / 4)) ≤ mx1_ll_spk1_miss_le_vR k) ∧ (∀ k : Fin 5, abelConvAt mx1_ll_spk1_miss_le_uR mx1_ll_spk1_miss_le_vR k ≤ mx1_ll_spk1_miss_le_rR k) ∧ (∀ k :
    Fin 5,
    lossTwiceCramer expNegQuad epWifiOut epZero epWifiStorm epWifiBurst (max 0 (3 / 5 - (k.val :
    ℝ) * ((3 / 5) / 4))) ≤ mx1_ll_spk1_miss_le_fL01 k) ∧ (∀ k :
    Fin 5,
    lossTwiceCramer expNegQuad epWifiOut epZero epWifiStorm epWifiBurst (max 0 (2 * (3 / 5) -
    (k.val : ℝ) * ((3 / 5) / 4))) ≤ mx1_ll_spk1_miss_le_fL02 k) ∧ (∀ k :
    Fin 5, stormTwiceCramer expNegQuad epZero epWifiStorm (max 0 (3 / 5 - (k.val :
    ℝ) * ((3 / 5) / 4))) ≤ mx1_ll_spk1_miss_le_fS01 k) ∧ (∀ k :
    Fin 5, stormTwiceCramer expNegQuad epZero epWifiStorm (max 0 (2 * (3 / 5) - (k.val :
    ℝ) * ((3 / 5) / 4))) ≤ mx1_ll_spk1_miss_le_fS02 k) ∧ (∀ k : Fin 5, epTwiceCramer epWifiOut expNegQuad (max 0 (3 / 5 - (k.val :
    ℝ) * ((3 / 5) / 4))) ≤ mx1_ll_spk1_miss_le_fo1 k) ∧ (∀ k : Fin 5, epTwiceCramer epWifiOut expNegQuad (max 0 (2 * (3 / 5) - (k.val :
    ℝ) * ((3 / 5) / 4))) ≤ mx1_ll_spk1_miss_le_fo2 k) ∧ (∀ k : Fin 5, epTwiceCramer epWifiBurst expNegQuad (max 0 (3 / 5 - (k.val :
    ℝ) * ((3 / 5) / 4))) ≤ mx1_ll_spk1_miss_le_fl1 k) ∧ (∀ k : Fin 5, epTwiceCramer epWifiBurst expNegQuad (max 0 (2 * (3 / 5) - (k.val :
    ℝ) * ((3 / 5) / 4))) ≤ mx1_ll_spk1_miss_le_fl2 k) ∧ (∀ k :
    Fin 5,
    lossThreeCramer expNegQuad epWifiOut epZero epWifiStorm epWifiBurst (max 0 (3 / 5 - (k.val :
    ℝ) * ((3 / 5) / 4))) (max 0 (3 / 5 - (k.val :
    ℝ) * ((3 / 5) / 4))) (max 0 (2 * (3 / 5) - (k.val : ℝ) * ((3 / 5) / 4))) ≤ mx1_ll_spk1_miss_le_fL012 k) := by
  let uR : Fin 5 → ℝ := mx1_ll_spk1_miss_le_uR
  let vR : Fin 5 → ℝ := mx1_ll_spk1_miss_le_vR
  let rR : Fin 5 → ℝ := mx1_ll_spk1_miss_le_rR
  have huR : ∀ k : Fin 5, min epRtHost.load (epRtHost.longer expNegQuad ((k.val :
    ℝ) * ((3 / 5) / 4))) ≤ uR k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost uR
    · ml1 epRtHost_valid epRtHost uR, 16993 / 10 ^ 9, 68647 / 10 ^ 9
    · ml1 epRtHost_valid epRtHost uR, 447 / (25 * 10 ^ 8), 79477 / 10 ^ 11
    · ml1 epRtHost_valid epRtHost uR, 5721 / (5 * 10 ^ 11), 52209 / 10 ^ 12
    · ml1 epRtHost_valid epRtHost uR, 7971 / (5 * 10 ^ 12), 3681 / (5 * 10 ^ 11)
  have hvR : ∀ k : Fin 5, scaledLonger 1 epWifiLink expNegQuad ((k.val :
    ℝ) * ((3 / 5) / 4)) ≤ vR k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · sl0 epWifiLink vR
    · sl1 epWifiLink_valid epWifiLink vR, 47237 / 10 ^ 5, 27441 / 50000
    · sl1 epWifiLink_valid epWifiLink vR, 22317 / 10 ^ 5, 30121 / 10 ^ 5
    · sl1 epWifiLink_valid epWifiLink vR, 2641 / 25000, 827 / 5000
    · sl1 epWifiLink_valid epWifiLink vR, 50387 / 10 ^ 6, 45511 / (5 * 10 ^ 5)
  have hstepR : ∀ k : Fin 5, abelConvAt uR vR k ≤ rR k := by abel5 uR vR rR
  obtain ⟨hoB_0, ho2_0, hoB_1, ho2_1, hoB_2, ho2_2, hoB_3, ho2_3, hoB_4, ho2_4, hoB_5, ho2_5, hoB_6, ho2_6, hoB_7, ho2_7, hoB_8, ho2_8⟩ := mx1_ll_spk1_miss_le_ho_cramer
  mkBz hmB_0 hm2_0 epZero, 0
  mkBz hmB_1 hm2_1 epZero, 3 / 20
  mkBz hmB_2 hm2_2 epZero, 3 / 10
  mkBz hmB_3 hm2_3 epZero, 9 / 20
  mkBz hmB_4 hm2_4 epZero, 3 / 5
  mkBz hmB_5 hm2_5 epZero, 3 / 4
  mkBz hmB_6 hm2_6 epZero, 9 / 10
  mkBz hmB_7 hm2_7 epZero, 21 / 20
  mkBz hmB_8 hm2_8 epZero, 6 / 5
  obtain ⟨hcB_0, hc2_0, hcB_1, hc2_1, hcB_2, hc2_2, hcB_3, hc2_3, hcB_4, hc2_4, hcB_5, hc2_5, hcB_6, hc2_6, hcB_7, hc2_7, hcB_8, hc2_8⟩ := mx1_ll_spk1_miss_le_hc_cramer
  obtain ⟨hlB_0, hl2_0, hlB_1, hl2_1, hlB_2, hl2_2, hlB_3, hl2_3, hlB_4, hl2_4, hlB_5, hl2_5, hlB_6, hl2_6, hlB_7, hl2_7, hlB_8, hl2_8⟩ := mx1_ll_spk1_miss_le_hl_cramer
  mks2 hst2_0 hm2_0 hc2_0 epZero epWifiStorm, 1 / 100
  mks2 hst2_1 hm2_1 hc2_1 epZero epWifiStorm, 27069 / 10 ^ 7
  mks2 hst2_2 hm2_2 hc2_2 epZero epWifiStorm, 79103 / 10 ^ 8
  mks2 hst2_3 hm2_3 hc2_3 epZero epWifiStorm, 29747 / 10 ^ 8
  mks2 hst2_4 hm2_4 hc2_4 epZero epWifiStorm, 16049 / 10 ^ 8
  mks2 hst2_5 hm2_5 hc2_5 epZero epWifiStorm, 5979 / (5 * 10 ^ 7)
  mks2 hst2_6 hm2_6 hc2_6 epZero epWifiStorm, 5329 / (5 * 10 ^ 7)
  mks2 hst2_7 hm2_7 hc2_7 epZero epWifiStorm, 10227 / 10 ^ 8
  mks2 hst2_8 hm2_8 hc2_8 epZero epWifiStorm, 10079 / 10 ^ 8
  mkl2 hlt2_0 epZero_valid epWifiStorm_valid epWifiBurst_valid ho2_0 hst2_0 hl2_0 epWifiOut epZero
    epWifiStorm epWifiBurst, 77 / 10000
  mkl2 hlt2_1 epZero_valid epWifiStorm_valid epWifiBurst_valid ho2_1 hst2_1 hl2_1 epWifiOut epZero
    epWifiStorm epWifiBurst, 3809 / 1250000
  mkl2 hlt2_2 epZero_valid epWifiStorm_valid epWifiBurst_valid ho2_2 hst2_2 hl2_2 epWifiOut epZero
    epWifiStorm epWifiBurst, 12319 / 10 ^ 7
  mkl2 hlt2_3 epZero_valid epWifiStorm_valid epWifiBurst_valid ho2_3 hst2_3 hl2_3 epWifiOut epZero
    epWifiStorm epWifiBurst, 53229 / 10 ^ 8
  mkl2 hlt2_4 epZero_valid epWifiStorm_valid epWifiBurst_valid ho2_4 hst2_4 hl2_4 epWifiOut epZero
    epWifiStorm epWifiBurst, 4 / 15625
  mkl2 hlt2_5 epZero_valid epWifiStorm_valid epWifiBurst_valid ho2_5 hst2_5 hl2_5 epWifiOut epZero
    epWifiStorm epWifiBurst, 1797 / (125 * 10 ^ 5)
  mkl2 hlt2_6 epZero_valid epWifiStorm_valid epWifiBurst_valid ho2_6 hst2_6 hl2_6 epWifiOut epZero
    epWifiStorm epWifiBurst, 48359 / (5 * 10 ^ 8)
  mkl2 hlt2_7 epZero_valid epWifiStorm_valid epWifiBurst_valid ho2_7 hst2_7 hl2_7 epWifiOut epZero
    epWifiStorm epWifiBurst, 1909 / (25 * 10 ^ 6)
  mkl2 hlt2_8 epZero_valid epWifiStorm_valid epWifiBurst_valid ho2_8 hst2_8 hl2_8 epWifiOut epZero
    epWifiStorm epWifiBurst, 67271 / 10 ^ 9
  let fL01 : Fin 5 → ℝ := mx1_ll_spk1_miss_le_fL01
  let fL02 : Fin 5 → ℝ := mx1_ll_spk1_miss_le_fL02
  let fL012 : Fin 5 → ℝ := mx1_ll_spk1_miss_le_fL012
  let fS01 : Fin 5 → ℝ := mx1_ll_spk1_miss_le_fS01
  let fS02 : Fin 5 → ℝ := mx1_ll_spk1_miss_le_fS02
  let fo1 : Fin 5 → ℝ := mx1_ll_spk1_miss_le_fo1
  let fo2 : Fin 5 → ℝ := mx1_ll_spk1_miss_le_fo2
  let fl1 : Fin 5 → ℝ := mx1_ll_spk1_miss_le_fl1
  let fl2 : Fin 5 → ℝ := mx1_ll_spk1_miss_le_fl2
  have hfL01_ge : ∀ k :
    Fin 5,
    lossTwiceCramer expNegQuad epWifiOut epZero epWifiStorm epWifiBurst (max 0 (3 / 5 - (k.val :
    ℝ) * ((3 / 5) / 4))) ≤ fL01 k := by
    lk5_all fL01 hlt2_4 hlt2_3 hlt2_2 hlt2_1 hlt2_0
  have hfL02_ge : ∀ k :
    Fin 5,
    lossTwiceCramer expNegQuad epWifiOut epZero epWifiStorm epWifiBurst (max 0 (2 * (3 / 5) -
    (k.val : ℝ) * ((3 / 5) / 4))) ≤ fL02 k := by
    lk5_all fL02 hlt2_8 hlt2_7 hlt2_6 hlt2_5 hlt2_4
  have hfS01_ge : ∀ k :
    Fin 5, stormTwiceCramer expNegQuad epZero epWifiStorm (max 0 (3 / 5 - (k.val :
    ℝ) * ((3 / 5) / 4))) ≤ fS01 k := by
    lk5_all fS01 hst2_4 hst2_3 hst2_2 hst2_1 hst2_0
  have hfS02_ge : ∀ k :
    Fin 5, stormTwiceCramer expNegQuad epZero epWifiStorm (max 0 (2 * (3 / 5) - (k.val :
    ℝ) * ((3 / 5) / 4))) ≤ fS02 k := by
    lk5_all fS02 hst2_8 hst2_7 hst2_6 hst2_5 hst2_4
  have hfo1_ge : ∀ k : Fin 5, epTwiceCramer epWifiOut expNegQuad (max 0 (3 / 5 - (k.val :
    ℝ) * ((3 / 5) / 4))) ≤ fo1 k := by
    lk5_all fo1 ho2_4 ho2_3 ho2_2 ho2_1 ho2_0
  have hfo2_ge : ∀ k : Fin 5, epTwiceCramer epWifiOut expNegQuad (max 0 (2 * (3 / 5) - (k.val :
    ℝ) * ((3 / 5) / 4))) ≤ fo2 k := by
    lk5_all fo2 ho2_8 ho2_7 ho2_6 ho2_5 ho2_4
  have hfl1_ge : ∀ k : Fin 5, epTwiceCramer epWifiBurst expNegQuad (max 0 (3 / 5 - (k.val :
    ℝ) * ((3 / 5) / 4))) ≤ fl1 k := by
    lk5_all fl1 hl2_4 hl2_3 hl2_2 hl2_1 hl2_0
  have hfl2_ge : ∀ k : Fin 5, epTwiceCramer epWifiBurst expNegQuad (max 0 (2 * (3 / 5) - (k.val :
    ℝ) * ((3 / 5) / 4))) ≤ fl2 k := by
    lk5_all fl2 hl2_8 hl2_7 hl2_6 hl2_5 hl2_4
  have hfL012_ge : ∀ k :
    Fin 5,
    lossThreeCramer expNegQuad epWifiOut epZero epWifiStorm epWifiBurst (max 0 (3 / 5 - (k.val :
    ℝ) * ((3 / 5) / 4))) (max 0 (3 / 5 - (k.val :
    ℝ) * ((3 / 5) / 4))) (max 0 (2 * (3 / 5) - (k.val : ℝ) * ((3 / 5) / 4))) ≤ fL012 k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · have h1e : max 0 (3 / 5 - ((0 : Fin 5).val : ℝ) * ((3 / 5) / 4)) = 3 / 5 := by norm_num
      have h2e : max 0 (2 * (3 / 5) - ((0 : Fin 5).val : ℝ) * ((3 / 5) / 4)) = 6 / 5 := by norm_num
      rw [h1e, h2e]
      mk3 ho3 epWifiOut_valid ho2_8 hoB_8 hoB_4 epWifiOut, 1419 / (125 * 10 ^ 6)
      have hm3 : epThreeCramer epZero expNegQuad (3 / 5) (3 / 5) (6 / 5) ≤ 0 := by
        rw [ep_zeroRate_three (by rfl)]
      mk3 hc3 epWifiStorm_valid hc2_8 hcB_8 hcB_4 epWifiStorm, 7493 / (25 * 10 ^ 8)
      mk3 hl3 epWifiBurst_valid hl2_8 hlB_8 hlB_4 epWifiBurst, 80193 / 10 ^ 10
      mks3 hs3 epZero_valid epWifiStorm_valid hst2_8 hm3 hc3 hm2_4 hm2_8 hc2_4 hc2_8 epZero
        epWifiStorm, 7493 / (25 * 10 ^ 8)
      exact loss_three_le epWifiOut_valid epZero_valid epWifiStorm_valid epWifiBurst_valid
        (by norm_num) (by norm_num)
        (by norm_num) hlt2_8 ho3 hs3 hl3 ho2_4 ho2_8 ho2_4 hst2_4 hst2_8 hst2_4 hl2_4 hl2_8 hl2_4
        (by norm_num [epWifiOut, epZero, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, fL012])
    · have h1e : max 0 (3 / 5 - ((1 : Fin 5).val : ℝ) * ((3 / 5) / 4)) = 9 / 20 := by norm_num
      have h2e : max 0 (2 * (3 / 5) - ((1 : Fin 5).val : ℝ) * ((3 / 5) / 4)) = 21 / 20 := by
        norm_num
      rw [h1e, h2e]
      mk3 ho3 epWifiOut_valid ho2_7 hoB_7 hoB_3 epWifiOut, 4917 / (2 * 10 ^ 8)
      have hm3 : epThreeCramer epZero expNegQuad (9 / 20) (9 / 20) (21 / 20) ≤ 0 := by
        rw [ep_zeroRate_three (by rfl)]
      mk3 hc3 epWifiStorm_valid hc2_7 hcB_7 hcB_3 epWifiStorm, 72103 / 10 ^ 10
      mk3 hl3 epWifiBurst_valid hl2_7 hlB_7 hlB_3 epWifiBurst, 82889 / 10 ^ 10
      mks3 hs3 epZero_valid epWifiStorm_valid hst2_7 hm3 hc3 hm2_3 hm2_7 hc2_3 hc2_7 epZero
        epWifiStorm, 72103 / 10 ^ 10
      exact loss_three_le epWifiOut_valid epZero_valid epWifiStorm_valid epWifiBurst_valid
        (by norm_num) (by norm_num)
        (by norm_num) hlt2_7 ho3 hs3 hl3 ho2_3 ho2_7 ho2_3 hst2_3 hst2_7 hst2_3 hl2_3 hl2_7 hl2_3
        (by norm_num [epWifiOut, epZero, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, fL012])
    · have h1e : max 0 (3 / 5 - ((2 : Fin 5).val : ℝ) * ((3 / 5) / 4)) = 3 / 10 := by norm_num
      have h2e : max 0 (2 * (3 / 5) - ((2 : Fin 5).val : ℝ) * ((3 / 5) / 4)) = 9 / 10 := by norm_num
      rw [h1e, h2e]
      mk3 ho3 epWifiOut_valid ho2_6 hoB_6 hoB_2 epWifiOut, 5543 / 10 ^ 8
      have hm3 : epThreeCramer epZero expNegQuad (3 / 10) (3 / 10) (9 / 10) ≤ 0 := by
        rw [ep_zeroRate_three (by rfl)]
      mk3 hc3 epWifiStorm_valid hc2_6 hcB_6 hcB_2 epWifiStorm, 21397 / 10 ^ 9
      mk3 hl3 epWifiBurst_valid hl2_6 hlB_6 hlB_2 epWifiBurst, 11587 / 10 ^ 9
      mks3 hs3 epZero_valid epWifiStorm_valid hst2_6 hm3 hc3 hm2_2 hm2_6 hc2_2 hc2_6 epZero
        epWifiStorm, 21397 / 10 ^ 9
      exact loss_three_le epWifiOut_valid epZero_valid epWifiStorm_valid epWifiBurst_valid
        (by norm_num) (by norm_num)
        (by norm_num) hlt2_6 ho3 hs3 hl3 ho2_2 ho2_6 ho2_2 hst2_2 hst2_6 hst2_2 hl2_2 hl2_6 hl2_2
        (by norm_num [epWifiOut, epZero, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, fL012])
    · have h1e : max 0 (3 / 5 - ((3 : Fin 5).val : ℝ) * ((3 / 5) / 4)) = 3 / 20 := by norm_num
      have h2e : max 0 (2 * (3 / 5) - ((3 : Fin 5).val : ℝ) * ((3 / 5) / 4)) = 3 / 4 := by norm_num
      rw [h1e, h2e]
      mk3 ho3 epWifiOut_valid ho2_5 hoB_5 hoB_1 epWifiOut, 12963 / 10 ^ 8
      have hm3 : epThreeCramer epZero expNegQuad (3 / 20) (3 / 20) (3 / 4) ≤ 0 := by
        rw [ep_zeroRate_three (by rfl)]
      mk3 hc3 epWifiStorm_valid hc2_5 hcB_5 hcB_1 epWifiStorm, 72711 / 10 ^ 9
      mk3 hl3 epWifiBurst_valid hl2_5 hlB_5 hlB_1 epWifiBurst, 52003 / 10 ^ 9
      mks3 hs3 epZero_valid epWifiStorm_valid hst2_5 hm3 hc3 hm2_1 hm2_5 hc2_1 hc2_5 epZero
        epWifiStorm, 72711 / 10 ^ 9
      exact loss_three_le epWifiOut_valid epZero_valid epWifiStorm_valid epWifiBurst_valid
        (by norm_num) (by norm_num)
        (by norm_num) hlt2_5 ho3 hs3 hl3 ho2_1 ho2_5 ho2_1 hst2_1 hst2_5 hst2_1 hl2_1 hl2_5 hl2_1
        (by norm_num [epWifiOut, epZero, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, fL012])
    · have h1e : max 0 (3 / 5 - ((4 : Fin 5).val : ℝ) * ((3 / 5) / 4)) = 0 := by norm_num
      have h2e : max 0 (2 * (3 / 5) - ((4 : Fin 5).val : ℝ) * ((3 / 5) / 4)) = 3 / 5 := by norm_num
      rw [h1e, h2e]
      mk3 ho3 epWifiOut_valid ho2_4 hoB_4 hoB_0 epWifiOut, 25293 / 10 ^ 8
      have hm3 : epThreeCramer epZero expNegQuad (0) (0) (3 / 5) ≤ 0 := by
        rw [ep_zeroRate_three (by rfl)]
      mk3 hc3 epWifiStorm_valid hc2_4 hcB_4 hcB_0 epWifiStorm, 16049 / 10 ^ 8
      mk3 hl3 epWifiBurst_valid hl2_4 hlB_4 hlB_0 epWifiBurst, 40049 / 10 ^ 8
      mks3 hs3 epZero_valid epWifiStorm_valid hst2_4 hm3 hc3 hm2_0 hm2_4 hc2_0 hc2_4 epZero
        epWifiStorm, 16049 / 10 ^ 8
      exact loss_three_le epWifiOut_valid epZero_valid epWifiStorm_valid epWifiBurst_valid
        (by norm_num) (by norm_num)
        (by norm_num) hlt2_4 ho3 hs3 hl3 ho2_0 ho2_4 ho2_0 hst2_0 hst2_4 hst2_0 hl2_0 hl2_4 hl2_0
        (by norm_num [epWifiOut, epZero, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, fL012])
  exact ⟨huR, hvR, hstepR, hfL01_ge, hfL02_ge, hfS01_ge, hfS02_ge, hfo1_ge, hfo2_ge, hfl1_ge, hfl2_ge, hfL012_ge⟩

private theorem mx1_ll_spk1_miss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD :
      Prior mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) P D)
    {ι : Type*} {st : ι → Time} {sq : ι → ℕ} {sym : Fin (4 + 2) → ι}
    {ℓ : Fin (4 + 2)} {att : ℕ → ι} {tCap : Time} {missed : Set Ω}
    (hsch :
      EvalLinkSchedule mixedSpeakerWifi 1 (piecewiseGrid5 ⟨82,
      by decide⟩) 3 (3 / 5) st sq sym ℓ att tCap D missed) :
    P missed ≤ ENNReal.ofReal (543 / (2 * 10 ^ 7)) := by
  let uR := mx1_ll_spk1_miss_le_uR
  let vR := mx1_ll_spk1_miss_le_vR
  let rR := mx1_ll_spk1_miss_le_rR
  let fL01 := mx1_ll_spk1_miss_le_fL01
  let fL02 := mx1_ll_spk1_miss_le_fL02
  let fL012 := mx1_ll_spk1_miss_le_fL012
  let fS01 := mx1_ll_spk1_miss_le_fS01
  let fS02 := mx1_ll_spk1_miss_le_fS02
  let fo1 := mx1_ll_spk1_miss_le_fo1
  let fo2 := mx1_ll_spk1_miss_le_fo2
  let fl1 := mx1_ll_spk1_miss_le_fl1
  let fl2 := mx1_ll_spk1_miss_le_fl2
  obtain ⟨huR, hvR, hstepR, hfL01_ge, hfL02_ge, hfS01_ge, hfS02_ge, hfo1_ge, hfo2_ge, hfl1_ge, hfl2_ge, hfL012_ge⟩ := mx1_ll_spk1_miss_le_prep
  exact
    evalK3_full_miss_le hD (mixed1_delaySpecs) (mixed1_linkEpisodes) hsch (Dnet := 13139 / 9600)
      (by rw [evalSpeakerOverhead_one]; norm_num [piecewiseGrid5]) (by norm_num)
      (hDsym := (fun j' => mx1_ll_s1_dsym hD _ _)) (hD0 := (mx1_ll_s1_d0 hD _ _))
      (hD1 := (mx1_ll_s1_d1 hD _ _)) (hD2 := (mx1_ll_s1_d2 hD _ _))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (uR := uR) (vR := vR) (rR := rR) (fL01 := fL01) (fL02 := fL02) (fL012 := fL012)
      (fS01 := fS01) (fS02 := fS02) (fo1 := fo1) (fo2 := fo2) (fl1 := fl1) (fl2 := fl2)
      (by fin5_p uR) (by fin5_p vR) (by fin5_p vR) (by fin5_a vR) (by fin5_p rR)
      (by simpa [mixed1_delaySpecs] using huR) (by simpa [mixed1_delaySpecs] using hvR) hstepR
      (by norm_num [fL01]) (by fin5_m fL01) (by norm_num [fL01, mixed1_linkEpisodes, epWifiOut,
        epZero, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [mixed1_linkEpisodes] using hfL01_ge)
      (by norm_num [fL02]) (by fin5_m fL02) (by norm_num [fL02, mixed1_linkEpisodes, epWifiOut,
        epZero, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [mixed1_linkEpisodes] using hfL02_ge)
      (by norm_num [fL012]) (by fin5_m fL012) (by norm_num [fL012, mixed1_linkEpisodes, epWifiOut,
        epZero, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [mixed1_linkEpisodes] using hfL012_ge)
      (by norm_num [fS01]) (by fin5_m fS01) (by norm_num [fS01, mixed1_linkEpisodes, epWifiOut,
        epZero, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [mixed1_linkEpisodes] using hfS01_ge)
      (by norm_num [fS02]) (by fin5_m fS02) (by norm_num [fS02, mixed1_linkEpisodes, epWifiOut,
        epZero, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [mixed1_linkEpisodes] using hfS02_ge)
      (by norm_num [fo1]) (by fin5_m fo1) (by norm_num [fo1, mixed1_linkEpisodes, epWifiOut,
        epZero, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [mixed1_linkEpisodes] using hfo1_ge)
      (by norm_num [fo2]) (by fin5_m fo2) (by norm_num [fo2, mixed1_linkEpisodes, epWifiOut,
        epZero, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [mixed1_linkEpisodes] using hfo2_ge)
      (by norm_num [fl1]) (by fin5_m fl1) (by norm_num [fl1, mixed1_linkEpisodes, epWifiOut,
        epZero, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [mixed1_linkEpisodes] using hfl1_ge)
      (by norm_num [fl2]) (by fin5_m fl2) (by norm_num [fl2, mixed1_linkEpisodes, epWifiOut,
        epZero, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [mixed1_linkEpisodes] using hfl2_ge)
      (pL01 := 2593 / 10 ^ 7) (pL02 := 6739 / 10 ^ 8) (pL012 := 589 / (5 * 10 ^ 7))
      (pS01 := 1623 / 10 ^ 7) (pS02 := 1009 / 10 ^ 7)
      (pL01D2 := 397 / 10 ^ 8) (pL02D1 := 1281 / 10 ^ 11) (pL12D0 := 351 / (2 * 10 ^ 11))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      (abelRelBound_fin5_le (by norm_num [rR, fL01, mixed1_linkEpisodes, epWifiOut, epZero,
        epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound]))
      (abelRelBound_fin5_le (by norm_num [rR, fL02, mixed1_linkEpisodes, epWifiOut, epZero,
        epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound]))
      (abelRelBound_fin5_le (by norm_num [rR, fL012, mixed1_linkEpisodes, epWifiOut, epZero,
        epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound]))
      (abelRelBound_fin5_le (by norm_num [rR, fS01, mixed1_linkEpisodes, epWifiOut, epZero,
        epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound]))
      (abelRelBound_fin5_le (by norm_num [rR, fS02, mixed1_linkEpisodes, epWifiOut, epZero,
        epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound]))
      (by
        have h1 := abelRelBound_fin5_le (pE := 2043 / (5 * 10 ^ 5)) (r := rR) (f := fo1) (fTop :=
          epWifiOut.load) (q :=
          6511 / (25 * 10 ^ 8)) (by norm_num [rR, fo1, epWifiOut, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        have h2 := abelRelBound_fin5_le (pE := min (2043 / (5 * 10 ^ 5)) (1623 / 10 ^ 7)) (r :=
          rR) (f := fl1) (fTop := epWifiBurst.load) (q :=
          13929 / 10 ^ 11) (by norm_num [rR, fl1, epWifiBurst, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        rw [mixed1_linkEpisodes]; norm_num [epWifiOut, epZero, epWifiStorm, epWifiBurst,
          TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound] at h1 h2 ⊢; linarith)
      (by
        have h1 := abelRelBound_fin5_le (pE := 1179 / 10 ^ 8) (r := rR) (f := fo2) (fTop :=
          epWifiOut.load) (q :=
          1287 / (5 * 10 ^ 11)) (by norm_num [rR, fo2, epWifiOut, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        have h2 := abelRelBound_fin5_le (pE := min (1179 / 10 ^ 8) (1009 / 10 ^ 7)) (r := rR) (f :=
          fl2) (fTop := epWifiBurst.load) (q :=
          16729 / (25 * 10 ^ 11)) (by norm_num [rR, fl2, epWifiBurst, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        rw [mixed1_linkEpisodes]; norm_num [epWifiOut, epZero, epWifiStorm, epWifiBurst,
          TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound] at h1 h2 ⊢; linarith)
      (by
        have h1 := abelRelBound_fin5_le (pE := 789 / (125 * 10 ^ 8)) (r := rR) (f := fo1) (fTop :=
          epWifiOut.load) (q :=
          2367 / (5 * 10 ^ 12)) (by norm_num [rR, fo1, epWifiOut, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        have h2 := abelRelBound_fin5_le (pE := min (789 / (125 * 10 ^ 8)) (1623 / 10 ^ 7)) (r :=
          rR) (f := fl1) (fTop := epWifiBurst.load) (q :=
          789 / (625 * 10 ^ 9)) (by norm_num [rR, fl1, epWifiBurst, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        rw [mixed1_linkEpisodes]; norm_num [epWifiOut, epZero, epWifiStorm, epWifiBurst,
          TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound] at h1 h2 ⊢; linarith)
      (by norm_num [fecArqK3MissBound, pairSelect, mixedSpeakerWifi, RegimeLayout.link, RegimeLayout.told,
        mkRegimeTold, wifiLink, clusteredWifiLink, mixed1_linkEpisodes, epWifiOut, epZero,
        epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound])

/-- Certified `(4 + 2, 4)` MDS-FEC + `K = 3` ARQ per-speaker miss bounds for `mixedSpeakerWifi`
under `lowLatencyWeights` at `piecewiseGrid5 ⟨82, _⟩ = 139 / 100` (`δ = 3 / 5`). -/
theorem mixedSpeakerWifi_lowLatency_evalMiss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD :
      Prior mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) P D)
    {ι₀ ι₁ : Type*} {st₀ : ι₀ → Time} {sq₀ : ι₀ → ℕ} {sym₀ : Fin (4 + 2) → ι₀}
    {ℓ₀ : Fin (4 + 2)} {att₀ : ℕ → ι₀} {tCap₀ : Time} {m₀ : Set Ω}
    {st₁ : ι₁ → Time} {sq₁ : ι₁ → ℕ} {sym₁ : Fin (4 + 2) → ι₁}
    {ℓ₁ : Fin (4 + 2)} {att₁ : ℕ → ι₁} {tCap₁ : Time} {m₁ : Set Ω}
    (hsch₀ :
      EvalLinkSchedule mixedSpeakerWifi 0 (piecewiseGrid5 ⟨82,
      by decide⟩) 3 (3 / 5) st₀ sq₀ sym₀ ℓ₀ att₀ tCap₀ D m₀)
    (hsch₁ :
      EvalLinkSchedule mixedSpeakerWifi 1 (piecewiseGrid5 ⟨82,
      by decide⟩) 3 (3 / 5) st₁ sq₁ sym₁ ℓ₁ att₁ tCap₁ D m₁) :
    P m₀ ≤ ENNReal.ofReal (1187 / (125 * 10 ^ 15)) ∧ P m₁ ≤ ENNReal.ofReal (543 / (2 * 10 ^ 7)) :=
  ⟨mx0_ll_spk0_miss_le hD hsch₀, mx1_ll_spk1_miss_le hD hsch₁⟩

/-- Certified `coupledObj` upper bound for `mixedSpeakerWifi` under `lowLatencyWeights` on
  `piecewiseGrid5`
at `j = 82` (`L = 139 / 100`, `J ≤ 10972 / 5`), for constant-level and `coupledGridOpt`. -/
theorem mixedSpeakerWifi_lowLatency_evalCoupledObj_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Dw : Ω → Draw (Fin 3) 2} (hD :
      Prior mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) P Dw)
    {ι₀ ι₁ : Type*} {st₀ : ι₀ → Time} {sq₀ : ι₀ → ℕ} {sym₀ : Fin (4 + 2) → ι₀}
    {ℓ₀ : Fin (4 + 2)} {att₀ : ℕ → ι₀} {tCap₀ : Time} {m₀ : Set Ω}
    {st₁ : ι₁ → Time} {sq₁ : ι₁ → ℕ} {sym₁ : Fin (4 + 2) → ι₁}
    {ℓ₁ : Fin (4 + 2)} {att₁ : ℕ → ι₁} {tCap₁ : Time} {m₁ : Set Ω}
    (hsch₀ :
      EvalLinkSchedule mixedSpeakerWifi 0 (piecewiseGrid5 ⟨82,
      by decide⟩) 3 (3 / 5) st₀ sq₀ sym₀ ℓ₀ att₀ tCap₀ Dw m₀)
    (hsch₁ :
      EvalLinkSchedule mixedSpeakerWifi 1 (piecewiseGrid5 ⟨82,
      by decide⟩) 3 (3 / 5) st₁ sq₁ sym₁ ℓ₁ att₁ tCap₁ Dw m₁)
    {D : Fin 2 → ℝ → ℝ}
    (hD₀ : D 0 (piecewiseGrid5 ⟨82,
      by decide⟩) ≤ evalMissWeight mixedSpeakerWifi lowLatencyWeights * (P m₀).toReal)
    (hD₁ : D 1 (piecewiseGrid5 ⟨82,
      by decide⟩) ≤ evalMissWeight mixedSpeakerWifi lowLatencyWeights * (P m₁).toReal) :
    coupledObj 2 lowLatencyWeights (1 / 20) D (fun _ => piecewiseGrid5 ⟨82, by decide⟩) ≤ 10972 / 5
    ∧ coupledObj 2 lowLatencyWeights (1 / 20) D (coupledGridOpt lowLatencyWeights
      (1 / 20) piecewiseGrid5 D) ≤ 10972 / 5 := by
  have _ := hD.prob
  obtain ⟨hm₀, hm₁⟩ := mixedSpeakerWifi_lowLatency_evalMiss_le hD hsch₀ hsch₁
  exact evalCoupledObj_of_miss_le mixedSpeakerWifi lowLatencyWeights ⟨82,
    by decide⟩ (by norm_num) (by norm_num) hm₀ hm₁ hD₀ hD₁
    (by rw [evalMissWeight_lowLatency]; norm_num [Optimal.V2.levelPenalty, lowLatencyWeights,
    piecewiseGrid5])

private theorem mx0_ls_s0_dsym {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) P D)
    (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember mixedSpeakerWifi) (D ω) 0
        (mixedSpeakerWifi.told.host 0) t q (4931 / 9600 - 4 / 125)} ≤ ENNReal.ofReal (4747 / 10 ^ 16) := by
  have hne : (0 : Fin 3) ≠ mixedSpeakerWifi.told.host 0 := by decide
  have hrtt : (mkRegimeMember mixedSpeakerWifi).roundTrip 0 (mixedSpeakerWifi.told.host 0)
      = 1 / 1000 := rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 4279 / 10 ^ 21, 2503 / 10 ^ 28, 1597 / (25 * 10 ^ 31), 291 / 10 ^ 35,
    433 / (625 * 10 ^ 35), 4811 / 10 ^ 41]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 2069 / (5 * 10 ^ 7), 4249 / (5 * 10 ^ 9), 91 / (5 * 10 ^ 9), 4371 / 10 ^ 13,
    1269 / 10 ^ 14, 2327 / (5 * 10 ^ 15)]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 207 / (5 * 10 ^ 6), 4251 / (5 * 10 ^ 9), 1821 / 10 ^ 11, 4373 / 10 ^ 13,
    127 / 10 ^ 13, 291 / (625 * 10 ^ 12)]
  have hu₁ : ∀ k :
    Fin 7,
    min (mixed0_delaySpecs).hostTx.load ((mixed0_delaySpecs).hostTx.longer expNegQuad ((k.val :
    ℝ) * (1866893 / 23904000))) ≤ u₁ k := by
    dsimp only [mixed0_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 84553 / 10 ^ 8, 6819 / (25 * 10 ^ 5)
    · ml1 epRtHost_valid epRtHost u₁, 6563 / (5 * 10 ^ 8), 53479 / 10 ^ 9
    · ml1 epRtHost_valid epRtHost u₁, 46613 / (5 * 10 ^ 10), 79 / 19531250
    · ml1 epRtHost_valid epRtHost u₁, 6807 / (5 * 10 ^ 10), 7589 / (125 * 10 ^ 8)
    · ml1 epRtHost_valid epRtHost u₁, 6013 / (2 * 10 ^ 11), 6807 / (5 * 10 ^ 10)
    · ml1 epRtHost_valid epRtHost u₁, 86771 / 10 ^ 13, 39671 / 10 ^ 12
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (mixed0_delaySpecs).linkPause expNegQuad ((k.val :
    ℝ) * (1866893 / 23904000)) ≤ v₂ k := by
    dsimp only [mixed0_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 37673 / 10 ^ 5, 8471 / 20000
    · sl1 epWiredLink_valid epWiredLink v₂, 7103 / 50000, 17947 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 54029 / 10 ^ 6, 4773 / 62500
    · sl1 epWiredLink_valid epWiredLink v₂, 10553 / (5 * 10 ^ 5), 6597 / (2 * 10 ^ 5)
    · sl1 epWiredLink_valid epWiredLink v₂, 86349 / 10 ^ 7, 3667 / 250000
    · sl1 epWiredLink_valid epWiredLink v₂, 18723 / (5 * 10 ^ 6), 33959 / (5 * 10 ^ 6)
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (mixed0_delaySpecs).hostRx expNegQuad ((k.val :
    ℝ) * (1866893 / 23904000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 2329 / (5 * 10 ^ 15) :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 mixed0_jitterRates, mixed0_jitterRates, 1, 4250, 1 / 83, 23023 / (5 * 10 ^ 8),
    111 / (125 * 10 ^ 14)
  exact obsDelay6_zeroStorm_le hD hne (mixed0_delaySpecs) (mixed0_jitterRates)
    (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    fromHost]) (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    incidentTo]) (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    fromHost]) (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    incidentTo])
    (h := 1866893 / 23904000) (B_jit := 1 / 83) (q_ep := 2329 / (5 * 10 ^ 15)) (q_jit :=
      111 / (125 * 10 ^ 14)) (θ₀₀ := 4250)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [mixed0_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem mx0_ls_s0_d0 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) P D)
    (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember mixedSpeakerWifi) (D ω) 0
        (mixedSpeakerWifi.told.host 0) t q (4931 / 9600)} ≤ ENNReal.ofReal (1351 / 10 ^ 16) := by
  have hne : (0 : Fin 3) ≠ mixedSpeakerWifi.told.host 0 := by decide
  have hrtt : (mkRegimeMember mixedSpeakerWifi).roundTrip 0 (mixedSpeakerWifi.told.host 0)
      = 1 / 1000 := rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 1023 / 10 ^ 21, 2391 / (5 * 10 ^ 28), 1151 / 10 ^ 33, 5103 / 10 ^ 37,
    599 / (5 * 10 ^ 38), 8237 / 10 ^ 42]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 3193 / 10 ^ 8, 5073 / 10 ^ 10, 8533 / 10 ^ 12, 833 / (5 * 10 ^ 12),
    821 / (2 * 10 ^ 14), 133 / 10 ^ 15]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 639 / (2 * 10 ^ 7), 1269 / (25 * 10 ^ 8), 4269 / (5 * 10 ^ 11), 1667 / 10 ^ 13,
    4107 / 10 ^ 15, 1331 / 10 ^ 16]
  have hu₁ : ∀ k :
    Fin 7,
    min (mixed0_delaySpecs).hostTx.load ((mixed0_delaySpecs).hostTx.longer expNegQuad ((k.val :
    ℝ) * (311891 / 3744000))) ≤ u₁ k := by
    dsimp only [mixed0_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 29553 / (5 * 10 ^ 7), 4917 / (25 * 10 ^ 5)
    · ml1 epRtHost_valid epRtHost u₁, 86771 / 10 ^ 10, 179 / (5 * 10 ^ 6)
    · ml1 epRtHost_valid epRtHost u₁, 30361 / (5 * 10 ^ 10), 13267 / (5 * 10 ^ 9)
    · ml1 epRtHost_valid epRtHost u₁, 22023 / (25 * 10 ^ 10), 19739 / (5 * 10 ^ 10)
    · ml1 epRtHost_valid epRtHost u₁, 2423 / (125 * 10 ^ 9), 22023 / (25 * 10 ^ 10)
    · ml1 epRtHost_valid epRtHost u₁, 27907 / (5 * 10 ^ 12), 3199 / (125 * 10 ^ 9)
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (mixed0_delaySpecs).linkPause expNegQuad ((k.val :
    ℝ) * (311891 / 3744000)) ≤ v₂ k := by
    dsimp only [mixed0_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 353 / 1000, 19999 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 12479 / 10 ^ 5, 16009 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 44647 / 10 ^ 6, 32231 / (5 * 10 ^ 5)
    · sl1 epWiredLink_valid epWiredLink v₂, 8273 / (5 * 10 ^ 5), 13243 / (5 * 10 ^ 5)
    · sl1 epWiredLink_valid epWiredLink v₂, 16231 / (25 * 10 ^ 5), 11293 / 10 ^ 6
    · sl1 epWiredLink_valid epWiredLink v₂, 341 / 125000, 50569 / 10 ^ 7
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (mixed0_delaySpecs).hostRx expNegQuad ((k.val :
    ℝ) * (311891 / 3744000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 333 / (25 * 10 ^ 14) :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 mixed0_jitterRates, mixed0_jitterRates, 1, 4250, 1 / 78, 31239 / 10 ^ 9,
    941 / (5 * 10 ^ 17)
  exact obsDelay6_zeroStorm_le hD hne (mixed0_delaySpecs) (mixed0_jitterRates)
    (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    fromHost]) (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    incidentTo]) (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    fromHost]) (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    incidentTo])
    (h := 311891 / 3744000) (B_jit := 1 / 78) (q_ep := 333 / (25 * 10 ^ 14)) (q_jit :=
      941 / (5 * 10 ^ 17)) (θ₀₀ := 4250)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [mixed0_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem mx0_ls_s0_d1 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) P D)
    (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember mixedSpeakerWifi) (D ω) 0
        (mixedSpeakerWifi.told.host 0) t q (4931 / 9600 - 11 / 50)} ≤ ENNReal.ofReal (2213 / 10 ^ 12) := by
  have hne : (0 : Fin 3) ≠ mixedSpeakerWifi.told.host 0 := by decide
  have hrtt : (mkRegimeMember mixedSpeakerWifi).roundTrip 0 (mixedSpeakerWifi.told.host 0)
      = 1 / 1000 := rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 281 / (25 * 10 ^ 14), 8973 / 10 ^ 23, 1201 / (25 * 10 ^ 25), 151 / (5 * 10 ^ 28),
    4291 / (5 * 10 ^ 32), 13 / (1953125 * 10 ^ 26)]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 63 / 312500, 2001 / 10 ^ 8, 997 / (5 * 10 ^ 8), 1003 / (5 * 10 ^ 9),
    413 / (2 * 10 ^ 10), 221 / 10 ^ 11]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 2017 / 10 ^ 7, 1001 / (5 * 10 ^ 7), 399 / (2 * 10 ^ 8), 2007 / 10 ^ 10,
    1033 / (5 * 10 ^ 10), 2211 / 10 ^ 12]
  have hu₁ : ∀ k :
    Fin 7,
    min (mixed0_delaySpecs).hostTx.load ((mixed0_delaySpecs).hostTx.longer expNegQuad ((k.val :
    ℝ) * (1828439 / 39456000))) ≤ u₁ k := by
    dsimp only [mixed0_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 10771 / 10 ^ 6, 509 / 20000
    · ml1 epRtHost_valid epRtHost u₁, 32163 / 10 ^ 8, 5607 / (5 * 10 ^ 6)
    · ml1 epRtHost_valid epRtHost u₁, 27483 / 10 ^ 9, 10913 / 10 ^ 8
    · ml1 epRtHost_valid epRtHost u₁, 1359 / (3125 * 10 ^ 5), 4569 / (25 * 10 ^ 7)
    · ml1 epRtHost_valid epRtHost u₁, 10037 / 10 ^ 10, 1359 / (3125 * 10 ^ 5)
    · ml1 epRtHost_valid epRtHost u₁, 29777 / 10 ^ 11, 13149 / 10 ^ 10
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (mixed0_delaySpecs).linkPause expNegQuad ((k.val :
    ℝ) * (1828439 / 39456000)) ≤ v₂ k := by
    dsimp only [mixed0_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 1751 / 3125, 12013 / 20000
    · sl1 epWiredLink_valid epWiredLink v₂, 7849 / 25000, 18039 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 17599 / 10 ^ 5, 10837 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 98831 / 10 ^ 6, 1629 / 12500
    · sl1 epWiredLink_valid epWiredLink v₂, 27887 / (5 * 10 ^ 5), 9819 / 125000
    · sl1 epWiredLink_valid epWiredLink v₂, 7941 / 250000, 47587 / 10 ^ 6
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (mixed0_delaySpecs).hostRx expNegQuad ((k.val :
    ℝ) * (1828439 / 39456000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 553 / (25 * 10 ^ 10) :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 mixed0_jitterRates, mixed0_jitterRates, 1, 4250, 2 / 137, 13727 / 10 ^ 9,
    3507 / (5 * 10 ^ 19)
  exact obsDelay6_zeroStorm_le hD hne (mixed0_delaySpecs) (mixed0_jitterRates)
    (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    fromHost]) (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    incidentTo]) (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    fromHost]) (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    incidentTo])
    (h := 1828439 / 39456000) (B_jit := 2 / 137) (q_ep := 553 / (25 * 10 ^ 10)) (q_jit :=
      3507 / (5 * 10 ^ 19)) (θ₀₀ := 4250)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [mixed0_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private theorem mx0_ls_s0_d2 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) P D)
    (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember mixedSpeakerWifi) (D ω) 0
        (mixedSpeakerWifi.told.host 0) t q (4931 / 9600 - 2 * (11 / 50))} ≤ ENNReal.ofReal (7173 / 10 ^ 8) := by
  have hne : (0 : Fin 3) ≠ mixedSpeakerWifi.told.host 0 := by decide
  have hrtt : (mkRegimeMember mixedSpeakerWifi).roundTrip 0 (mixedSpeakerWifi.told.host 0)
      = 1 / 1000 := rfl
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 59 / (625 * 10 ^ 6), 1079 / 10 ^ 12, 1323 / 10 ^ 14, 1959 / 10 ^ 16,
    3859 / 10 ^ 18, 1051 / 10 ^ 19]
  let v₂ : Fin 7 → ℝ := ![
    1 / 500, 291 / 250000, 6651 / 10 ^ 7, 951 / (25 * 10 ^ 5), 17 / 78125, 249 / (2 * 10 ^ 6),
    89 / 1250000]
  let u₂ : Fin 7 → ℝ := ![
    2009 / 10 ^ 6, 233 / (2 * 10 ^ 5), 1663 / (25 * 10 ^ 5), 761 / (2 * 10 ^ 6), 2177 / 10 ^ 7,
    623 / (5 * 10 ^ 6), 7121 / 10 ^ 8]
  have hu₁ : ∀ k :
    Fin 7,
    min (mixed0_delaySpecs).hostTx.load ((mixed0_delaySpecs).hostTx.longer expNegQuad ((k.val :
    ℝ) * (74201 / 6624000))) ≤ u₁ k := by
    dsimp only [mixed0_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 32623 / 10 ^ 5, 8163 / 20000
    · ml1 epRtHost_valid epRtHost u₁, 5333 / 50000, 16667 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 1109 / 31250, 68429 / 10 ^ 6
    · ml1 epRtHost_valid epRtHost u₁, 6189 / (5 * 10 ^ 5), 28611 / 10 ^ 6
    · ml1 epRtHost_valid epRtHost u₁, 46363 / 10 ^ 7, 6189 / (5 * 10 ^ 5)
    · ml1 epRtHost_valid epRtHost u₁, 9413 / (5 * 10 ^ 6), 28033 / (5 * 10 ^ 6)
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (mixed0_delaySpecs).linkPause expNegQuad ((k.val :
    ℝ) * (74201 / 6624000)) ≤ v₂ k := by
    dsimp only [mixed0_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink v₂
    · sl1 epWiredLink_valid epWiredLink v₂, 43467 / 50000, 88407 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 3023 / 4000, 39079 / 50000
    · sl1 epWiredLink_valid epWiredLink v₂, 65701 / 10 ^ 5, 69097 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 14279 / 25000, 61087 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink v₂, 49653 / 10 ^ 5, 10801 / 20000
    · sl1 epWiredLink_valid epWiredLink v₂, 21583 / 50000, 1492 / 3125
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (mixed0_delaySpecs).hostRx expNegQuad ((k.val :
    ℝ) * (74201 / 6624000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep5 : abelConvAt u₂ u₁ (Fin.last 6) ≤ 3561 / (5 * 10 ^ 7) :=
    abelConvAt_last_fin7 (by norm_num [u₂, u₁])
  mkj hj00 mixed0_jitterRates, mixed0_jitterRates, 1, 4000, 1 / 184, 53363 / 10 ^ 7, 5069 / 10 ^ 10
  exact obsDelay6_zeroStorm_le hD hne (mixed0_delaySpecs) (mixed0_jitterRates)
    (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    fromHost]) (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    incidentTo]) (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    fromHost]) (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    incidentTo])
    (h := 74201 / 6624000) (B_jit := 1 / 184) (q_ep := 3561 / (5 * 10 ^ 7)) (q_jit :=
      5069 / 10 ^ 10) (θ₀₀ := 4000)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₅ hstep5
    (by norm_num [mixed0_jitterRates]) (hj00.trans (by norm_num)) (by norm_num) t q

private abbrev mx0_ls_spk0_miss_le_uR : Fin 5 → ℝ := ![
    1 / 120000, 2713 / (5 * 10 ^ 17), 311 / (2 * 10 ^ 23), 6137 / 10 ^ 29, 3381 / 10 ^ 32]
private abbrev mx0_ls_spk0_miss_le_vR : Fin 5 → ℝ := ![
    1 / 500, 1309 / 10 ^ 7, 4223 / (5 * 10 ^ 8), 5493 / 10 ^ 10, 457 / (125 * 10 ^ 8)]
private abbrev mx0_ls_spk0_miss_le_rR : Fin 5 → ℝ := ![
    2009 / 10 ^ 6, 131 / 10 ^ 6, 33 / 3906250, 2747 / (5 * 10 ^ 9), 3657 / 10 ^ 11]
private abbrev mx0_ls_spk0_miss_le_fo1 : Fin 5 → ℝ := ![
    1493 / (2 * 10 ^ 12), 1419 / (25 * 10 ^ 10), 2059 / (25 * 10 ^ 9), 1281 / 10 ^ 9, 1 / 50000]
private abbrev mx0_ls_spk0_miss_le_fo2 : Fin 5 → ℝ := ![
    4001 / 10 ^ 13, 2001 / (5 * 10 ^ 12), 2009 / (5 * 10 ^ 12), 4239 / 10 ^ 13,
    1493 / (2 * 10 ^ 12)]
private abbrev mx0_ls_spk0_miss_le_fo12 : Fin 5 → ℝ := ![
    141 / (4 * 10 ^ 15), 3643 / 10 ^ 16, 79 / (15625 * 10 ^ 9), 469 / (625 * 10 ^ 10),
    1493 / (2 * 10 ^ 12)]

private theorem mx0_ls_spk0_miss_le_prep :
    (∀ k : Fin 5, min epRtHost.load (epRtHost.longer expNegQuad ((k.val :
    ℝ) * ((11 / 50) / 4))) ≤ mx0_ls_spk0_miss_le_uR k) ∧ (∀ k : Fin 5, scaledLonger 1 epWiredLink expNegQuad ((k.val :
    ℝ) * ((11 / 50) / 4)) ≤ mx0_ls_spk0_miss_le_vR k) ∧ (∀ k : Fin 5, abelConvAt mx0_ls_spk0_miss_le_uR mx0_ls_spk0_miss_le_vR k ≤ mx0_ls_spk0_miss_le_rR k) ∧ (∀ k : Fin 5, epTwiceCramer epWiredOut expNegQuad (max 0 (11 / 50 - (k.val :
    ℝ) * ((11 / 50) / 4))) ≤ mx0_ls_spk0_miss_le_fo1 k) ∧ (∀ k : Fin 5, epTwiceCramer epWiredOut expNegQuad (max 0 (2 * (11 / 50) - (k.val :
    ℝ) * ((11 / 50) / 4))) ≤ mx0_ls_spk0_miss_le_fo2 k) ∧ (∀ k : Fin 5, epThreeCramer epWiredOut expNegQuad (max 0 (11 / 50 - (k.val :
    ℝ) * ((11 / 50) / 4))) (max 0 (11 / 50 - (k.val :
    ℝ) * ((11 / 50) / 4))) (max 0 (2 * (11 / 50) - (k.val : ℝ) * ((11 / 50) / 4))) ≤ mx0_ls_spk0_miss_le_fo12 k) := by
  let uR : Fin 5 → ℝ := mx0_ls_spk0_miss_le_uR
  let vR : Fin 5 → ℝ := mx0_ls_spk0_miss_le_vR
  let rR : Fin 5 → ℝ := mx0_ls_spk0_miss_le_rR
  have huR : ∀ k : Fin 5, min epRtHost.load (epRtHost.longer expNegQuad ((k.val :
    ℝ) * ((11 / 50) / 4))) ≤ uR k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost uR
    · ml1 epRtHost_valid epRtHost uR, 50487 / 10 ^ 7, 533 / 40000
    · ml1 epRtHost_valid epRtHost uR, 729 / 6250000, 8667 / (2 * 10 ^ 7)
    · ml1 epRtHost_valid epRtHost uR, 92361 / 10 ^ 10, 38037 / 10 ^ 9
    · ml1 epRtHost_valid epRtHost uR, 7071 / (5 * 10 ^ 9), 60893 / 10 ^ 10
  have hvR : ∀ k : Fin 5, scaledLonger 1 epWiredLink expNegQuad ((k.val :
    ℝ) * ((11 / 50) / 4)) ≤ vR k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · sl0 epWiredLink vR
    · sl1 epWiredLink_valid epWiredLink vR, 12571 / 25000, 3413 / 6250
    · sl1 epWiredLink_valid epWiredLink vR, 25287 / 10 ^ 5, 29821 / 10 ^ 5
    · sl1 epWiredLink_valid epWiredLink vR, 12731 / 10 ^ 5, 8147 / 50000
    · sl1 epWiredLink_valid epWiredLink vR, 32201 / (5 * 10 ^ 5), 17847 / (2 * 10 ^ 5)
  have hstepR : ∀ k : Fin 5, abelConvAt uR vR k ≤ rR k := by abel5 uR vR rR
  mkB0 hoB_0 ho2_0 epWiredOut, 0, 1 / 50000, 1 / 50000
  mkB1 hoB_1 ho2_1 epWiredOut_valid epWiredOut, 11 / 200, 12799 / 10 ^ 10, 12803 / 10 ^ 10,
    1279 / 10 ^ 9, 99999 / 10 ^ 5, 53869 / 10 ^ 5, 12571 / 25000, 26931 / 50000
  mkB1 hoB_2 ho2_2 epWiredOut_valid epWiredOut, 11 / 100, 40977 / (5 * 10 ^ 11),
    41177 / (5 * 10 ^ 11), 20451 / (25 * 10 ^ 10), 49999 / 50000, 1451 / 5000, 25287 / 10 ^ 5,
    29013 / 10 ^ 5
  mkB1 hoB_3 ho2_3 epWiredOut_valid epWiredOut, 33 / 200, 52753 / 10 ^ 13, 56753 / 10 ^ 13,
    52563 / 10 ^ 13, 24999 / 25000, 15643 / 10 ^ 5, 12731 / 10 ^ 5, 15637 / 10 ^ 5
  mkB1 hoB_4 ho2_4 epWiredOut_valid epWiredOut, 11 / 50, 8661 / (25 * 10 ^ 12),
    18661 / (25 * 10 ^ 12), 17213 / (5 * 10 ^ 13), 19999 / 20000, 84543 / 10 ^ 6,
    32201 / (5 * 10 ^ 5), 42251 / (5 * 10 ^ 5)
  mkB1 hoB_5 ho2_5 epWiredOut_valid epWiredOut, 11 / 40, 11917 / (5 * 10 ^ 14),
    2649 / (625 * 10 ^ 10), 23593 / 10 ^ 15, 49997 / 50000, 23003 / (5 * 10 ^ 5), 659 / 20000,
    45979 / 10 ^ 6
  mkB1 hoB_6 ho2_6 epWiredOut_valid epWiredOut, 33 / 100, 17691 / 10 ^ 16, 40177 / 10 ^ 14,
    1089 / (625 * 10 ^ 12), 12499 / 12500, 12671 / (5 * 10 ^ 5), 2147 / 125000, 6331 / 250000
  mkB1 hoB_7 ho2_7 epWiredOut_valid epWiredOut, 77 / 200, 14523 / 10 ^ 17, 8003 / (2 * 10 ^ 13),
    7107 / (5 * 10 ^ 16), 99991 / 10 ^ 5, 3551 / 250000, 91789 / 10 ^ 7, 887 / 62500
  mkB1 hoB_8 ho2_8 epWiredOut_valid epWiredOut, 11 / 25, 837 / (625 * 10 ^ 14),
    20001 / (5 * 10 ^ 13), 3253 / (25 * 10 ^ 16), 9999 / 10000, 40661 / (5 * 10 ^ 6),
    50487 / 10 ^ 7, 81251 / 10 ^ 7
  let fo1 : Fin 5 → ℝ := mx0_ls_spk0_miss_le_fo1
  let fo2 : Fin 5 → ℝ := mx0_ls_spk0_miss_le_fo2
  let fo12 : Fin 5 → ℝ := mx0_ls_spk0_miss_le_fo12
  have hfo1_ge : ∀ k : Fin 5, epTwiceCramer epWiredOut expNegQuad (max 0 (11 / 50 - (k.val :
    ℝ) * ((11 / 50) / 4))) ≤ fo1 k := by
    lk5_all fo1 ho2_4 ho2_3 ho2_2 ho2_1 ho2_0
  have hfo2_ge : ∀ k : Fin 5, epTwiceCramer epWiredOut expNegQuad (max 0 (2 * (11 / 50) - (k.val :
    ℝ) * ((11 / 50) / 4))) ≤ fo2 k := by
    lk5_all fo2 ho2_8 ho2_7 ho2_6 ho2_5 ho2_4
  have hfo12_ge : ∀ k : Fin 5, epThreeCramer epWiredOut expNegQuad (max 0 (11 / 50 - (k.val :
    ℝ) * ((11 / 50) / 4))) (max 0 (11 / 50 - (k.val :
    ℝ) * ((11 / 50) / 4))) (max 0 (2 * (11 / 50) - (k.val : ℝ) * ((11 / 50) / 4))) ≤ fo12 k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · ep3_fin5 epWiredOut_valid epWiredOut fo12 ho2_8 hoB_8 hoB_4
    · ep3_fin5 epWiredOut_valid epWiredOut fo12 ho2_7 hoB_7 hoB_3
    · ep3_fin5 epWiredOut_valid epWiredOut fo12 ho2_6 hoB_6 hoB_2
    · ep3_fin5 epWiredOut_valid epWiredOut fo12 ho2_5 hoB_5 hoB_1
    · ep3_fin5 epWiredOut_valid epWiredOut fo12 ho2_4 hoB_4 hoB_0
  exact ⟨huR, hvR, hstepR, hfo1_ge, hfo2_ge, hfo12_ge⟩

private theorem mx0_ls_spk0_miss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD :
      Prior mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) P D)
    {ι : Type*} {st : ι → Time} {sq : ι → ℕ} {sym : Fin (4 + 2) → ι}
    {ℓ : Fin (4 + 2)} {att : ℕ → ι} {tCap : Time} {missed : Set Ω}
    (hsch :
      EvalLinkSchedule mixedSpeakerWifi 0 (piecewiseGrid5 ⟨53,
      by decide⟩) 3 (11 / 50) st sq sym ℓ att tCap D missed) :
    P missed ≤ ENNReal.ofReal (1403 / (5 * 10 ^ 13)) := by
  let uR := mx0_ls_spk0_miss_le_uR
  let vR := mx0_ls_spk0_miss_le_vR
  let rR := mx0_ls_spk0_miss_le_rR
  let fo1 := mx0_ls_spk0_miss_le_fo1
  let fo2 := mx0_ls_spk0_miss_le_fo2
  let fo12 := mx0_ls_spk0_miss_le_fo12
  obtain ⟨huR, hvR, hstepR, hfo1_ge, hfo2_ge, hfo12_ge⟩ := mx0_ls_spk0_miss_le_prep
  exact
    evalK3_zeroBurst_miss_le hD (mixed0_delaySpecs) (mixed0_linkEpisodes)
      (by norm_num [mixed0_linkEpisodes, epWiredOut, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean]) (by rfl) hsch (Dnet := 4931 / 9600)
      (by rw [evalSpeakerOverhead_zero]; norm_num [piecewiseGrid5]) (by norm_num)
      (hDsym := (fun j' => mx0_ls_s0_dsym hD _ _)) (hD0 := (mx0_ls_s0_d0 hD _ _))
      (hD1 := (mx0_ls_s0_d1 hD _ _)) (hD2 := (mx0_ls_s0_d2 hD _ _))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (uR := uR) (vR := vR) (rR := rR) (fo1 := fo1) (fo2 := fo2) (fo12 := fo12)
      (by fin5_p uR) (by fin5_p vR) (by fin5_p vR) (by fin5_a vR) (by fin5_p rR) huR hvR hstepR
      (by norm_num [fo1]) (by fin5_m fo1) (by norm_num [fo1, mixed0_linkEpisodes, epWiredOut,
        TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]) hfo1_ge
      (by norm_num [fo2]) (by fin5_m fo2) (by norm_num [fo2, mixed0_linkEpisodes, epWiredOut,
        TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]) hfo2_ge
      (by norm_num [fo12]) (by fin5_m fo12) (by norm_num [fo12, mixed0_linkEpisodes, epWiredOut,
        TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]) hfo12_ge
      (pL01 := 7869 / 10 ^ 13) (pL02 := 4009 / 10 ^ 13) (pL012 := 1503 / 10 ^ 15)
      (pL01D2 := 329 / (125 * 10 ^ 11)) (pL02D1 := 2213 / (5 * 10 ^ 16)) (pL12D0 :=
        1351 / (5 * 10 ^ 20))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (abelRelBound_fin5_le (by norm_num [rR, fo1, mixed0_linkEpisodes, epWiredOut,
        TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
      (abelRelBound_fin5_le (by norm_num [rR, fo2, mixed0_linkEpisodes, epWiredOut,
        TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
      (abelRelBound_fin5_le (by norm_num [rR, fo12, mixed0_linkEpisodes, epWiredOut,
        TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
      (abelRelBound_fin5_le (by norm_num [rR, fo1, mixed0_linkEpisodes, epWiredOut,
        TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
      (abelRelBound_fin5_le (by norm_num [rR, fo2, mixed0_linkEpisodes, epWiredOut,
        TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
      (abelRelBound_fin5_le (by norm_num [rR, fo1, mixed0_linkEpisodes, epWiredOut,
        TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]))
      (by norm_num [fecArqK3MissBound, pairSelect, mixedSpeakerWifi, RegimeLayout.link, RegimeLayout.told,
        mkRegimeTold, wiredLink, asymLink, mixed0_linkEpisodes, epWiredOut, epZero, epWifiStorm,
        TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean])

private theorem mx1_ls_s1_dsym {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) P D)
    (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember mixedSpeakerWifi) (D ω) 0
        (mixedSpeakerWifi.told.host 1) t q (967 / 1920 - 4 / 125)} ≤ ENNReal.ofReal (117 / 625000) := by
  have hne : (0 : Fin 3) ≠ mixedSpeakerWifi.told.host 1 := by decide
  have hrtt : (mkRegimeMember mixedSpeakerWifi).roundTrip 0 (mixedSpeakerWifi.told.host 1)
      = 1 / 125 := rfl
  have hcc :
    (mkRegimeMember mixedSpeakerWifi).channelCoupling 0 (mixedSpeakerWifi.told.host 1) = 1 := by
    norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold, incidentTo]
  have hcf :
    (mkRegimeMember mixedSpeakerWifi).channelJitterFactor 0 (mixedSpeakerWifi.told.host 1) = 1 := by
    norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold, incidentTo]
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 5157 / 10 ^ 20, 4741 / 10 ^ 27, 1367 / 10 ^ 31, 6563 / 10 ^ 35, 161 / 10 ^ 36,
    1139 / 10 ^ 39]
  let v₂ : Fin 7 → ℝ := ![
    1 / 100, 1331 / (5 * 10 ^ 5), 6761 / 10 ^ 7, 27 / 156250, 4451 / 10 ^ 8, 579 / (5 * 10 ^ 7),
    3053 / 10 ^ 9]
  let u₂ : Fin 7 → ℝ := ![
    1001 / 10 ^ 5, 2663 / 10 ^ 6, 3381 / (5 * 10 ^ 6), 1729 / 10 ^ 7, 1113 / (25 * 10 ^ 6),
    1159 / 10 ^ 8, 1527 / (5 * 10 ^ 8)]
  let v₄ : Fin 7 → ℝ := ![
    1 / 100, 5291 / 10 ^ 6, 1331 / (5 * 10 ^ 5), 1341 / 10 ^ 6, 6761 / 10 ^ 7, 683 / (2 * 10 ^ 6),
    27 / 156250]
  let u₄ : Fin 7 → ℝ := ![
    1991 / 10 ^ 5, 319 / 40000, 3371 / 10 ^ 6, 24 / 15625, 733 / 10 ^ 6, 3597 / 10 ^ 7,
    1793 / 10 ^ 7]
  have hu₁ : ∀ k :
    Fin 7,
    min (mixed1_delaySpecs).hostTx.load ((mixed1_delaySpecs).hostTx.longer expNegQuad ((k.val :
    ℝ) * (604901 / 8697600))) ≤ u₁ k := by
    dsimp only [mixed1_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 7879 / (5 * 10 ^ 6), 23917 / (5 * 10 ^ 6)
    · ml1 epRtHost_valid epRtHost u₁, 27393 / 10 ^ 9, 5439 / (5 * 10 ^ 7)
    · ml1 epRtHost_valid epRtHost u₁, 20053 / 10 ^ 10, 85749 / 10 ^ 10
    · ml1 epRtHost_valid epRtHost u₁, 29673 / 10 ^ 11, 819 / (625 * 10 ^ 6)
    · ml1 epRtHost_valid epRtHost u₁, 2063 / (3125 * 10 ^ 7), 29673 / 10 ^ 11
    · ml1 epRtHost_valid epRtHost u₁, 19143 / 10 ^ 12, 87003 / 10 ^ 12
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (mixed1_delaySpecs).linkPause expNegQuad ((k.val :
    ℝ) * (604901 / 8697600)) ≤ v₂ k := by
    dsimp only [mixed1_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWifiLink v₂
    · sl1 epWifiLink_valid epWifiLink v₂, 70629 / 10 ^ 5, 18929 / 25000
    · sl1 epWifiLink_valid epWifiLink v₂, 12471 / 25000, 3583 / 6250
    · sl1 epWifiLink_valid epWifiLink v₂, 35233 / 10 ^ 5, 21703 / 50000
    · sl1 epWifiLink_valid epWifiLink v₂, 24887 / 10 ^ 5, 16433 / 50000
    · sl1 epWifiLink_valid epWifiLink v₂, 17583 / 10 ^ 5, 24887 / 10 ^ 5
    · sl1 epWifiLink_valid epWifiLink v₂, 12431 / 10 ^ 5, 589 / 3125
  have hv₄ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember mixedSpeakerWifi).channelCoupling 0
    (mixedSpeakerWifi.told.host 1)) (mixed1_delaySpecs).channelStorm expNegQuad ((k.val :
    ℝ) * (604901 / 8697600)) ≤ v₄ k := by
    rw [hcc]; dsimp only [mixed1_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWifiStorm v₄
    · sl1 epWifiStorm_valid epWifiStorm v₄, 84041 / 10 ^ 5, 17403 / 20000
    · sl1 epWifiStorm_valid epWifiStorm v₄, 70629 / 10 ^ 5, 18929 / 25000
    · sl1 epWifiStorm_valid epWifiStorm v₄, 59357 / 10 ^ 5, 16471 / 25000
    · sl1 epWifiStorm_valid epWifiStorm v₄, 12471 / 25000, 3583 / 6250
    · sl1 epWifiStorm_valid epWifiStorm v₄, 41923 / 10 ^ 5, 12471 / 25000
    · sl1 epWifiStorm_valid epWifiStorm v₄, 35233 / 10 ^ 5, 21703 / 50000
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (mixed1_delaySpecs).hostRx expNegQuad ((k.val :
    ℝ) * (604901 / 8697600)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep4 : ∀ k : Fin 7, abelConvAt u₂ v₄ k ≤ u₄ k := by abel7 u₂ v₄ u₄
  have hstep5 : abelConvAt u₄ u₁ (Fin.last 6) ≤ 897 / (5 * 10 ^ 6) :=
    abelConvAt_last_fin7 (by norm_num [u₄, u₁])
  mkj hj00 mixed1_jitterRates, mixed1_jitterRates, 1, 450, 7 / 151, 12887 / (2 * 10 ^ 6),
    689 / (2 * 10 ^ 9)
  mkj hj01 mixed1_jitterRates, mixed1_jitterRates, 2, 225, 7 / 151, 74113 / 10 ^ 6,
    1853 / (25 * 10 ^ 5)
  exact obsDelay6_chanStorm_le hD hne (mixed1_delaySpecs) (mixed1_jitterRates)
    (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    fromHost]) (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    fromHost])
    (h := 604901 / 8697600) (B_jit := 7 / 151) (q_ep := 897 / (5 * 10 ^ 6)) (q_jit :=
      7757 / 10 ^ 9) (θ₀₀ := 450) (θ₀₁ := 225)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p v₄) (by fin7_p v₄) (by fin7_a v₄) (by fin7_p u₄)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₄ hstep4 hv₅ hstep5
    (by norm_num [mixed1_jitterRates]) (by rw [hcf]; norm_num [mixed1_jitterRates])
    (by
      rw [hcf]; norm_num only
      have hl : (mixed1_delaySpecs).channelStorm.load = 1 / 100 := by
        norm_num [mixed1_delaySpecs, epWifiStorm, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      rw [hl]; linarith [hj00, hj01])
    (by norm_num) t q

private theorem mx1_ls_s1_d0 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) P D)
    (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember mixedSpeakerWifi) (D ω) 0
        (mixedSpeakerWifi.told.host 1) t q (967 / 1920)} ≤ ENNReal.ofReal (1389 / 10 ^ 7) := by
  have hne : (0 : Fin 3) ≠ mixedSpeakerWifi.told.host 1 := by decide
  have hrtt : (mkRegimeMember mixedSpeakerWifi).roundTrip 0 (mixedSpeakerWifi.told.host 1)
      = 1 / 125 := rfl
  have hcc :
    (mkRegimeMember mixedSpeakerWifi).channelCoupling 0 (mixedSpeakerWifi.told.host 1) = 1 := by
    norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold, incidentTo]
  have hcf :
    (mkRegimeMember mixedSpeakerWifi).channelJitterFactor 0 (mixedSpeakerWifi.told.host 1) = 1 := by
    norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold, incidentTo]
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 1 / (8 * 10 ^ 16), 4393 / (5 * 10 ^ 27), 2357 / 10 ^ 32, 1097 / 10 ^ 35,
    2643 / 10 ^ 38, 1849 / 10 ^ 40]
  let v₂ : Fin 7 → ℝ := ![
    1 / 100, 1211 / (5 * 10 ^ 5), 5599 / 10 ^ 7, 261 / (2 * 10 ^ 6), 3067 / 10 ^ 8, 73 / 10 ^ 7,
    1767 / 10 ^ 9]
  let u₂ : Fin 7 → ℝ := ![
    1001 / 10 ^ 5, 2423 / 10 ^ 6, 7 / 12500, 653 / (5 * 10 ^ 6), 767 / (25 * 10 ^ 6),
    7301 / 10 ^ 9, 221 / (125 * 10 ^ 6)]
  let v₄ : Fin 7 → ℝ := ![
    1 / 100, 2523 / (5 * 10 ^ 5), 1211 / (5 * 10 ^ 5), 291 / 250000, 5599 / 10 ^ 7, 27 / 10 ^ 5,
    261 / (2 * 10 ^ 6)]
  let u₄ : Fin 7 → ℝ := ![
    1991 / 10 ^ 5, 1499 / (2 * 10 ^ 5), 603 / (2 * 10 ^ 5), 329 / 250000, 1203 / (2 * 10 ^ 6),
    707 / (25 * 10 ^ 5), 27 / (2 * 10 ^ 5)]
  have hu₁ : ∀ k :
    Fin 7,
    min (mixed1_delaySpecs).hostTx.load ((mixed1_delaySpecs).hostTx.longer expNegQuad ((k.val :
    ℝ) * (2590711 / 34848000))) ≤ u₁ k := by
    dsimp only [mixed1_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 2211 / (2 * 10 ^ 6), 34779 / 10 ^ 7
    · ml1 epRtHost_valid epRtHost u₁, 1797 / 10 ^ 8, 9057 / (125 * 10 ^ 6)
    · ml1 epRtHost_valid epRtHost u₁, 12921 / 10 ^ 10, 3483 / (625 * 10 ^ 6)
    · ml1 epRtHost_valid epRtHost u₁, 18969 / 10 ^ 11, 84257 / 10 ^ 11
    · ml1 epRtHost_valid epRtHost u₁, 21009 / (5 * 10 ^ 11), 18969 / 10 ^ 11
    · ml1 epRtHost_valid epRtHost u₁, 243 / (2 * 10 ^ 10), 11083 / (2 * 10 ^ 11)
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (mixed1_delaySpecs).linkPause expNegQuad ((k.val :
    ℝ) * (2590711 / 34848000)) ≤ v₂ k := by
    dsimp only [mixed1_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWifiLink v₂
    · sl1 epWifiLink_valid epWifiLink v₂, 17239 / 25000, 74277 / 10 ^ 5
    · sl1 epWifiLink_valid epWifiLink v₂, 11887 / 25000, 55171 / 10 ^ 5
    · sl1 epWifiLink_valid epWifiLink v₂, 8197 / 25000, 40979 / 10 ^ 5
    · sl1 epWifiLink_valid epWifiLink v₂, 5653 / 25000, 30439 / 10 ^ 5
    · sl1 epWifiLink_valid epWifiLink v₂, 15601 / 10 ^ 5, 5653 / 25000
    · sl1 epWifiLink_valid epWifiLink v₂, 10773 / 10 ^ 5, 8401 / 50000
  have hv₄ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember mixedSpeakerWifi).channelCoupling 0
    (mixedSpeakerWifi.told.host 1)) (mixed1_delaySpecs).channelStorm expNegQuad ((k.val :
    ℝ) * (2590711 / 34848000)) ≤ v₄ k := by
    rw [hcc]; dsimp only [mixed1_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWifiStorm v₄
    · sl1 epWifiStorm_valid epWifiStorm v₄, 519 / 625, 10773 / 12500
    · sl1 epWifiStorm_valid epWifiStorm v₄, 17239 / 25000, 74277 / 10 ^ 5
    · sl1 epWifiStorm_valid epWifiStorm v₄, 2863 / 5000, 12803 / 20000
    · sl1 epWifiStorm_valid epWifiStorm v₄, 11887 / 25000, 55171 / 10 ^ 5
    · sl1 epWifiStorm_valid epWifiStorm v₄, 9871 / 25000, 11887 / 25000
    · sl1 epWifiStorm_valid epWifiStorm v₄, 8197 / 25000, 40979 / 10 ^ 5
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (mixed1_delaySpecs).hostRx expNegQuad ((k.val :
    ℝ) * (2590711 / 34848000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep4 : ∀ k : Fin 7, abelConvAt u₂ v₄ k ≤ u₄ k := by abel7 u₂ v₄ u₄
  have hstep5 : abelConvAt u₄ u₁ (Fin.last 6) ≤ 1351 / 10 ^ 7 :=
    abelConvAt_last_fin7 (by norm_num [u₄, u₁])
  mkj hj00 mixed1_jitterRates, mixed1_jitterRates, 1, 450, 6 / 121, 23623 / (5 * 10 ^ 6),
    2489 / (25 * 10 ^ 9)
  mkj hj01 mixed1_jitterRates, mixed1_jitterRates, 2, 225, 6 / 121, 1549 / 25000, 3621 / 10 ^ 7
  exact obsDelay6_chanStorm_le hD hne (mixed1_delaySpecs) (mixed1_jitterRates)
    (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    fromHost]) (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    fromHost])
    (h := 2590711 / 34848000) (B_jit := 6 / 121) (q_ep := 1351 / 10 ^ 7) (q_jit :=
      3721 / 10 ^ 9) (θ₀₀ := 450) (θ₀₁ := 225)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p v₄) (by fin7_p v₄) (by fin7_a v₄) (by fin7_p u₄)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₄ hstep4 hv₅ hstep5
    (by norm_num [mixed1_jitterRates]) (by rw [hcf]; norm_num [mixed1_jitterRates])
    (by
      rw [hcf]; norm_num only
      have hl : (mixed1_delaySpecs).channelStorm.load = 1 / 100 := by
        norm_num [mixed1_delaySpecs, epWifiStorm, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      rw [hl]; linarith [hj00, hj01])
    (by norm_num) t q

private theorem mx1_ls_s1_d1 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) P D)
    (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember mixedSpeakerWifi) (D ω) 0
        (mixedSpeakerWifi.told.host 1) t q (967 / 1920 - 11 / 50)} ≤ ENNReal.ofReal (593 / (5 * 10 ^ 5)) :=
          by
  have hne : (0 : Fin 3) ≠ mixedSpeakerWifi.told.host 1 := by decide
  have hrtt : (mkRegimeMember mixedSpeakerWifi).roundTrip 0 (mixedSpeakerWifi.told.host 1)
      = 1 / 125 := rfl
  have hcc :
    (mkRegimeMember mixedSpeakerWifi).channelCoupling 0 (mixedSpeakerWifi.told.host 1) = 1 := by
    norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold, incidentTo]
  have hcf :
    (mkRegimeMember mixedSpeakerWifi).channelJitterFactor 0 (mixedSpeakerWifi.told.host 1) = 1 := by
    norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold, incidentTo]
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 1653 / 10 ^ 15, 4269 / 10 ^ 21, 3357 / 10 ^ 25, 2497 / 10 ^ 28,
    1553 / (2 * 10 ^ 30), 637 / 10 ^ 32]
  let v₂ : Fin 7 → ℝ := ![
    1 / 100, 2431 / (5 * 10 ^ 5), 281 / 125000, 1041 / 10 ^ 6, 483 / 10 ^ 6, 449 / (2 * 10 ^ 6),
    523 / (5 * 10 ^ 6)]
  let u₂ : Fin 7 → ℝ := ![
    1001 / 10 ^ 5, 4863 / 10 ^ 6, 2249 / 10 ^ 6, 521 / (5 * 10 ^ 5), 4831 / 10 ^ 7,
    1123 / (5 * 10 ^ 6), 1047 / 10 ^ 7]
  let v₄ : Fin 7 → ℝ := ![
    1 / 100, 7153 / 10 ^ 6, 2431 / (5 * 10 ^ 5), 661 / (2 * 10 ^ 5), 281 / 125000, 153 / 10 ^ 5,
    1041 / 10 ^ 6]
  let u₄ : Fin 7 → ℝ := ![
    1991 / 10 ^ 5, 3 / 250, 3563 / (5 * 10 ^ 5), 437 / 10 ^ 5, 2753 / 10 ^ 6, 443 / 250000,
    1159 / 10 ^ 6]
  have hu₁ : ∀ k :
    Fin 7,
    min (mixed1_delaySpecs).hostTx.load ((mixed1_delaySpecs).hostTx.longer expNegQuad ((k.val :
    ℝ) * (1360951 / 34848000))) ≤ u₁ k := by
    dsimp only [mixed1_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 10549 / (5 * 10 ^ 5), 44629 / 10 ^ 6
    · ml1 epRtHost_valid epRtHost u₁, 10563 / (125 * 10 ^ 5), 13631 / (5 * 10 ^ 6)
    · ml1 epRtHost_valid epRtHost u₁, 9937 / (125 * 10 ^ 6), 30133 / 10 ^ 8
    · ml1 epRtHost_valid epRtHost u₁, 6559 / (5 * 10 ^ 8), 13361 / (25 * 10 ^ 7)
    · ml1 epRtHost_valid epRtHost u₁, 6193 / (2 * 10 ^ 9), 6559 / (5 * 10 ^ 8)
    · ml1 epRtHost_valid epRtHost u₁, 93161 / 10 ^ 11, 40421 / 10 ^ 10
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (mixed1_delaySpecs).linkPause expNegQuad ((k.val :
    ℝ) * (1360951 / 34848000)) ≤ v₂ k := by
    dsimp only [mixed1_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWifiLink v₂
    · sl1 epWifiLink_valid epWifiLink v₂, 41131 / 50000, 42769 / 50000
    · sl1 epWifiLink_valid epWifiLink v₂, 6767 / 10000, 73167 / 10 ^ 5
    · sl1 epWifiLink_valid epWifiLink v₂, 27833 / 50000, 12517 / 20000
    · sl1 epWifiLink_valid epWifiLink v₂, 1431 / 3125, 26767 / 50000
    · sl1 epWifiLink_valid epWifiLink v₂, 37669 / 10 ^ 5, 1431 / 3125
    · sl1 epWifiLink_valid epWifiLink v₂, 7747 / 25000, 39169 / 10 ^ 5
  have hv₄ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember mixedSpeakerWifi).channelCoupling 0
    (mixedSpeakerWifi.told.host 1)) (mixed1_delaySpecs).channelStorm expNegQuad ((k.val :
    ℝ) * (1360951 / 34848000)) ≤ v₄ k := by
    rw [hcc]; dsimp only [mixed1_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWifiStorm v₄
    · sl1 epWifiStorm_valid epWifiStorm v₄, 90699 / 10 ^ 5, 92487 / 10 ^ 5
    · sl1 epWifiStorm_valid epWifiStorm v₄, 41131 / 50000, 42769 / 50000
    · sl1 epWifiStorm_valid epWifiStorm v₄, 7461 / 10000, 79111 / 10 ^ 5
    · sl1 epWifiStorm_valid epWifiStorm v₄, 6767 / 10000, 73167 / 10 ^ 5
    · sl1 epWifiStorm_valid epWifiStorm v₄, 491 / 800, 6767 / 10000
    · sl1 epWifiStorm_valid epWifiStorm v₄, 27833 / 50000, 12517 / 20000
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (mixed1_delaySpecs).hostRx expNegQuad ((k.val :
    ℝ) * (1360951 / 34848000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep4 : ∀ k : Fin 7, abelConvAt u₂ v₄ k ≤ u₄ k := by abel7 u₂ v₄ u₄
  have hstep5 : abelConvAt u₄ u₁ (Fin.last 6) ≤ 29 / 25000 :=
    abelConvAt_last_fin7 (by norm_num [u₄, u₁])
  mkj hj00 mixed1_jitterRates, mixed1_jitterRates, 1, 450, 5 / 121, 1063 / 10 ^ 5,
    319 / (125 * 10 ^ 6)
  mkj hj01 mixed1_jitterRates, mixed1_jitterRates, 2, 225, 5 / 121, 19623 / (2 * 10 ^ 5),
    2277 / 10 ^ 6
  exact obsDelay6_chanStorm_le hD hne (mixed1_delaySpecs) (mixed1_jitterRates)
    (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    fromHost]) (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    fromHost])
    (h := 1360951 / 34848000) (B_jit := 5 / 121) (q_ep := 29 / 25000) (q_jit :=
      2533 / 10 ^ 8) (θ₀₀ := 450) (θ₀₁ := 225)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p v₄) (by fin7_p v₄) (by fin7_a v₄) (by fin7_p u₄)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₄ hstep4 hv₅ hstep5
    (by norm_num [mixed1_jitterRates]) (by rw [hcf]; norm_num [mixed1_jitterRates])
    (by
      rw [hcf]; norm_num only
      have hl : (mixed1_delaySpecs).channelStorm.load = 1 / 100 := by
        norm_num [mixed1_delaySpecs, epWifiStorm, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      rw [hl]; linarith [hj00, hj01])
    (by norm_num) t q

private theorem mx1_ls_s1_d2 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) P D)
    (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember mixedSpeakerWifi) (D ω) 0
        (mixedSpeakerWifi.told.host 1) t q (967 / 1920 - 2 * (11 / 50))} ≤ ENNReal.ofReal (71 / 4000) := by
  have hne : (0 : Fin 3) ≠ mixedSpeakerWifi.told.host 1 := by decide
  have hrtt : (mkRegimeMember mixedSpeakerWifi).roundTrip 0 (mixedSpeakerWifi.told.host 1)
      = 1 / 125 := rfl
  have hcc :
    (mkRegimeMember mixedSpeakerWifi).channelCoupling 0 (mixedSpeakerWifi.told.host 1) = 1 := by
    norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold, incidentTo]
  have hcf :
    (mkRegimeMember mixedSpeakerWifi).channelJitterFactor 0 (mixedSpeakerWifi.told.host 1) = 1 := by
    norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold, incidentTo]
  let u₁ : Fin 7 → ℝ := ![
    1 / 120000, 4943 / (5 * 10 ^ 9), 1173 / 10 ^ 10, 1393 / 10 ^ 11, 831 / (5 * 10 ^ 11),
    2007 / 10 ^ 13, 1243 / (5 * 10 ^ 13)]
  let v₂ : Fin 7 → ℝ := ![
    1 / 100, 9473 / 10 ^ 6, 2131 / 250000, 7671 / 10 ^ 6, 863 / 125000, 6213 / 10 ^ 6, 699 / 125000]
  let u₂ : Fin 7 → ℝ := ![
    1001 / 10 ^ 5, 4737 / (5 * 10 ^ 5), 341 / 40000, 959 / 125000, 1381 / (2 * 10 ^ 5),
    3107 / (5 * 10 ^ 5), 5593 / 10 ^ 6]
  let v₄ : Fin 7 → ℝ := ![
    1 / 100, 4993 / (5 * 10 ^ 5), 9473 / 10 ^ 6, 4493 / (5 * 10 ^ 5), 2131 / 250000, 8087 / 10 ^ 6,
    7671 / 10 ^ 6]
  let u₄ : Fin 7 → ℝ := ![
    1991 / 10 ^ 5, 1937 / 10 ^ 5, 56 / 3125, 83 / 5000, 769 / 50000, 713 / 50000, 1323 / 10 ^ 5]
  have hu₁ : ∀ k :
    Fin 7,
    min (mixed1_delaySpecs).hostTx.load ((mixed1_delaySpecs).hostTx.longer expNegQuad ((k.val :
    ℝ) * (259399 / 48672000))) ≤ u₁ k := by
    dsimp only [mixed1_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost u₁
    · ml1 epRtHost_valid epRtHost u₁, 58687 / 10 ^ 5, 8161 / 12500
    · ml1 epRtHost_valid epRtHost u₁, 34443 / 10 ^ 5, 21313 / 50000
    · ml1 epRtHost_valid epRtHost u₁, 10109 / 50000, 27831 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 5941 / 50000, 18177 / 10 ^ 5
    · ml1 epRtHost_valid epRtHost u₁, 35023 / (5 * 10 ^ 5), 5941 / 50000
    · ml1 epRtHost_valid epRtHost u₁, 2597 / 62500, 1216 / 15625
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (mixed1_delaySpecs).linkPause expNegQuad ((k.val :
    ℝ) * (259399 / 48672000)) ≤ v₂ k := by
    dsimp only [mixed1_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWifiLink v₂
    · sl1 epWifiLink_valid epWifiLink v₂, 97371 / 10 ^ 5, 97891 / 10 ^ 5
    · sl1 epWifiLink_valid epWifiLink v₂, 9481 / 10000, 47913 / 50000
    · sl1 epWifiLink_valid epWifiLink v₂, 92317 / 10 ^ 5, 18761 / 20000
    · sl1 epWifiLink_valid epWifiLink v₂, 8989 / 10000, 91827 / 10 ^ 5
    · sl1 epWifiLink_valid epWifiLink v₂, 43763 / 50000, 8989 / 10000
    · sl1 epWifiLink_valid epWifiLink v₂, 3409 / 4000, 43997 / 50000
  have hv₄ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember mixedSpeakerWifi).channelCoupling 0
    (mixedSpeakerWifi.told.host 1)) (mixed1_delaySpecs).channelStorm expNegQuad ((k.val :
    ℝ) * (259399 / 48672000)) ≤ v₄ k := by
    rw [hcc]; dsimp only [mixed1_delaySpecs]; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sl0 epWifiStorm v₄
    · sl1 epWifiStorm_valid epWifiStorm v₄, 98677 / 10 ^ 5, 4947 / 5000
    · sl1 epWifiStorm_valid epWifiStorm v₄, 97371 / 10 ^ 5, 97891 / 10 ^ 5
    · sl1 epWifiStorm_valid epWifiStorm v₄, 48041 / 50000, 96853 / 10 ^ 5
    · sl1 epWifiStorm_valid epWifiStorm v₄, 9481 / 10000, 47913 / 50000
    · sl1 epWifiStorm_valid epWifiStorm v₄, 23389 / 25000, 9481 / 10000
    · sl1 epWifiStorm_valid epWifiStorm v₄, 92317 / 10 ^ 5, 18761 / 20000
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (mixed1_delaySpecs).hostRx expNegQuad ((k.val :
    ℝ) * (259399 / 48672000)) ≤ u₁ k :=
    fun k => ep_scaledLonger_of_pos zero_lt_one (by dsimp only [wiredLan_delaySpecs, asymLan_delaySpecs, mixed0_delaySpecs, mixed1_delaySpecs] at hu₁ ⊢; simpa only [div_one] using hu₁ k)
  have hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k := by abel7 u₁ v₂ u₂
  have hstep4 : ∀ k : Fin 7, abelConvAt u₂ v₄ k ≤ u₄ k := by abel7 u₂ v₄ u₄
  have hstep5 : abelConvAt u₄ u₁ (Fin.last 6) ≤ 331 / 25000 :=
    abelConvAt_last_fin7 (by norm_num [u₄, u₁])
  mkj hj00 mixed1_jitterRates, mixed1_jitterRates, 1, 400, 4 / 169, 5879 / 62500,
    1773 / (5 * 10 ^ 5)
  mkj hj01 mixed1_jitterRates, mixed1_jitterRates, 2, 200, 4 / 169, 957 / 3125, 1193 / 12500
  exact obsDelay6_chanStorm_le hD hne (mixed1_delaySpecs) (mixed1_jitterRates)
    (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    fromHost]) (by norm_num [mkRegimeMember, mixedSpeakerWifi, RegimeLayout.told, mkRegimeTold,
    fromHost])
    (h := 259399 / 48672000) (B_jit := 4 / 169) (q_ep := 331 / 25000) (q_jit :=
      4501 / 10 ^ 6) (θ₀₀ := 400) (θ₀₁ := 200)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p u₁) (by fin7_p v₂) (by fin7_p v₂) (by fin7_a v₂) (by fin7_p u₂)
    (by fin7_p v₄) (by fin7_p v₄) (by fin7_a v₄) (by fin7_p u₄)
    (by fin7_p u₁) (by fin7_p u₁) (by fin7_a u₁)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₄ hstep4 hv₅ hstep5
    (by norm_num [mixed1_jitterRates]) (by rw [hcf]; norm_num [mixed1_jitterRates])
    (by
      rw [hcf]; norm_num only
      have hl : (mixed1_delaySpecs).channelStorm.load = 1 / 100 := by
        norm_num [mixed1_delaySpecs, epWifiStorm, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      rw [hl]; linarith [hj00, hj01])
    (by norm_num) t q

private theorem mx1_ls_spk1_miss_le_ho_cramer :
    epBusyCramer epWifiOut expNegQuad (0) ≤ 3 / 400 ∧
    epTwiceCramer epWifiOut expNegQuad (0) ≤ 3 / 400 ∧
    epBusyCramer epWifiOut expNegQuad (11 / 200) ≤ 54557 / 10 ^ 7 ∧
    epTwiceCramer epWifiOut expNegQuad (11 / 200) ≤ 689 / 125000 ∧
    epBusyCramer epWifiOut expNegQuad (11 / 100) ≤ 38431 / 10 ^ 7 ∧
    epTwiceCramer epWifiOut expNegQuad (11 / 100) ≤ 19497 / (5 * 10 ^ 6) ∧
    epBusyCramer epWifiOut expNegQuad (33 / 200) ≤ 13573 / (5 * 10 ^ 6) ∧
    epTwiceCramer epWifiOut expNegQuad (33 / 200) ≤ 27709 / 10 ^ 7 ∧
    epBusyCramer epWifiOut expNegQuad (11 / 50) ≤ 3847 / (2 * 10 ^ 6) ∧
    epTwiceCramer epWifiOut expNegQuad (11 / 50) ≤ 9899 / (5 * 10 ^ 6) ∧
    epBusyCramer epWifiOut expNegQuad (11 / 40) ≤ 13673 / 10 ^ 7 ∧
    epTwiceCramer epWifiOut expNegQuad (11 / 40) ≤ 3559 / (25 * 10 ^ 5) ∧
    epBusyCramer epWifiOut expNegQuad (33 / 100) ≤ 12191 / (125 * 10 ^ 5) ∧
    epTwiceCramer epWifiOut expNegQuad (33 / 100) ≤ 2579 / (25 * 10 ^ 5) ∧
    epBusyCramer epWifiOut expNegQuad (77 / 200) ≤ 8729 / (125 * 10 ^ 5) ∧
    epTwiceCramer epWifiOut expNegQuad (77 / 200) ≤ 75457 / 10 ^ 8 ∧
    epBusyCramer epWifiOut expNegQuad (11 / 25) ≤ 10039 / (2 * 10 ^ 7) ∧
    epTwiceCramer epWifiOut expNegQuad (11 / 25) ≤ 2791 / (5 * 10 ^ 6) := by
  mkB0 hoB_0 ho2_0 epWifiOut, 0, 3 / 400, 3 / 400
  mkB1 hoB_1 ho2_1 epWifiOut_valid epWifiOut, 11 / 200, 54557 / 10 ^ 7, 689 / 125000,
    53967 / 10 ^ 7, 24983 / 25000, 93327 / 10 ^ 5, 91241 / 10 ^ 5, 931 / 1000
  mkB1 hoB_2 ho2_2 epWifiOut_valid epWifiOut, 11 / 100, 38431 / 10 ^ 7, 19497 / (5 * 10 ^ 6),
    37519 / 10 ^ 7, 99863 / 10 ^ 5, 87099 / 10 ^ 5, 333 / 400, 21669 / 25000
  mkB1 hoB_3 ho2_3 epWifiOut_valid epWifiOut, 33 / 200, 13573 / (5 * 10 ^ 6), 27709 / 10 ^ 7,
    26089 / 10 ^ 7, 49897 / 50000, 81287 / 10 ^ 5, 37979 / 50000, 16139 / 20000
  mkB1 hoB_4 ho2_4 epWifiOut_valid epWifiOut, 11 / 50, 3847 / (2 * 10 ^ 6), 9899 / (5 * 10 ^ 6),
    18147 / 10 ^ 7, 49863 / 50000, 75863 / 10 ^ 5, 13861 / 20000, 75127 / 10 ^ 5
  mkB1 hoB_5 ho2_5 epWifiOut_valid epWifiOut, 11 / 40, 13673 / 10 ^ 7, 3559 / (25 * 10 ^ 5),
    101 / 80000, 99657 / 10 ^ 5, 177 / 250, 31617 / 50000, 69943 / 10 ^ 5
  mkB1 hoB_6 ho2_6 epWifiOut_valid epWifiOut, 33 / 100, 12191 / (125 * 10 ^ 5),
    2579 / (25 * 10 ^ 5), 43931 / (5 * 10 ^ 7), 99589 / 10 ^ 5, 16519 / 25000, 11539 / 20000,
    16279 / 25000
  mkB1 hoB_7 ho2_7 epWifiOut_valid epWifiOut, 77 / 200, 8729 / (125 * 10 ^ 5), 75457 / 10 ^ 8,
    15293 / (25 * 10 ^ 6), 622 / 625, 61667 / 10 ^ 5, 26321 / 50000, 60623 / 10 ^ 5
  mkB1 hoB_8 ho2_8 epWifiOut_valid epWifiOut, 11 / 25, 10039 / (2 * 10 ^ 7), 2791 / (5 * 10 ^ 6),
    42603 / 10 ^ 8, 24863 / 25000, 57551 / 10 ^ 5, 48031 / 10 ^ 5, 1411 / 2500
  exact ⟨hoB_0, ho2_0, hoB_1, ho2_1, hoB_2, ho2_2, hoB_3, ho2_3, hoB_4, ho2_4, hoB_5, ho2_5, hoB_6, ho2_6, hoB_7, ho2_7, hoB_8, ho2_8⟩

private theorem mx1_ls_spk1_miss_le_hc_cramer :
    epBusyCramer epWifiStorm expNegQuad (0) ≤ 1 / 100 ∧
    epTwiceCramer epWifiStorm expNegQuad (0) ≤ 1 / 100 ∧
    epBusyCramer epWifiStorm expNegQuad (11 / 200) ≤ 62659 / 10 ^ 7 ∧
    epTwiceCramer epWifiStorm expNegQuad (11 / 200) ≤ 63659 / 10 ^ 7 ∧
    epBusyCramer epWifiStorm expNegQuad (11 / 100) ≤ 7519 / (2 * 10 ^ 6) ∧
    epTwiceCramer epWifiStorm expNegQuad (11 / 100) ≤ 7719 / (2 * 10 ^ 6) ∧
    epBusyCramer epWifiStorm expNegQuad (33 / 200) ≤ 11377 / (5 * 10 ^ 6) ∧
    epTwiceCramer epWifiStorm expNegQuad (33 / 200) ≤ 11877 / (5 * 10 ^ 6) ∧
    epBusyCramer epWifiStorm expNegQuad (11 / 50) ≤ 13901 / 10 ^ 7 ∧
    epTwiceCramer epWifiStorm expNegQuad (11 / 50) ≤ 14901 / 10 ^ 7 ∧
    epBusyCramer epWifiStorm expNegQuad (11 / 40) ≤ 3431 / (4 * 10 ^ 6) ∧
    epTwiceCramer epWifiStorm expNegQuad (11 / 40) ≤ 3831 / (4 * 10 ^ 6) ∧
    epBusyCramer epWifiStorm expNegQuad (33 / 100) ≤ 53467 / 10 ^ 8 ∧
    epTwiceCramer epWifiStorm expNegQuad (33 / 100) ≤ 63467 / 10 ^ 8 ∧
    epBusyCramer epWifiStorm expNegQuad (77 / 200) ≤ 3367 / 10 ^ 7 ∧
    epTwiceCramer epWifiStorm expNegQuad (77 / 200) ≤ 4367 / 10 ^ 7 ∧
    epBusyCramer epWifiStorm expNegQuad (11 / 25) ≤ 21417 / 10 ^ 8 ∧
    epTwiceCramer epWifiStorm expNegQuad (11 / 25) ≤ 31417 / 10 ^ 8 := by
  mkB0 hcB_0 hc2_0 epWifiStorm, 0, 1 / 100, 1 / 100
  mkB1 hcB_1 hc2_1 epWifiStorm_valid epWifiStorm, 11 / 200, 62659 / 10 ^ 7, 63659 / 10 ^ 7,
    61087 / 10 ^ 7, 99863 / 10 ^ 5, 45039 / 50000, 43577 / 50000, 5599 / 6250
  mkB1 hcB_2 hc2_2 epWifiStorm_valid epWifiStorm, 11 / 100, 7519 / (2 * 10 ^ 6),
    7719 / (2 * 10 ^ 6), 2217 / 625000, 49863 / 50000, 4057 / 5000, 37979 / 50000, 20063 / 25000
  mkB1 hcB_3 hc2_3 epWifiStorm_valid epWifiStorm, 33 / 200, 11377 / (5 * 10 ^ 6),
    11877 / (5 * 10 ^ 6), 5153 / (25 * 10 ^ 5), 99589 / 10 ^ 5, 73089 / 10 ^ 5, 331 / 500,
    71893 / 10 ^ 5
  mkB1 hcB_4 hc2_4 epWifiStorm_valid epWifiStorm, 11 / 50, 13901 / 10 ^ 7, 14901 / 10 ^ 7,
    5993 / (5 * 10 ^ 6), 24863 / 25000, 65837 / 10 ^ 5, 11539 / 20000, 16101 / 25000
  mkB1 hcB_5 hc2_5 epWifiStorm_valid epWifiStorm, 11 / 40, 3431 / (4 * 10 ^ 6),
    3831 / (4 * 10 ^ 6), 17441 / (25 * 10 ^ 6), 19863 / 20000, 7413 / 12500, 12571 / 25000,
    11539 / 20000
  mkB1 hcB_6 hc2_6 epWifiStorm_valid epWifiStorm, 33 / 100, 53467 / 10 ^ 8, 63467 / 10 ^ 8,
    40641 / 10 ^ 8, 99179 / 10 ^ 5, 2671 / 5000, 2739 / 6250, 25843 / 50000
  mkB1 hcB_7 hc2_7 epWifiStorm_valid epWifiStorm, 77 / 200, 3367 / 10 ^ 7, 4367 / 10 ^ 7,
    237 / 10 ^ 6, 99043 / 10 ^ 5, 48119 / 10 ^ 5, 19097 / 50000, 23151 / 50000
  mkB1 hcB_8 hc2_8 epWifiStorm_valid epWifiStorm, 11 / 25, 21417 / 10 ^ 8, 31417 / 10 ^ 8,
    13837 / 10 ^ 8, 98907 / 10 ^ 5, 8669 / 20000, 4161 / 12500, 41479 / 10 ^ 5
  exact ⟨hcB_0, hc2_0, hcB_1, hc2_1, hcB_2, hc2_2, hcB_3, hc2_3, hcB_4, hc2_4, hcB_5, hc2_5, hcB_6, hc2_6, hcB_7, hc2_7, hcB_8, hc2_8⟩

private theorem mx1_ls_spk1_miss_le_hl_cramer :
    epBusyCramer epWifiBurst expNegQuad (0) ≤ 1 / 50 ∧
    epTwiceCramer epWifiBurst expNegQuad (0) ≤ 1 / 50 ∧
    epBusyCramer epWifiBurst expNegQuad (11 / 200) ≤ 271 / 40000 ∧
    epTwiceCramer epWifiBurst expNegQuad (11 / 200) ≤ 287 / 40000 ∧
    epBusyCramer epWifiBurst expNegQuad (11 / 100) ≤ 2859 / 1250000 ∧
    epTwiceCramer epWifiBurst expNegQuad (11 / 100) ≤ 3359 / 1250000 ∧
    epBusyCramer epWifiBurst expNegQuad (33 / 200) ≤ 1687 / (2 * 10 ^ 6) ∧
    epTwiceCramer epWifiBurst expNegQuad (33 / 200) ≤ 2487 / (2 * 10 ^ 6) ∧
    epBusyCramer epWifiBurst expNegQuad (11 / 50) ≤ 16537 / (5 * 10 ^ 7) ∧
    epTwiceCramer epWifiBurst expNegQuad (11 / 50) ≤ 36537 / (5 * 10 ^ 7) ∧
    epBusyCramer epWifiBurst expNegQuad (11 / 40) ≤ 6711 / (5 * 10 ^ 7) ∧
    epTwiceCramer epWifiBurst expNegQuad (11 / 40) ≤ 26711 / (5 * 10 ^ 7) ∧
    epBusyCramer epWifiBurst expNegQuad (33 / 100) ≤ 13827 / (25 * 10 ^ 7) ∧
    epTwiceCramer epWifiBurst expNegQuad (33 / 100) ≤ 45531 / 10 ^ 8 ∧
    epBusyCramer epWifiBurst expNegQuad (77 / 200) ≤ 11447 / (5 * 10 ^ 8) ∧
    epTwiceCramer epWifiBurst expNegQuad (77 / 200) ≤ 4229 / 10 ^ 7 ∧
    epBusyCramer epWifiBurst expNegQuad (11 / 25) ≤ 86581 / 10 ^ 10 ∧
    epTwiceCramer epWifiBurst expNegQuad (11 / 25) ≤ 20433 / (5 * 10 ^ 7) := by
  mkB0 hlB_0 hl2_0 epWifiBurst, 0, 1 / 50, 1 / 50
  mkB1 hlB_1 hl2_1 epWifiBurst_valid epWifiBurst, 11 / 200, 271 / 40000, 287 / 40000,
    57967 / 10 ^ 7, 19863 / 20000, 19519 / 25000, 70911 / 10 ^ 5, 37979 / 50000
  mkB1 hlB_2 hl2_2 epWifiBurst_valid epWifiBurst, 11 / 100, 2859 / 1250000, 3359 / 1250000,
    15249 / 10 ^ 7, 19727 / 20000, 30479 / 50000, 12571 / 25000, 11539 / 20000
  mkB1 hlB_3 hl2_3 epWifiBurst_valid epWifiBurst, 33 / 200, 1687 / (2 * 10 ^ 6),
    2487 / (2 * 10 ^ 6), 40527 / 10 ^ 8, 97959 / 10 ^ 5, 47593 / 10 ^ 5, 35657 / 10 ^ 5, 2739 / 6250
  mkB1 hlB_4 hl2_4 epWifiBurst_valid epWifiBurst, 11 / 50, 16537 / (5 * 10 ^ 7),
    36537 / (5 * 10 ^ 7), 10907 / 10 ^ 8, 12161 / 12500, 37159 / 10 ^ 5, 25287 / 10 ^ 5,
    4161 / 12500
  mkB1 hlB_5 hl2_5 epWifiBurst_valid epWifiBurst, 11 / 40, 6711 / (5 * 10 ^ 7),
    26711 / (5 * 10 ^ 7), 29789 / 10 ^ 9, 96621 / 10 ^ 5, 29013 / 10 ^ 5, 17937 / 10 ^ 5,
    25287 / 10 ^ 5
  mkB1 hlB_6 hl2_6 epWifiBurst_valid epWifiBurst, 33 / 100, 13827 / (25 * 10 ^ 7), 45531 / 10 ^ 8,
    41407 / (5 * 10 ^ 9), 95959 / 10 ^ 5, 11327 / 50000, 12731 / 10 ^ 5, 4803 / 25000
  mkB1 hlB_7 hl2_7 epWifiBurst_valid epWifiBurst, 77 / 200, 11447 / (5 * 10 ^ 8), 4229 / 10 ^ 7,
    23493 / 10 ^ 10, 47651 / 50000, 4423 / 25000, 4523 / 50000, 14601 / 10 ^ 5
  mkB1 hlB_8 hl2_8 epWifiBurst_valid epWifiBurst, 11 / 25, 86581 / 10 ^ 10, 20433 / (5 * 10 ^ 7),
    68177 / 10 ^ 11, 94649 / 10 ^ 5, 6911 / 50000, 32201 / (5 * 10 ^ 5), 11103 / 10 ^ 5
  exact ⟨hlB_0, hl2_0, hlB_1, hl2_1, hlB_2, hl2_2, hlB_3, hl2_3, hlB_4, hl2_4, hlB_5, hl2_5, hlB_6, hl2_6, hlB_7, hl2_7, hlB_8, hl2_8⟩

private abbrev mx1_ls_spk1_miss_le_uR : Fin 5 → ℝ := ![
    1 / 120000, 2713 / (5 * 10 ^ 17), 311 / (2 * 10 ^ 23), 6137 / 10 ^ 29, 3381 / 10 ^ 32]
private abbrev mx1_ls_spk1_miss_le_vR : Fin 5 → ℝ := ![1 / 100, 887 / 250000, 1199 / 10 ^ 6, 813 / (2 * 10 ^ 6), 173 / 1250000]
private abbrev mx1_ls_spk1_miss_le_rR : Fin 5 → ℝ := ![
    1001 / 10 ^ 5, 3549 / 10 ^ 6, 3 / 2500, 2033 / (5 * 10 ^ 6), 277 / (2 * 10 ^ 6)]
private abbrev mx1_ls_spk1_miss_le_fL01 : Fin 5 → ℝ := ![31 / 15625, 2777 / 10 ^ 6, 3913 / 10 ^ 6, 5561 / 10 ^ 6, 77 / 10000]
private abbrev mx1_ls_spk1_miss_le_fL02 : Fin 5 → ℝ := ![
    2807 / (5 * 10 ^ 6), 3789 / (5 * 10 ^ 6), 207 / (2 * 10 ^ 5), 357 / 250000, 31 / 15625]
private abbrev mx1_ls_spk1_miss_le_fL012 : Fin 5 → ℝ := ![
    2661 / (5 * 10 ^ 6), 463 / 625000, 517 / (5 * 10 ^ 5), 357 / 250000, 31 / 15625]
private abbrev mx1_ls_spk1_miss_le_fS01 : Fin 5 → ℝ := ![1491 / 10 ^ 6, 297 / 125000, 193 / 50000, 3183 / (5 * 10 ^ 5), 1 / 100]
private abbrev mx1_ls_spk1_miss_le_fS02 : Fin 5 → ℝ := ![
    1571 / (5 * 10 ^ 6), 4367 / 10 ^ 7, 6347 / 10 ^ 7, 4789 / (5 * 10 ^ 6), 1491 / 10 ^ 6]
private abbrev mx1_ls_spk1_miss_le_fo1 : Fin 5 → ℝ := ![99 / 50000, 2771 / 10 ^ 6, 39 / 10000, 689 / 125000, 3 / 400]
private abbrev mx1_ls_spk1_miss_le_fo2 : Fin 5 → ℝ := ![
    2791 / (5 * 10 ^ 6), 3773 / (5 * 10 ^ 6), 129 / 125000, 89 / 62500, 99 / 50000]
private abbrev mx1_ls_spk1_miss_le_fl1 : Fin 5 → ℝ := ![1827 / (25 * 10 ^ 5), 311 / 250000, 42 / 15625, 287 / 40000, 1 / 50]
private abbrev mx1_ls_spk1_miss_le_fl2 : Fin 5 → ℝ := ![
    4087 / 10 ^ 7, 4229 / 10 ^ 7, 2277 / (5 * 10 ^ 6), 5343 / 10 ^ 7, 1827 / (25 * 10 ^ 5)]

private theorem mx1_ls_spk1_miss_le_prep :
    (∀ k : Fin 5, min epRtHost.load (epRtHost.longer expNegQuad ((k.val :
    ℝ) * ((11 / 50) / 4))) ≤ mx1_ls_spk1_miss_le_uR k) ∧ (∀ k : Fin 5, scaledLonger 1 epWifiLink expNegQuad ((k.val :
    ℝ) * ((11 / 50) / 4)) ≤ mx1_ls_spk1_miss_le_vR k) ∧ (∀ k : Fin 5, abelConvAt mx1_ls_spk1_miss_le_uR mx1_ls_spk1_miss_le_vR k ≤ mx1_ls_spk1_miss_le_rR k) ∧ (∀ k :
    Fin 5,
    lossTwiceCramer expNegQuad epWifiOut epZero epWifiStorm epWifiBurst (max 0 (11 / 50 - (k.val :
    ℝ) * ((11 / 50) / 4))) ≤ mx1_ls_spk1_miss_le_fL01 k) ∧ (∀ k :
    Fin 5,
    lossTwiceCramer expNegQuad epWifiOut epZero epWifiStorm epWifiBurst (max 0 (2 * (11 / 50) -
    (k.val : ℝ) * ((11 / 50) / 4))) ≤ mx1_ls_spk1_miss_le_fL02 k) ∧ (∀ k :
    Fin 5, stormTwiceCramer expNegQuad epZero epWifiStorm (max 0 (11 / 50 - (k.val :
    ℝ) * ((11 / 50) / 4))) ≤ mx1_ls_spk1_miss_le_fS01 k) ∧ (∀ k :
    Fin 5, stormTwiceCramer expNegQuad epZero epWifiStorm (max 0 (2 * (11 / 50) - (k.val :
    ℝ) * ((11 / 50) / 4))) ≤ mx1_ls_spk1_miss_le_fS02 k) ∧ (∀ k : Fin 5, epTwiceCramer epWifiOut expNegQuad (max 0 (11 / 50 - (k.val :
    ℝ) * ((11 / 50) / 4))) ≤ mx1_ls_spk1_miss_le_fo1 k) ∧ (∀ k : Fin 5, epTwiceCramer epWifiOut expNegQuad (max 0 (2 * (11 / 50) - (k.val :
    ℝ) * ((11 / 50) / 4))) ≤ mx1_ls_spk1_miss_le_fo2 k) ∧ (∀ k : Fin 5, epTwiceCramer epWifiBurst expNegQuad (max 0 (11 / 50 - (k.val :
    ℝ) * ((11 / 50) / 4))) ≤ mx1_ls_spk1_miss_le_fl1 k) ∧ (∀ k : Fin 5, epTwiceCramer epWifiBurst expNegQuad (max 0 (2 * (11 / 50) - (k.val :
    ℝ) * ((11 / 50) / 4))) ≤ mx1_ls_spk1_miss_le_fl2 k) ∧ (∀ k :
    Fin 5,
    lossThreeCramer expNegQuad epWifiOut epZero epWifiStorm epWifiBurst (max 0 (11 / 50 - (k.val :
    ℝ) * ((11 / 50) / 4))) (max 0 (11 / 50 - (k.val :
    ℝ) * ((11 / 50) / 4))) (max 0 (2 * (11 / 50) - (k.val : ℝ) * ((11 / 50) / 4))) ≤ mx1_ls_spk1_miss_le_fL012 k) := by
  let uR : Fin 5 → ℝ := mx1_ls_spk1_miss_le_uR
  let vR : Fin 5 → ℝ := mx1_ls_spk1_miss_le_vR
  let rR : Fin 5 → ℝ := mx1_ls_spk1_miss_le_rR
  have huR : ∀ k : Fin 5, min epRtHost.load (epRtHost.longer expNegQuad ((k.val :
    ℝ) * ((11 / 50) / 4))) ≤ uR k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · ml0 epRtHost uR
    · ml1 epRtHost_valid epRtHost uR, 50487 / 10 ^ 7, 533 / 40000
    · ml1 epRtHost_valid epRtHost uR, 729 / 6250000, 8667 / (2 * 10 ^ 7)
    · ml1 epRtHost_valid epRtHost uR, 92361 / 10 ^ 10, 38037 / 10 ^ 9
    · ml1 epRtHost_valid epRtHost uR, 7071 / (5 * 10 ^ 9), 60893 / 10 ^ 10
  have hvR : ∀ k : Fin 5, scaledLonger 1 epWifiLink expNegQuad ((k.val :
    ℝ) * ((11 / 50) / 4)) ≤ vR k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · sl0 epWifiLink vR
    · sl1 epWifiLink_valid epWifiLink vR, 37979 / 50000, 20063 / 25000
    · sl1 epWifiLink_valid epWifiLink vR, 11539 / 20000, 16101 / 25000
    · sl1 epWifiLink_valid epWifiLink vR, 2739 / 6250, 25843 / 50000
    · sl1 epWifiLink_valid epWifiLink vR, 4161 / 12500, 41479 / 10 ^ 5
  have hstepR : ∀ k : Fin 5, abelConvAt uR vR k ≤ rR k := by abel5 uR vR rR
  obtain ⟨hoB_0, ho2_0, hoB_1, ho2_1, hoB_2, ho2_2, hoB_3, ho2_3, hoB_4, ho2_4, hoB_5, ho2_5, hoB_6, ho2_6, hoB_7, ho2_7, hoB_8, ho2_8⟩ := mx1_ls_spk1_miss_le_ho_cramer
  mkBz hmB_0 hm2_0 epZero, 0
  mkBz hmB_1 hm2_1 epZero, 11 / 200
  mkBz hmB_2 hm2_2 epZero, 11 / 100
  mkBz hmB_3 hm2_3 epZero, 33 / 200
  mkBz hmB_4 hm2_4 epZero, 11 / 50
  mkBz hmB_5 hm2_5 epZero, 11 / 40
  mkBz hmB_6 hm2_6 epZero, 33 / 100
  mkBz hmB_7 hm2_7 epZero, 77 / 200
  mkBz hmB_8 hm2_8 epZero, 11 / 25
  obtain ⟨hcB_0, hc2_0, hcB_1, hc2_1, hcB_2, hc2_2, hcB_3, hc2_3, hcB_4, hc2_4, hcB_5, hc2_5, hcB_6, hc2_6, hcB_7, hc2_7, hcB_8, hc2_8⟩ := mx1_ls_spk1_miss_le_hc_cramer
  obtain ⟨hlB_0, hl2_0, hlB_1, hl2_1, hlB_2, hl2_2, hlB_3, hl2_3, hlB_4, hl2_4, hlB_5, hl2_5, hlB_6, hl2_6, hlB_7, hl2_7, hlB_8, hl2_8⟩ := mx1_ls_spk1_miss_le_hl_cramer
  mks2 hst2_0 hm2_0 hc2_0 epZero epWifiStorm, 1 / 100
  mks2 hst2_1 hm2_1 hc2_1 epZero epWifiStorm, 63659 / 10 ^ 7
  mks2 hst2_2 hm2_2 hc2_2 epZero epWifiStorm, 7719 / (2 * 10 ^ 6)
  mks2 hst2_3 hm2_3 hc2_3 epZero epWifiStorm, 11877 / (5 * 10 ^ 6)
  mks2 hst2_4 hm2_4 hc2_4 epZero epWifiStorm, 14901 / 10 ^ 7
  mks2 hst2_5 hm2_5 hc2_5 epZero epWifiStorm, 3831 / (4 * 10 ^ 6)
  mks2 hst2_6 hm2_6 hc2_6 epZero epWifiStorm, 63467 / 10 ^ 8
  mks2 hst2_7 hm2_7 hc2_7 epZero epWifiStorm, 4367 / 10 ^ 7
  mks2 hst2_8 hm2_8 hc2_8 epZero epWifiStorm, 31417 / 10 ^ 8
  mkl2 hlt2_0 epZero_valid epWifiStorm_valid epWifiBurst_valid ho2_0 hst2_0 hl2_0 epWifiOut epZero
    epWifiStorm epWifiBurst, 77 / 10000
  mkl2 hlt2_1 epZero_valid epWifiStorm_valid epWifiBurst_valid ho2_1 hst2_1 hl2_1 epWifiOut epZero
    epWifiStorm epWifiBurst, 55607 / 10 ^ 7
  mkl2 hlt2_2 epZero_valid epWifiStorm_valid epWifiBurst_valid ho2_2 hst2_2 hl2_2 epWifiOut epZero
    epWifiStorm epWifiBurst, 4891 / 1250000
  mkl2 hlt2_3 epZero_valid epWifiStorm_valid epWifiBurst_valid ho2_3 hst2_3 hl2_3 epWifiOut epZero
    epWifiStorm epWifiBurst, 27769 / 10 ^ 7
  mkl2 hlt2_4 epZero_valid epWifiStorm_valid epWifiBurst_valid ho2_4 hst2_4 hl2_4 epWifiOut epZero
    epWifiStorm epWifiBurst, 19839 / 10 ^ 7
  mkl2 hlt2_5 epZero_valid epWifiStorm_valid epWifiBurst_valid ho2_5 hst2_5 hl2_5 epWifiOut epZero
    epWifiStorm epWifiBurst, 223 / 156250
  mkl2 hlt2_6 epZero_valid epWifiStorm_valid epWifiBurst_valid ho2_6 hst2_6 hl2_6 epWifiOut epZero
    epWifiStorm epWifiBurst, 10349 / 10 ^ 7
  mkl2 hlt2_7 epZero_valid epWifiStorm_valid epWifiBurst_valid ho2_7 hst2_7 hl2_7 epWifiOut epZero
    epWifiStorm epWifiBurst, 296 / 390625
  mkl2 hlt2_8 epZero_valid epWifiStorm_valid epWifiBurst_valid ho2_8 hst2_8 hl2_8 epWifiOut epZero
    epWifiStorm epWifiBurst, 56133 / 10 ^ 8
  let fL01 : Fin 5 → ℝ := mx1_ls_spk1_miss_le_fL01
  let fL02 : Fin 5 → ℝ := mx1_ls_spk1_miss_le_fL02
  let fL012 : Fin 5 → ℝ := mx1_ls_spk1_miss_le_fL012
  let fS01 : Fin 5 → ℝ := mx1_ls_spk1_miss_le_fS01
  let fS02 : Fin 5 → ℝ := mx1_ls_spk1_miss_le_fS02
  let fo1 : Fin 5 → ℝ := mx1_ls_spk1_miss_le_fo1
  let fo2 : Fin 5 → ℝ := mx1_ls_spk1_miss_le_fo2
  let fl1 : Fin 5 → ℝ := mx1_ls_spk1_miss_le_fl1
  let fl2 : Fin 5 → ℝ := mx1_ls_spk1_miss_le_fl2
  have hfL01_ge : ∀ k :
    Fin 5,
    lossTwiceCramer expNegQuad epWifiOut epZero epWifiStorm epWifiBurst (max 0 (11 / 50 - (k.val :
    ℝ) * ((11 / 50) / 4))) ≤ fL01 k := by
    lk5_all fL01 hlt2_4 hlt2_3 hlt2_2 hlt2_1 hlt2_0
  have hfL02_ge : ∀ k :
    Fin 5,
    lossTwiceCramer expNegQuad epWifiOut epZero epWifiStorm epWifiBurst (max 0 (2 * (11 / 50) -
    (k.val : ℝ) * ((11 / 50) / 4))) ≤ fL02 k := by
    lk5_all fL02 hlt2_8 hlt2_7 hlt2_6 hlt2_5 hlt2_4
  have hfS01_ge : ∀ k :
    Fin 5, stormTwiceCramer expNegQuad epZero epWifiStorm (max 0 (11 / 50 - (k.val :
    ℝ) * ((11 / 50) / 4))) ≤ fS01 k := by
    lk5_all fS01 hst2_4 hst2_3 hst2_2 hst2_1 hst2_0
  have hfS02_ge : ∀ k :
    Fin 5, stormTwiceCramer expNegQuad epZero epWifiStorm (max 0 (2 * (11 / 50) - (k.val :
    ℝ) * ((11 / 50) / 4))) ≤ fS02 k := by
    lk5_all fS02 hst2_8 hst2_7 hst2_6 hst2_5 hst2_4
  have hfo1_ge : ∀ k : Fin 5, epTwiceCramer epWifiOut expNegQuad (max 0 (11 / 50 - (k.val :
    ℝ) * ((11 / 50) / 4))) ≤ fo1 k := by
    lk5_all fo1 ho2_4 ho2_3 ho2_2 ho2_1 ho2_0
  have hfo2_ge : ∀ k : Fin 5, epTwiceCramer epWifiOut expNegQuad (max 0 (2 * (11 / 50) - (k.val :
    ℝ) * ((11 / 50) / 4))) ≤ fo2 k := by
    lk5_all fo2 ho2_8 ho2_7 ho2_6 ho2_5 ho2_4
  have hfl1_ge : ∀ k : Fin 5, epTwiceCramer epWifiBurst expNegQuad (max 0 (11 / 50 - (k.val :
    ℝ) * ((11 / 50) / 4))) ≤ fl1 k := by
    lk5_all fl1 hl2_4 hl2_3 hl2_2 hl2_1 hl2_0
  have hfl2_ge : ∀ k : Fin 5, epTwiceCramer epWifiBurst expNegQuad (max 0 (2 * (11 / 50) - (k.val :
    ℝ) * ((11 / 50) / 4))) ≤ fl2 k := by
    lk5_all fl2 hl2_8 hl2_7 hl2_6 hl2_5 hl2_4
  have hfL012_ge : ∀ k :
    Fin 5,
    lossThreeCramer expNegQuad epWifiOut epZero epWifiStorm epWifiBurst (max 0 (11 / 50 - (k.val :
    ℝ) * ((11 / 50) / 4))) (max 0 (11 / 50 - (k.val :
    ℝ) * ((11 / 50) / 4))) (max 0 (2 * (11 / 50) - (k.val : ℝ) * ((11 / 50) / 4))) ≤ fL012 k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · have h1e : max 0 (11 / 50 - ((0 : Fin 5).val : ℝ) * ((11 / 50) / 4)) = 11 / 50 := by norm_num
      have h2e : max 0 (2 * (11 / 50) - ((0 : Fin 5).val : ℝ) * ((11 / 50) / 4)) = 11 / 25 := by
        norm_num
      rw [h1e, h2e]
      mk3 ho3 epWifiOut_valid ho2_8 hoB_8 hoB_4 epWifiOut, 53123 / 10 ^ 8
      have hm3 : epThreeCramer epZero expNegQuad (11 / 50) (11 / 50) (11 / 25) ≤ 0 := by
        rw [ep_zeroRate_three (by rfl)]
      mk3 hc3 epWifiStorm_valid hc2_8 hcB_8 hcB_4 epWifiStorm, 12149 / (5 * 10 ^ 7)
      mk3 hl3 epWifiBurst_valid hl2_8 hlB_8 hlB_4 epWifiBurst, 467 / 15625000
      mks3 hs3 epZero_valid epWifiStorm_valid hst2_8 hm3 hc3 hm2_4 hm2_8 hc2_4 hc2_8 epZero
        epWifiStorm, 12149 / (5 * 10 ^ 7)
      exact loss_three_le epWifiOut_valid epZero_valid epWifiStorm_valid epWifiBurst_valid
        (by norm_num) (by norm_num)
        (by norm_num) hlt2_8 ho3 hs3 hl3 ho2_4 ho2_8 ho2_4 hst2_4 hst2_8 hst2_4 hl2_4 hl2_8 hl2_4
        (by norm_num [epWifiOut, epZero, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, fL012])
    · have h1e : max 0 (11 / 50 - ((1 : Fin 5).val : ℝ) * ((11 / 50) / 4)) = 33 / 200 := by norm_num
      have h2e : max 0 (2 * (11 / 50) - ((1 : Fin 5).val : ℝ) * ((11 / 50) / 4)) = 77 / 200 := by
        norm_num
      rw [h1e, h2e]
      mk3 ho3 epWifiOut_valid ho2_7 hoB_7 hoB_3 epWifiOut, 73947 / 10 ^ 8
      have hm3 : epThreeCramer epZero expNegQuad (33 / 200) (33 / 200) (77 / 200) ≤ 0 := by
        rw [ep_zeroRate_three (by rfl)]
      mk3 hc3 epWifiStorm_valid hc2_7 hcB_7 hcB_3 epWifiStorm, 38321 / 10 ^ 8
      mk3 hl3 epWifiBurst_valid hl2_7 hlB_7 hlB_3 epWifiBurst, 32317 / (5 * 10 ^ 8)
      mks3 hs3 epZero_valid epWifiStorm_valid hst2_7 hm3 hc3 hm2_3 hm2_7 hc2_3 hc2_7 epZero
        epWifiStorm, 38321 / 10 ^ 8
      exact loss_three_le epWifiOut_valid epZero_valid epWifiStorm_valid epWifiBurst_valid
        (by norm_num) (by norm_num)
        (by norm_num) hlt2_7 ho3 hs3 hl3 ho2_3 ho2_7 ho2_3 hst2_3 hst2_7 hst2_3 hl2_3 hl2_7 hl2_3
        (by norm_num [epWifiOut, epZero, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, fL012])
    · have h1e : max 0 (11 / 50 - ((2 : Fin 5).val : ℝ) * ((11 / 50) / 4)) = 11 / 100 := by norm_num
      have h2e : max 0 (2 * (11 / 50) - ((2 : Fin 5).val : ℝ) * ((11 / 50) / 4)) = 33 / 100 := by
        norm_num
      rw [h1e, h2e]
      mk3 ho3 epWifiOut_valid ho2_6 hoB_6 hoB_2 epWifiOut, 2579 / (25 * 10 ^ 5)
      have hm3 : epThreeCramer epZero expNegQuad (11 / 100) (11 / 100) (33 / 100) ≤ 0 := by
        rw [ep_zeroRate_three (by rfl)]
      mk3 hc3 epWifiStorm_valid hc2_6 hcB_6 hcB_2 epWifiStorm, 30543 / (5 * 10 ^ 7)
      mk3 hl3 epWifiBurst_valid hl2_6 hlB_6 hlB_2 epWifiBurst, 387 / (25 * 10 ^ 5)
      mks3 hs3 epZero_valid epWifiStorm_valid hst2_6 hm3 hc3 hm2_2 hm2_6 hc2_2 hc2_6 epZero
        epWifiStorm, 30543 / (5 * 10 ^ 7)
      exact loss_three_le epWifiOut_valid epZero_valid epWifiStorm_valid epWifiBurst_valid
        (by norm_num) (by norm_num)
        (by norm_num) hlt2_6 ho3 hs3 hl3 ho2_2 ho2_6 ho2_2 hst2_2 hst2_6 hst2_2 hl2_2 hl2_6 hl2_2
        (by norm_num [epWifiOut, epZero, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, fL012])
    · have h1e : max 0 (11 / 50 - ((3 : Fin 5).val : ℝ) * ((11 / 50) / 4)) = 11 / 200 := by norm_num
      have h2e : max 0 (2 * (11 / 50) - ((3 : Fin 5).val : ℝ) * ((11 / 50) / 4)) = 11 / 40 := by
        norm_num
      rw [h1e, h2e]
      mk3 ho3 epWifiOut_valid ho2_5 hoB_5 hoB_1 epWifiOut, 3559 / (25 * 10 ^ 5)
      have hm3 : epThreeCramer epZero expNegQuad (11 / 200) (11 / 200) (11 / 40) ≤ 0 := by
        rw [ep_zeroRate_three (by rfl)]
      mk3 hc3 epWifiStorm_valid hc2_5 hcB_5 hcB_1 epWifiStorm, 3831 / (4 * 10 ^ 6)
      mk3 hl3 epWifiBurst_valid hl2_5 hlB_5 hlB_1 epWifiBurst, 20661 / (5 * 10 ^ 7)
      mks3 hs3 epZero_valid epWifiStorm_valid hst2_5 hm3 hc3 hm2_1 hm2_5 hc2_1 hc2_5 epZero
        epWifiStorm, 3831 / (4 * 10 ^ 6)
      exact loss_three_le epWifiOut_valid epZero_valid epWifiStorm_valid epWifiBurst_valid
        (by norm_num) (by norm_num)
        (by norm_num) hlt2_5 ho3 hs3 hl3 ho2_1 ho2_5 ho2_1 hst2_1 hst2_5 hst2_1 hl2_1 hl2_5 hl2_1
        (by norm_num [epWifiOut, epZero, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, fL012])
    · have h1e : max 0 (11 / 50 - ((4 : Fin 5).val : ℝ) * ((11 / 50) / 4)) = 0 := by norm_num
      have h2e : max 0 (2 * (11 / 50) - ((4 : Fin 5).val : ℝ) * ((11 / 50) / 4)) = 11 / 50 := by
        norm_num
      rw [h1e, h2e]
      mk3 ho3 epWifiOut_valid ho2_4 hoB_4 hoB_0 epWifiOut, 9899 / (5 * 10 ^ 6)
      have hm3 : epThreeCramer epZero expNegQuad (0) (0) (11 / 50) ≤ 0 := by
        rw [ep_zeroRate_three (by rfl)]
      mk3 hc3 epWifiStorm_valid hc2_4 hcB_4 hcB_0 epWifiStorm, 14901 / 10 ^ 7
      mk3 hl3 epWifiBurst_valid hl2_4 hlB_4 hlB_0 epWifiBurst, 36537 / (5 * 10 ^ 7)
      mks3 hs3 epZero_valid epWifiStorm_valid hst2_4 hm3 hc3 hm2_0 hm2_4 hc2_0 hc2_4 epZero
        epWifiStorm, 14901 / 10 ^ 7
      exact loss_three_le epWifiOut_valid epZero_valid epWifiStorm_valid epWifiBurst_valid
        (by norm_num) (by norm_num)
        (by norm_num) hlt2_4 ho3 hs3 hl3 ho2_0 ho2_4 ho2_0 hst2_0 hst2_4 hst2_0 hl2_0 hl2_4 hl2_0
        (by norm_num [epWifiOut, epZero, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, fL012])
  exact ⟨huR, hvR, hstepR, hfL01_ge, hfL02_ge, hfS01_ge, hfS02_ge, hfo1_ge, hfo2_ge, hfl1_ge, hfl2_ge, hfL012_ge⟩

private theorem mx1_ls_spk1_miss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD :
      Prior mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) P D)
    {ι : Type*} {st : ι → Time} {sq : ι → ℕ} {sym : Fin (4 + 2) → ι}
    {ℓ : Fin (4 + 2)} {att : ℕ → ι} {tCap : Time} {missed : Set Ω}
    (hsch :
      EvalLinkSchedule mixedSpeakerWifi 1 (piecewiseGrid5 ⟨53,
      by decide⟩) 3 (11 / 50) st sq sym ℓ att tCap D missed) :
    P missed ≤ ENNReal.ofReal (8699 / 10 ^ 7) := by
  let uR := mx1_ls_spk1_miss_le_uR
  let vR := mx1_ls_spk1_miss_le_vR
  let rR := mx1_ls_spk1_miss_le_rR
  let fL01 := mx1_ls_spk1_miss_le_fL01
  let fL02 := mx1_ls_spk1_miss_le_fL02
  let fL012 := mx1_ls_spk1_miss_le_fL012
  let fS01 := mx1_ls_spk1_miss_le_fS01
  let fS02 := mx1_ls_spk1_miss_le_fS02
  let fo1 := mx1_ls_spk1_miss_le_fo1
  let fo2 := mx1_ls_spk1_miss_le_fo2
  let fl1 := mx1_ls_spk1_miss_le_fl1
  let fl2 := mx1_ls_spk1_miss_le_fl2
  obtain ⟨huR, hvR, hstepR, hfL01_ge, hfL02_ge, hfS01_ge, hfS02_ge, hfo1_ge, hfo2_ge, hfl1_ge, hfl2_ge, hfL012_ge⟩ := mx1_ls_spk1_miss_le_prep
  exact
    evalK3_full_miss_le hD (mixed1_delaySpecs) (mixed1_linkEpisodes) hsch (Dnet := 967 / 1920)
      (by rw [evalSpeakerOverhead_one]; norm_num [piecewiseGrid5]) (by norm_num)
      (hDsym := (fun j' => mx1_ls_s1_dsym hD _ _)) (hD0 := (mx1_ls_s1_d0 hD _ _))
      (hD1 := (mx1_ls_s1_d1 hD _ _)) (hD2 := (mx1_ls_s1_d2 hD _ _))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (uR := uR) (vR := vR) (rR := rR) (fL01 := fL01) (fL02 := fL02) (fL012 := fL012)
      (fS01 := fS01) (fS02 := fS02) (fo1 := fo1) (fo2 := fo2) (fl1 := fl1) (fl2 := fl2)
      (by fin5_p uR) (by fin5_p vR) (by fin5_p vR) (by fin5_a vR) (by fin5_p rR)
      (by simpa [mixed1_delaySpecs] using huR) (by simpa [mixed1_delaySpecs] using hvR) hstepR
      (by norm_num [fL01]) (by fin5_m fL01) (by norm_num [fL01, mixed1_linkEpisodes, epWifiOut,
        epZero, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [mixed1_linkEpisodes] using hfL01_ge)
      (by norm_num [fL02]) (by fin5_m fL02) (by norm_num [fL02, mixed1_linkEpisodes, epWifiOut,
        epZero, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [mixed1_linkEpisodes] using hfL02_ge)
      (by norm_num [fL012]) (by fin5_m fL012) (by norm_num [fL012, mixed1_linkEpisodes, epWifiOut,
        epZero, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [mixed1_linkEpisodes] using hfL012_ge)
      (by norm_num [fS01]) (by fin5_m fS01) (by norm_num [fS01, mixed1_linkEpisodes, epWifiOut,
        epZero, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [mixed1_linkEpisodes] using hfS01_ge)
      (by norm_num [fS02]) (by fin5_m fS02) (by norm_num [fS02, mixed1_linkEpisodes, epWifiOut,
        epZero, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [mixed1_linkEpisodes] using hfS02_ge)
      (by norm_num [fo1]) (by fin5_m fo1) (by norm_num [fo1, mixed1_linkEpisodes, epWifiOut,
        epZero, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [mixed1_linkEpisodes] using hfo1_ge)
      (by norm_num [fo2]) (by fin5_m fo2) (by norm_num [fo2, mixed1_linkEpisodes, epWifiOut,
        epZero, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [mixed1_linkEpisodes] using hfo2_ge)
      (by norm_num [fl1]) (by fin5_m fl1) (by norm_num [fl1, mixed1_linkEpisodes, epWifiOut,
        epZero, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [mixed1_linkEpisodes] using hfl1_ge)
      (by norm_num [fl2]) (by fin5_m fl2) (by norm_num [fl2, mixed1_linkEpisodes, epWifiOut,
        epZero, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [mixed1_linkEpisodes] using hfl2_ge)
      (pL01 := 1999 / 10 ^ 6) (pL02 := 5659 / 10 ^ 7) (pL012 := 1083 / (2 * 10 ^ 6))
      (pS01 := 151 / 10 ^ 5) (pS02 := 159 / (5 * 10 ^ 5))
      (pL01D2 := 1687 / (25 * 10 ^ 6)) (pL02D1 := 5937 / 10 ^ 9) (pL12D0 := 1931 / (5 * 10 ^ 8))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      (abelRelBound_fin5_le (by norm_num [rR, fL01, mixed1_linkEpisodes, epWifiOut, epZero,
        epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound]))
      (abelRelBound_fin5_le (by norm_num [rR, fL02, mixed1_linkEpisodes, epWifiOut, epZero,
        epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound]))
      (abelRelBound_fin5_le (by norm_num [rR, fL012, mixed1_linkEpisodes, epWifiOut, epZero,
        epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound]))
      (abelRelBound_fin5_le (by norm_num [rR, fS01, mixed1_linkEpisodes, epWifiOut, epZero,
        epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound]))
      (abelRelBound_fin5_le (by norm_num [rR, fS02, mixed1_linkEpisodes, epWifiOut, epZero,
        epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound]))
      (by
        have h1 := abelRelBound_fin5_le (pE := 71 / 4000) (r := rR) (f := fo1) (fTop :=
          epWifiOut.load) (q :=
          49813 / 10 ^ 9) (by norm_num [rR, fo1, epWifiOut, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        have h2 := abelRelBound_fin5_le (pE := min (71 / 4000) (151 / 10 ^ 5)) (r := rR) (f :=
          fl1) (fTop := epWifiBurst.load) (q :=
          7329 / (5 * 10 ^ 8)) (by norm_num [rR, fl1, epWifiBurst, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        rw [mixed1_linkEpisodes]; norm_num [epWifiOut, epZero, epWifiStorm, epWifiBurst,
          TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound] at h1 h2 ⊢; linarith)
      (by
        have h1 := abelRelBound_fin5_le (pE := 593 / (5 * 10 ^ 5)) (r := rR) (f := fo2) (fTop :=
          epWifiOut.load) (q :=
          5359 / (2 * 10 ^ 9)) (by norm_num [rR, fo2, epWifiOut, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        have h2 := abelRelBound_fin5_le (pE := min (593 / (5 * 10 ^ 5)) (159 / (5 * 10 ^ 5))) (r :=
          rR) (f := fl2) (fTop := epWifiBurst.load) (q :=
          7253 / (25 * 10 ^ 8)) (by norm_num [rR, fl2, epWifiBurst, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        rw [mixed1_linkEpisodes]; norm_num [epWifiOut, epZero, epWifiStorm, epWifiBurst,
          TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound] at h1 h2 ⊢; linarith)
      (by
        have h1 := abelRelBound_fin5_le (pE := 1389 / 10 ^ 7) (r := rR) (f := fo1) (fTop :=
          epWifiOut.load) (q :=
          5209 / (5 * 10 ^ 9)) (by norm_num [rR, fo1, epWifiOut, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        have h2 := abelRelBound_fin5_le (pE := min (1389 / 10 ^ 7) (151 / 10 ^ 5)) (r := rR) (f :=
          fl1) (fTop := epWifiBurst.load) (q :=
          1389 / (5 * 10 ^ 8)) (by norm_num [rR, fl1, epWifiBurst, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        rw [mixed1_linkEpisodes]; norm_num [epWifiOut, epZero, epWifiStorm, epWifiBurst,
          TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound] at h1 h2 ⊢; linarith)
      (by norm_num [fecArqK3MissBound, pairSelect, mixedSpeakerWifi, RegimeLayout.link, RegimeLayout.told,
        mkRegimeTold, wifiLink, clusteredWifiLink, mixed1_linkEpisodes, epWifiOut, epZero,
        epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound])

/-- Certified `(4 + 2, 4)` MDS-FEC + `K = 3` ARQ per-speaker miss bounds for `mixedSpeakerWifi`
under `lipSyncWeights` at `piecewiseGrid5 ⟨53, _⟩ = 21 / 40` (`δ = 11 / 50`). -/
theorem mixedSpeakerWifi_lipSync_evalMiss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD :
      Prior mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) P D)
    {ι₀ ι₁ : Type*} {st₀ : ι₀ → Time} {sq₀ : ι₀ → ℕ} {sym₀ : Fin (4 + 2) → ι₀}
    {ℓ₀ : Fin (4 + 2)} {att₀ : ℕ → ι₀} {tCap₀ : Time} {m₀ : Set Ω}
    {st₁ : ι₁ → Time} {sq₁ : ι₁ → ℕ} {sym₁ : Fin (4 + 2) → ι₁}
    {ℓ₁ : Fin (4 + 2)} {att₁ : ℕ → ι₁} {tCap₁ : Time} {m₁ : Set Ω}
    (hsch₀ :
      EvalLinkSchedule mixedSpeakerWifi 0 (piecewiseGrid5 ⟨53,
      by decide⟩) 3 (11 / 50) st₀ sq₀ sym₀ ℓ₀ att₀ tCap₀ D m₀)
    (hsch₁ :
      EvalLinkSchedule mixedSpeakerWifi 1 (piecewiseGrid5 ⟨53,
      by decide⟩) 3 (11 / 50) st₁ sq₁ sym₁ ℓ₁ att₁ tCap₁ D m₁) :
    P m₀ ≤ ENNReal.ofReal (1403 / (5 * 10 ^ 13)) ∧ P m₁ ≤ ENNReal.ofReal (8699 / 10 ^ 7) :=
  ⟨mx0_ls_spk0_miss_le hD hsch₀, mx1_ls_spk1_miss_le hD hsch₁⟩

/-- Certified `coupledObj` upper bound for `mixedSpeakerWifi` under `lipSyncWeights` on
  `piecewiseGrid5`
at `j = 53` (`L = 21 / 40`, `J ≤ 39428`), for constant-level and `coupledGridOpt`. -/
theorem mixedSpeakerWifi_lipSync_evalCoupledObj_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Dw : Ω → Draw (Fin 3) 2} (hD :
      Prior mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) P Dw)
    {ι₀ ι₁ : Type*} {st₀ : ι₀ → Time} {sq₀ : ι₀ → ℕ} {sym₀ : Fin (4 + 2) → ι₀}
    {ℓ₀ : Fin (4 + 2)} {att₀ : ℕ → ι₀} {tCap₀ : Time} {m₀ : Set Ω}
    {st₁ : ι₁ → Time} {sq₁ : ι₁ → ℕ} {sym₁ : Fin (4 + 2) → ι₁}
    {ℓ₁ : Fin (4 + 2)} {att₁ : ℕ → ι₁} {tCap₁ : Time} {m₁ : Set Ω}
    (hsch₀ :
      EvalLinkSchedule mixedSpeakerWifi 0 (piecewiseGrid5 ⟨53,
      by decide⟩) 3 (11 / 50) st₀ sq₀ sym₀ ℓ₀ att₀ tCap₀ Dw m₀)
    (hsch₁ :
      EvalLinkSchedule mixedSpeakerWifi 1 (piecewiseGrid5 ⟨53,
      by decide⟩) 3 (11 / 50) st₁ sq₁ sym₁ ℓ₁ att₁ tCap₁ Dw m₁)
    {D : Fin 2 → ℝ → ℝ}
    (hD₀ : D 0 (piecewiseGrid5 ⟨53,
      by decide⟩) ≤ evalMissWeight mixedSpeakerWifi lipSyncWeights * (P m₀).toReal)
    (hD₁ : D 1 (piecewiseGrid5 ⟨53,
      by decide⟩) ≤ evalMissWeight mixedSpeakerWifi lipSyncWeights * (P m₁).toReal) :
    coupledObj 2 lipSyncWeights (1 / 20) D (fun _ => piecewiseGrid5 ⟨53, by decide⟩) ≤ 39428
    ∧ coupledObj 2 lipSyncWeights (1 / 20) D (coupledGridOpt lipSyncWeights
      (1 / 20) piecewiseGrid5 D) ≤ 39428 := by
  have _ := hD.prob
  obtain ⟨hm₀, hm₁⟩ := mixedSpeakerWifi_lipSync_evalMiss_le hD hsch₀ hsch₁
  exact evalCoupledObj_of_miss_le mixedSpeakerWifi lipSyncWeights ⟨53,
    by decide⟩ (by norm_num) (by norm_num) hm₀ hm₁ hD₀ hD₁
    (by rw [evalMissWeight_lipSync]; norm_num [Optimal.V2.levelPenalty, lipSyncWeights,
    piecewiseGrid5])


end WiredAndMixedCerts

end Unisono.Solutions.Adaptive
