/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.LoadPrefactorCore

/-!
# Certified Load-Prefactor Miss & `coupledObj` Bounds — Wi-Fi, Hybrid & Clustered Regimes

Certifies `(4 + 2, 4)` MDS-FEC + `K = 3` ARQ miss bounds and `coupledObj` upper bounds on
`piecewiseGrid5` for `wifi`, `hybridWiredWifi`, and `clusteredWifi` under both `lowLatencyWeights`
and `lipSyncWeights`, together with the 12-row floor comparison theorem
`evalRegimeFloors_comparisons`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.StreamingWorld
open Unisono.Solutions.Regimes Unisono.Solutions.Optimal.V2

section WifiAndClusteredCerts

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


private def wf_ll_s1_dsym_u₁ : Fin 7 → ℝ := ![
    1 / 500, 9017 / 10 ^ 12, 291 / (2 * 10 ^ 15), 1207 / (5 * 10 ^ 19), 2541 / 10 ^ 23,
    9567 / 10 ^ 26, 2209 / (25 * 10 ^ 26)]

private def wf_ll_s1_dsym_v₂ : Fin 7 → ℝ := ![
    1 / 100, 7891 / 10 ^ 8, 6693 / 10 ^ 10, 371 / (5 * 10 ^ 10), 593 / (5 * 10 ^ 12),
    169 / (625 * 10 ^ 11), 1703 / (2 * 10 ^ 16)]

private def wf_ll_s1_dsym_u₂ : Fin 7 → ℝ := ![
    599 / 50000, 9877 / 10 ^ 8, 8259 / 10 ^ 10, 1749 / (2 * 10 ^ 11), 1333 / 10 ^ 13,
    367 / (125 * 10 ^ 12), 9039 / 10 ^ 17]

private def wf_ll_s1_dsym_v₃ : Fin 7 → ℝ := ![
    1 / 100, 903 / 10 ^ 6, 7891 / 10 ^ 8, 7101 / 10 ^ 9, 6693 / 10 ^ 10, 6753 / 10 ^ 11,
    371 / (5 * 10 ^ 10)]

private def wf_ll_s1_dsym_u₃ : Fin 7 → ℝ := ![
    2187 / 10 ^ 5, 111 / 10 ^ 5, 181 / (2 * 10 ^ 6), 8059 / 10 ^ 9, 943 / (125 * 10 ^ 7),
    1509 / (2 * 10 ^ 10), 4103 / (5 * 10 ^ 11)]

private def wf_ll_s1_dsym_u₄ : Fin 7 → ℝ := ![
    1583 / 50000, 2201 / 10 ^ 6, 1967 / 10 ^ 7, 1839 / 10 ^ 8, 357 / (2 * 10 ^ 8),
    913 / (5 * 10 ^ 9), 1 / (5 * 10 ^ 7)]

private def wf_ll_s1_dsym_v₅ : Fin 7 → ℝ := ![
    1 / 120000, 13 / 10 ^ 31, 1167 / (125 * 10 ^ 39), 269 / (2 * 10 ^ 45), 2359 / (5 * 10 ^ 49),
    4843 / (5 * 10 ^ 52), 6109 / 10 ^ 55]

private theorem wf_ll_s1_dsym_hu₁ : ∀ k : Fin 7,
    min epLapHost.load (epLapHost.longer expNegQuad ((k.val : ℝ) * (2249687 / 9043200)))
      ≤ wf_ll_s1_dsym_u₁ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ml0 epLapHost wf_ll_s1_dsym_u₁
  · ml1 epLapHost_valid epLapHost wf_ll_s1_dsym_u₁, 5659 / 125000, 13053 / (2 * 10 ^ 5)
  · ml1 epLapHost_valid epLapHost wf_ll_s1_dsym_u₁, 27909 / 10 ^ 7, 25829 / (5 * 10 ^ 6)
  · ml1 epLapHost_valid epLapHost wf_ll_s1_dsym_u₁, 30969 / 10 ^ 8, 64149 / 10 ^ 8
  · ml1 epLapHost_valid epLapHost wf_ll_s1_dsym_u₁, 55023 / 10 ^ 9, 12017 / 10 ^ 8
  · ml1 epLapHost_valid epLapHost wf_ll_s1_dsym_u₁, 6759 / (5 * 10 ^ 8), 30381 / 10 ^ 9
  · ml1 epLapHost_valid epLapHost wf_ll_s1_dsym_u₁, 41679 / 10 ^ 10, 47667 / (5 * 10 ^ 9)

private theorem wf_ll_s1_dsym_hv₂ : ∀ k : Fin 7,
    scaledLonger 1 epWifiLink expNegQuad ((k.val : ℝ) * (2249687 / 9043200))
      ≤ wf_ll_s1_dsym_v₂ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epWifiLink wf_ll_s1_dsym_v₂
  · sl1 epWifiLink_valid epWifiLink wf_ll_s1_dsym_v₂, 28829 / 10 ^ 5, 3697 / 10000
  · sl1 epWifiLink_valid epWifiLink wf_ll_s1_dsym_v₂, 16689 / (2 * 10 ^ 5), 6841 / 50000
  · sl1 epWifiLink_valid epWifiLink wf_ll_s1_dsym_v₂, 24869 / 10 ^ 6, 639 / 12500
  · sl1 epWifiLink_valid epWifiLink wf_ll_s1_dsym_v₂, 1589 / (2 * 10 ^ 5), 9831 / (5 * 10 ^ 5)
  · sl1 epWifiLink_valid epWifiLink wf_ll_s1_dsym_v₂, 27909 / 10 ^ 7, 1589 / (2 * 10 ^ 5)
  · sl1 epWifiLink_valid epWifiLink wf_ll_s1_dsym_v₂, 10827 / 10 ^ 7, 34129 / 10 ^ 7

private theorem wf_ll_s1_dsym_hv₃ : ∀ k : Fin 7,
    scaledLonger 1 epWifiStorm expNegQuad ((k.val : ℝ) * (2249687 / 9043200))
      ≤ wf_ll_s1_dsym_v₃ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epWifiStorm wf_ll_s1_dsym_v₃
  · sl1 epWifiStorm_valid epWifiStorm wf_ll_s1_dsym_v₃, 53691 / 10 ^ 5, 60803 / 10 ^ 5
  · sl1 epWifiStorm_valid epWifiStorm wf_ll_s1_dsym_v₃, 28829 / 10 ^ 5, 3697 / 10000
  · sl1 epWifiStorm_valid epWifiStorm wf_ll_s1_dsym_v₃, 15489 / 10 ^ 5, 11241 / 50000
  · sl1 epWifiStorm_valid epWifiStorm wf_ll_s1_dsym_v₃, 16689 / (2 * 10 ^ 5), 6841 / 50000
  · sl1 epWifiStorm_valid epWifiStorm wf_ll_s1_dsym_v₃, 5659 / 125000, 16689 / (2 * 10 ^ 5)
  · sl1 epWifiStorm_valid epWifiStorm wf_ll_s1_dsym_v₃, 24869 / 10 ^ 6, 639 / 12500

private theorem wf_ll_s1_dsym_hv₅ : ∀ k : Fin 7,
    scaledLonger 1 epRtHost expNegQuad ((k.val : ℝ) * (2249687 / 9043200))
      ≤ wf_ll_s1_dsym_v₅ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epRtHost wf_ll_s1_dsym_v₅
  · sl1 epRtHost_valid epRtHost wf_ll_s1_dsym_v₅, 62601 / 10 ^ 11, 13671 / (5 * 10 ^ 9)
  · sl1 epRtHost_valid epRtHost wf_ll_s1_dsym_v₅, 5759 / 10 ^ 12, 26401 / 10 ^ 12
  · sl1 epRtHost_valid epRtHost wf_ll_s1_dsym_v₅, 3547 / 10 ^ 13, 16491 / 10 ^ 13
  · sl1 epRtHost_valid epRtHost wf_ll_s1_dsym_v₅, 24269 / (5 * 10 ^ 14), 11359 / (5 * 10 ^ 13)
  · sl1 epRtHost_valid epRtHost wf_ll_s1_dsym_v₅, 10331 / 10 ^ 15, 24269 / (5 * 10 ^ 14)
  · sl1 epRtHost_valid epRtHost wf_ll_s1_dsym_v₅, 3639 / (125 * 10 ^ 13), 6857 / (5 * 10 ^ 14)

private theorem wf_ll_s1_dsym {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {r : RegimeLayout} {s : Fin 2} {D : Ω → Draw (Fin 3) 2}
    (hD : Prior r.told (mkRegimeMember r) P D)
    (ep : DelayEpisodeSpecs r.told (mkRegimeMember r) 0 (r.told.host s))
    (jr : JitterExpRates r.told (mkRegimeMember r) 0 (r.told.host s))
    (hht : ep.hostTx = epLapHost) (hlp : ep.linkPause = epWifiLink)
    (hms : ep.mediumStorm = epWifiStorm) (hcs : ep.channelStorm = epWifiStorm)
    (hhr : ep.hostRx = epRtHost)
    (htx : jr.txRate = 1000) (hown : jr.ownRate = 500) (hpkt : jr.pktRate = 500)
    (hrx : 1000 ≤ jr.rxRate)
    (hrtt : (mkRegimeMember r).roundTrip 0 (r.told.host s) = 1 / 125)
    (hsc : (mkRegimeMember r).stormCoupling 0 (r.told.host s) = 1)
    (hcc : (mkRegimeMember r).channelCoupling 0 (r.told.host s) = 1)
    (hsf : (mkRegimeMember r).stormJitterFactor 0 (r.told.host s) = 1)
    (hcf : (mkRegimeMember r).channelJitterFactor 0 (r.told.host s) = 1)
    (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember r) (D ω) 0 (r.told.host s)
        t q (635 / 384 - 4 / 125)} ≤ ENNReal.ofReal (401 / (2 * 10 ^ 10)) := by
  have hne : (0 : Fin 3) ≠ r.told.host s := by
    exact regime_host_ne_zero r s
  have hu₁ : ∀ k : Fin 7, min (ep).hostTx.load ((ep).hostTx.longer expNegQuad ((k.val :
    ℝ) * (2249687 / 9043200))) ≤ wf_ll_s1_dsym_u₁ k := by
    rw [hht]; exact wf_ll_s1_dsym_hu₁
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (ep).linkPause expNegQuad ((k.val :
    ℝ) * (2249687 / 9043200)) ≤ wf_ll_s1_dsym_v₂ k := by
    rw [hlp]; exact wf_ll_s1_dsym_hv₂
  have hv₃ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember r).stormCoupling 0 (r.told.host s)) (ep).mediumStorm expNegQuad
    ((k.val : ℝ) * (2249687 / 9043200)) ≤ wf_ll_s1_dsym_v₃ k := by
    rw [hsc, hms]; exact wf_ll_s1_dsym_hv₃
  have hv₄ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember r).channelCoupling 0 (r.told.host s)) ep.channelStorm expNegQuad
    ((k.val : ℝ) * (2249687 / 9043200)) ≤ wf_ll_s1_dsym_v₃ k :=
    fun k => by rw [hcc, hcs, ← hsc, ← hms]; exact hv₃ k
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (ep).hostRx expNegQuad ((k.val :
    ℝ) * (2249687 / 9043200)) ≤ wf_ll_s1_dsym_v₅ k := by
    rw [hhr]; exact wf_ll_s1_dsym_hv₅
  have hstep2 : ∀ k : Fin 7, abelConvAt wf_ll_s1_dsym_u₁ wf_ll_s1_dsym_v₂ k ≤ wf_ll_s1_dsym_u₂ k := by abel7 wf_ll_s1_dsym_u₁ wf_ll_s1_dsym_v₂ wf_ll_s1_dsym_u₂
  have hstep3 : ∀ k : Fin 7, abelConvAt wf_ll_s1_dsym_u₂ wf_ll_s1_dsym_v₃ k ≤ wf_ll_s1_dsym_u₃ k := by abel7 wf_ll_s1_dsym_u₂ wf_ll_s1_dsym_v₃ wf_ll_s1_dsym_u₃
  have hstep4 : ∀ k : Fin 7, abelConvAt wf_ll_s1_dsym_u₃ wf_ll_s1_dsym_v₃ k ≤ wf_ll_s1_dsym_u₄ k := by abel7 wf_ll_s1_dsym_u₃ wf_ll_s1_dsym_v₃ wf_ll_s1_dsym_u₄
  have hstep5 : abelConvAt wf_ll_s1_dsym_u₄ wf_ll_s1_dsym_v₅ (Fin.last 6) ≤ 2001 / 10 ^ 11 :=
    abelConvAt_last_fin7 (by norm_num [wf_ll_s1_dsym_u₄, wf_ll_s1_dsym_v₅])
  mkj_rx hj00 jr htx hown hpkt hrx, 1, 450, 19 / 157, 15671 / (5 * 10 ^ 8), 319 / 10 ^ 18
  mkj_rx hj10 jr htx hown hpkt hrx, 2, 475 / 2, 19 / 157, 829 / 625000, 2029 / 10 ^ 13
  mkj_rx hj01 jr htx hown hpkt hrx, 2, 475 / 2, 19 / 157, 829 / 625000, 2029 / 10 ^ 13
  mkj_rx hj11 jr htx hown hpkt hrx, 3, 475 / 3, 19 / 157, 93621 / 10 ^ 7, 127 / (4 * 10 ^ 8)
  exact obsDelay6_fullStorm_le hD hne (ep) (jr)
    (h := 2249687 / 9043200) (B_jit := 19 / 157) (q_ep := 2001 / 10 ^ 11) (q_jit := 3581 / 10 ^ 14)
    (θ₀₀ := 450) (θ₁₀ := 475 / 2) (θ₀₁ := 475 / 2) (θ₁₁ := 475 / 3)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p wf_ll_s1_dsym_u₁) (by fin7_p wf_ll_s1_dsym_v₂) (by fin7_p wf_ll_s1_dsym_v₂) (by fin7_a wf_ll_s1_dsym_v₂) (by fin7_p wf_ll_s1_dsym_u₂)
    (by fin7_p wf_ll_s1_dsym_v₃) (by fin7_p wf_ll_s1_dsym_v₃) (by fin7_a wf_ll_s1_dsym_v₃) (by fin7_p wf_ll_s1_dsym_u₃)
    (by fin7_p wf_ll_s1_dsym_v₃) (by fin7_p wf_ll_s1_dsym_v₃) (by fin7_a wf_ll_s1_dsym_v₃) (by fin7_p wf_ll_s1_dsym_u₄)
    (by fin7_p wf_ll_s1_dsym_v₅) (by fin7_p wf_ll_s1_dsym_v₅) (by fin7_a wf_ll_s1_dsym_v₅)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₃ hstep3 hv₄ hstep4 hv₅ hstep5
    (by rw [htx, hown, hpkt]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith⟩)
    (by rw [htx, hown, hpkt, hsf]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith⟩)
    (by rw [htx, hown, hpkt, hcf]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith⟩)
    (by rw [htx, hown, hpkt, hsf, hcf]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith⟩)
    (by
      rw [hsf, hcf]; norm_num only
      have hlm : ep.mediumStorm.load = 1 / 100 := by
        rw [hms]; norm_num [epWifiStorm, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      have hlc : ep.channelStorm.load = 1 / 100 := by
        rw [hcs]; norm_num [epWifiStorm, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      rw [hlm, hlc]; linarith [hj00, hj10, hj01, hj11])
    (by norm_num) t q

private def wf_ll_s1_d0_u₁ : Fin 7 → ℝ := ![
    1 / 500, 7107 / 10 ^ 12, 9869 / 10 ^ 17, 3 / (1953125 * 10 ^ 11), 49 / (3125 * 10 ^ 18),
    363 / (625 * 10 ^ 22), 531 / 10 ^ 27]

private def wf_ll_s1_d0_v₂ : Fin 7 → ℝ := ![
    1 / 100, 7169 / 10 ^ 8, 2783 / (5 * 10 ^ 9), 5743 / 10 ^ 12, 4337 / (5 * 10 ^ 13),
    947 / (5 * 10 ^ 14), 9 / (15625 * 10 ^ 10)]

private def wf_ll_s1_d0_u₂ : Fin 7 → ℝ := ![
    599 / 50000, 2289 / (25 * 10 ^ 6), 699 / 10 ^ 9, 3423 / (5 * 10 ^ 11), 4903 / (5 * 10 ^ 13),
    129 / (625 * 10 ^ 11), 383 / (625 * 10 ^ 13)]

private def wf_ll_s1_d0_v₃ : Fin 7 → ℝ := ![
    1 / 100, 8603 / 10 ^ 7, 7169 / 10 ^ 8, 6161 / 10 ^ 9, 2783 / (5 * 10 ^ 9),
    1081 / (2 * 10 ^ 10), 5743 / 10 ^ 12]

private def wf_ll_s1_d0_u₃ : Fin 7 → ℝ := ![
    2187 / 10 ^ 5, 1061 / 10 ^ 6, 8267 / 10 ^ 8, 879 / (125 * 10 ^ 6), 1261 / (2 * 10 ^ 9),
    379 / (625 * 10 ^ 7), 6373 / 10 ^ 12]

private def wf_ll_s1_d0_u₄ : Fin 7 → ℝ := ![
    1583 / 50000, 2111 / 10 ^ 6, 361 / (2 * 10 ^ 6), 323 / (2 * 10 ^ 7), 1503 / 10 ^ 9,
    739 / (5 * 10 ^ 9), 781 / (5 * 10 ^ 10)]

private def wf_ll_s1_d0_v₅ : Fin 7 → ℝ := ![
    1 / 120000, 3853 / (5 * 10 ^ 33), 5457 / 10 ^ 42, 3913 / (5 * 10 ^ 46), 2741 / 10 ^ 50,
    5617 / 10 ^ 53, 3541 / 10 ^ 55]

private theorem wf_ll_s1_d0_hu₁ : ∀ k : Fin 7,
    min epLapHost.load (epLapHost.longer expNegQuad ((k.val : ℝ) * (1972757 / 7776000)))
      ≤ wf_ll_s1_d0_u₁ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ml0 epLapHost wf_ll_s1_d0_u₁
  · ml1 epLapHost_valid epLapHost wf_ll_s1_d0_u₁, 42637 / 10 ^ 6, 30937 / (5 * 10 ^ 5)
  · ml1 epLapHost_valid epLapHost wf_ll_s1_d0_u₁, 25301 / 10 ^ 7, 47133 / 10 ^ 7
  · ml1 epLapHost_valid epLapHost wf_ll_s1_d0_u₁, 6907 / (25 * 10 ^ 6), 2299 / (4 * 10 ^ 6)
  · ml1 epLapHost_valid epLapHost wf_ll_s1_d0_u₁, 4873 / 10 ^ 8, 10673 / 10 ^ 8
  · ml1 epLapHost_valid epLapHost wf_ll_s1_d0_u₁, 477 / (4 * 10 ^ 7), 3357 / (125 * 10 ^ 6)
  · ml1 epLapHost_valid epLapHost wf_ll_s1_d0_u₁, 36677 / 10 ^ 10, 8403 / 10 ^ 9

private theorem wf_ll_s1_d0_hv₂ : ∀ k : Fin 7,
    scaledLonger 1 epWifiLink expNegQuad ((k.val : ℝ) * (1972757 / 7776000))
      ≤ wf_ll_s1_d0_v₂ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epWifiLink wf_ll_s1_d0_v₂
  · sl1 epWifiLink_valid epWifiLink wf_ll_s1_d0_v₂, 879 / 3125, 36249 / 10 ^ 5
  · sl1 epWifiLink_valid epWifiLink wf_ll_s1_d0_v₂, 79473 / 10 ^ 6, 2631 / 20000
  · sl1 epWifiLink_valid epWifiLink wf_ll_s1_d0_v₂, 11593 / (5 * 10 ^ 5), 6031 / 125000
  · sl1 epWifiLink_valid epWifiLink wf_ll_s1_d0_v₂, 14573 / (2 * 10 ^ 6), 18263 / 10 ^ 6
  · sl1 epWifiLink_valid epWifiLink wf_ll_s1_d0_v₂, 25301 / 10 ^ 7, 14573 / (2 * 10 ^ 6)
  · sl1 epWifiLink_valid epWifiLink wf_ll_s1_d0_v₂, 24339 / (25 * 10 ^ 6), 31001 / 10 ^ 7

private theorem wf_ll_s1_d0_hv₃ : ∀ k : Fin 7,
    scaledLonger 1 epWifiStorm expNegQuad ((k.val : ℝ) * (1972757 / 7776000))
      ≤ wf_ll_s1_d0_v₃ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epWifiStorm wf_ll_s1_d0_v₃
  · sl1 epWifiStorm_valid epWifiStorm wf_ll_s1_d0_v₃, 26517 / 50000, 60207 / 10 ^ 5
  · sl1 epWifiStorm_valid epWifiStorm wf_ll_s1_d0_v₃, 879 / 3125, 36249 / 10 ^ 5
  · sl1 epWifiStorm_valid epWifiStorm wf_ll_s1_d0_v₃, 933 / 6250, 5457 / 25000
  · sl1 epWifiStorm_valid epWifiStorm wf_ll_s1_d0_v₃, 79473 / 10 ^ 6, 2631 / 20000
  · sl1 epWifiStorm_valid epWifiStorm wf_ll_s1_d0_v₃, 42637 / 10 ^ 6, 79473 / 10 ^ 6
  · sl1 epWifiStorm_valid epWifiStorm wf_ll_s1_d0_v₃, 11593 / (5 * 10 ^ 5), 6031 / 125000

private theorem wf_ll_s1_d0_hv₅ : ∀ k : Fin 7,
    scaledLonger 1 epRtHost expNegQuad ((k.val : ℝ) * (1972757 / 7776000))
      ≤ wf_ll_s1_d0_v₅ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epRtHost wf_ll_s1_d0_v₅
  · sl1 epRtHost_valid epRtHost wf_ll_s1_d0_v₅, 10987 / (2 * 10 ^ 10), 24043 / 10 ^ 10
  · sl1 epRtHost_valid epRtHost wf_ll_s1_d0_v₅, 10071 / (2 * 10 ^ 12), 361 / (15625 * 10 ^ 6)
  · sl1 epRtHost_valid epRtHost wf_ll_s1_d0_v₅, 1549 / (5 * 10 ^ 12), 3603 / (25 * 10 ^ 11)
  · sl1 epRtHost_valid epRtHost wf_ll_s1_d0_v₅, 42373 / 10 ^ 15, 31 / (15625 * 10 ^ 7)
  · sl1 epRtHost_valid epRtHost wf_ll_s1_d0_v₅, 11269 / (125 * 10 ^ 13), 42373 / 10 ^ 15
  · sl1 epRtHost_valid epRtHost wf_ll_s1_d0_v₅, 25401 / 10 ^ 16, 11969 / 10 ^ 15

private theorem wf_ll_s1_d0 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {r : RegimeLayout} {s : Fin 2} {D : Ω → Draw (Fin 3) 2}
    (hD : Prior r.told (mkRegimeMember r) P D)
    (ep : DelayEpisodeSpecs r.told (mkRegimeMember r) 0 (r.told.host s))
    (jr : JitterExpRates r.told (mkRegimeMember r) 0 (r.told.host s))
    (hht : ep.hostTx = epLapHost) (hlp : ep.linkPause = epWifiLink)
    (hms : ep.mediumStorm = epWifiStorm) (hcs : ep.channelStorm = epWifiStorm)
    (hhr : ep.hostRx = epRtHost)
    (htx : jr.txRate = 1000) (hown : jr.ownRate = 500) (hpkt : jr.pktRate = 500)
    (hrx : 1000 ≤ jr.rxRate)
    (hrtt : (mkRegimeMember r).roundTrip 0 (r.told.host s) = 1 / 125)
    (hsc : (mkRegimeMember r).stormCoupling 0 (r.told.host s) = 1)
    (hcc : (mkRegimeMember r).channelCoupling 0 (r.told.host s) = 1)
    (hsf : (mkRegimeMember r).stormJitterFactor 0 (r.told.host s) = 1)
    (hcf : (mkRegimeMember r).channelJitterFactor 0 (r.told.host s) = 1)
    (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember r) (D ω) 0 (r.told.host s)
        t q (635 / 384)} ≤ ENNReal.ofReal (783 / (5 * 10 ^ 10)) := by
  have hne : (0 : Fin 3) ≠ r.told.host s := by
    exact regime_host_ne_zero r s
  have hu₁ : ∀ k : Fin 7, min (ep).hostTx.load ((ep).hostTx.longer expNegQuad ((k.val :
    ℝ) * (1972757 / 7776000))) ≤ wf_ll_s1_d0_u₁ k := by
    rw [hht]; exact wf_ll_s1_d0_hu₁
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (ep).linkPause expNegQuad ((k.val :
    ℝ) * (1972757 / 7776000)) ≤ wf_ll_s1_d0_v₂ k := by
    rw [hlp]; exact wf_ll_s1_d0_hv₂
  have hv₃ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember r).stormCoupling 0 (r.told.host s)) (ep).mediumStorm expNegQuad
    ((k.val : ℝ) * (1972757 / 7776000)) ≤ wf_ll_s1_d0_v₃ k := by
    rw [hsc, hms]; exact wf_ll_s1_d0_hv₃
  have hv₄ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember r).channelCoupling 0 (r.told.host s)) ep.channelStorm expNegQuad
    ((k.val : ℝ) * (1972757 / 7776000)) ≤ wf_ll_s1_d0_v₃ k :=
    fun k => by rw [hcc, hcs, ← hsc, ← hms]; exact hv₃ k
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (ep).hostRx expNegQuad ((k.val :
    ℝ) * (1972757 / 7776000)) ≤ wf_ll_s1_d0_v₅ k := by
    rw [hhr]; exact wf_ll_s1_d0_hv₅
  have hstep2 : ∀ k : Fin 7, abelConvAt wf_ll_s1_d0_u₁ wf_ll_s1_d0_v₂ k ≤ wf_ll_s1_d0_u₂ k := by abel7 wf_ll_s1_d0_u₁ wf_ll_s1_d0_v₂ wf_ll_s1_d0_u₂
  have hstep3 : ∀ k : Fin 7, abelConvAt wf_ll_s1_d0_u₂ wf_ll_s1_d0_v₃ k ≤ wf_ll_s1_d0_u₃ k := by abel7 wf_ll_s1_d0_u₂ wf_ll_s1_d0_v₃ wf_ll_s1_d0_u₃
  have hstep4 : ∀ k : Fin 7, abelConvAt wf_ll_s1_d0_u₃ wf_ll_s1_d0_v₃ k ≤ wf_ll_s1_d0_u₄ k := by abel7 wf_ll_s1_d0_u₃ wf_ll_s1_d0_v₃ wf_ll_s1_d0_u₄
  have hstep5 : abelConvAt wf_ll_s1_d0_u₄ wf_ll_s1_d0_v₅ (Fin.last 6) ≤ 1563 / 10 ^ 11 :=
    abelConvAt_last_fin7 (by norm_num [wf_ll_s1_d0_u₄, wf_ll_s1_d0_v₅])
  mkj_rx hj00 jr htx hown hpkt hrx, 1, 450, 10 / 81, 27651 / 10 ^ 9, 1933 / 10 ^ 19
  mkj_rx hj10 jr htx hown hpkt hrx, 2, 475 / 2, 10 / 81, 477 / (4 * 10 ^ 5), 663 / (5 * 10 ^ 12)
  mkj_rx hj01 jr htx hown hpkt hrx, 2, 475 / 2, 10 / 81, 477 / (4 * 10 ^ 5), 663 / (5 * 10 ^ 12)
  mkj_rx hj11 jr htx hown hpkt hrx, 3, 475 / 3, 10 / 81, 537 / 62500, 563 / (25 * 10 ^ 8)
  exact obsDelay6_fullStorm_le hD hne (ep) (jr)
    (h := 1972757 / 7776000) (B_jit := 10 / 81) (q_ep := 1563 / 10 ^ 11) (q_jit :=
      1259 / (5 * 10 ^ 13))
    (θ₀₀ := 450) (θ₁₀ := 475 / 2) (θ₀₁ := 475 / 2) (θ₁₁ := 475 / 3)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p wf_ll_s1_d0_u₁) (by fin7_p wf_ll_s1_d0_v₂) (by fin7_p wf_ll_s1_d0_v₂) (by fin7_a wf_ll_s1_d0_v₂) (by fin7_p wf_ll_s1_d0_u₂)
    (by fin7_p wf_ll_s1_d0_v₃) (by fin7_p wf_ll_s1_d0_v₃) (by fin7_a wf_ll_s1_d0_v₃) (by fin7_p wf_ll_s1_d0_u₃)
    (by fin7_p wf_ll_s1_d0_v₃) (by fin7_p wf_ll_s1_d0_v₃) (by fin7_a wf_ll_s1_d0_v₃) (by fin7_p wf_ll_s1_d0_u₄)
    (by fin7_p wf_ll_s1_d0_v₅) (by fin7_p wf_ll_s1_d0_v₅) (by fin7_a wf_ll_s1_d0_v₅)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₃ hstep3 hv₄ hstep4 hv₅ hstep5
    (by rw [htx, hown, hpkt]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith⟩)
    (by rw [htx, hown, hpkt, hsf]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith⟩)
    (by rw [htx, hown, hpkt, hcf]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith⟩)
    (by rw [htx, hown, hpkt, hsf, hcf]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith⟩)
    (by
      rw [hsf, hcf]; norm_num only
      have hlm : ep.mediumStorm.load = 1 / 100 := by
        rw [hms]; norm_num [epWifiStorm, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      have hlc : ep.channelStorm.load = 1 / 100 := by
        rw [hcs]; norm_num [epWifiStorm, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      rw [hlm, hlc]; linarith [hj00, hj10, hj01, hj11])
    (by norm_num) t q

private def wf_ll_s1_d1_u₁ : Fin 7 → ℝ := ![
    1 / 500, 57 / (4 * 10 ^ 7), 1163 / 10 ^ 12, 53 / (3125 * 10 ^ 10), 177 / (3125 * 10 ^ 13),
    4143 / 10 ^ 20, 5797 / 10 ^ 22]

private def wf_ll_s1_d1_v₂ : Fin 7 → ℝ := ![
    1 / 100, 741 / 1250000, 429 / (125 * 10 ^ 5), 521 / (25 * 10 ^ 7), 1369 / 10 ^ 10,
    201 / (2 * 10 ^ 10), 2093 / (25 * 10 ^ 11)]

private def wf_ll_s1_d1_u₂ : Fin 7 → ℝ := ![
    599 / 50000, 6131 / 10 ^ 7, 1773 / (5 * 10 ^ 7), 43 / (2 * 10 ^ 7), 1409 / 10 ^ 10,
    1031 / 10 ^ 11, 8559 / 10 ^ 13]

private def wf_ll_s1_d1_v₃ : Fin 7 → ℝ := ![
    1 / 100, 623 / 250000, 741 / 1250000, 71 / (5 * 10 ^ 5), 429 / (125 * 10 ^ 5), 8391 / 10 ^ 9,
    521 / (25 * 10 ^ 7)]

private def wf_ll_s1_d1_u₃ : Fin 7 → ℝ := ![
    2187 / 10 ^ 5, 3189 / 10 ^ 6, 6553 / 10 ^ 7, 151 / 10 ^ 6, 3611 / 10 ^ 8, 8799 / 10 ^ 9,
    1091 / (5 * 10 ^ 8)]

private def wf_ll_s1_d1_u₄ : Fin 7 → ℝ := ![
    1583 / 50000, 2907 / (5 * 10 ^ 5), 327 / 250000, 781 / (25 * 10 ^ 5), 953 / (125 * 10 ^ 5),
    1887 / 10 ^ 8, 4739 / 10 ^ 9]

private def wf_ll_s1_d1_v₅ : Fin 7 → ℝ := ![
    1 / 120000, 181 / (125 * 10 ^ 24), 931 / (5 * 10 ^ 34), 791 / (25 * 10 ^ 38),
    3 / (25 * 10 ^ 39), 161 / (625 * 10 ^ 42), 837 / (5 * 10 ^ 47)]

private theorem wf_ll_s1_d1_hu₁ : ∀ k : Fin 7,
    min epLapHost.load (epLapHost.longer expNegQuad ((k.val : ℝ) * (1973377 / 13536000)))
      ≤ wf_ll_s1_d1_u₁ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ml0 epLapHost wf_ll_s1_d1_u₁
  · ml1 epLapHost_valid epLapHost wf_ll_s1_d1_u₁, 647 / 4000, 10061 / 50000
  · ml1 epLapHost_valid epLapHost wf_ll_s1_d1_u₁, 13507 / (5 * 10 ^ 5), 41167 / 10 ^ 6
  · ml1 epLapHost_valid epLapHost wf_ll_s1_d1_u₁, 51919 / 10 ^ 7, 91913 / 10 ^ 7
  · ml1 epLapHost_valid epLapHost wf_ll_s1_d1_u₁, 12287 / 10 ^ 7, 23897 / 10 ^ 7
  · ml1 epLapHost_valid epLapHost wf_ll_s1_d1_u₁, 35491 / 10 ^ 8, 73129 / 10 ^ 8
  · ml1 epLapHost_valid epLapHost wf_ll_s1_d1_u₁, 2419 / (2 * 10 ^ 7), 1293 / (5 * 10 ^ 6)

private theorem wf_ll_s1_d1_hv₂ : ∀ k : Fin 7,
    scaledLonger 1 epWifiLink expNegQuad ((k.val : ℝ) * (1973377 / 13536000))
      ≤ wf_ll_s1_d1_v₂ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epWifiLink wf_ll_s1_d1_v₂
  · sl1 epWifiLink_valid epWifiLink wf_ll_s1_d1_v₂, 48243 / 10 ^ 5, 27907 / 50000
  · sl1 epWifiLink_valid epWifiLink wf_ll_s1_d1_v₂, 23277 / 10 ^ 5, 31153 / 10 ^ 5
  · sl1 epWifiLink_valid epWifiLink wf_ll_s1_d1_v₂, 11249 / 10 ^ 5, 4349 / 25000
  · sl1 epWifiLink_valid epWifiLink wf_ll_s1_d1_v₂, 54721 / 10 ^ 6, 48659 / (5 * 10 ^ 5)
  · sl1 epWifiLink_valid epWifiLink wf_ll_s1_d1_v₂, 13507 / (5 * 10 ^ 5), 54721 / 10 ^ 6
  · sl1 epWifiLink_valid epWifiLink wf_ll_s1_d1_v₂, 13651 / 10 ^ 6, 1553 / 50000

private theorem wf_ll_s1_d1_hv₃ : ∀ k : Fin 7,
    scaledLonger 1 epWifiStorm expNegQuad ((k.val : ℝ) * (1973377 / 13536000))
      ≤ wf_ll_s1_d1_v₃ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epWifiStorm wf_ll_s1_d1_v₃
  · sl1 epWifiStorm_valid epWifiStorm wf_ll_s1_d1_v₃, 69457 / 10 ^ 5, 74709 / 10 ^ 5
  · sl1 epWifiStorm_valid epWifiStorm wf_ll_s1_d1_v₃, 48243 / 10 ^ 5, 27907 / 50000
  · sl1 epWifiStorm_valid epWifiStorm wf_ll_s1_d1_v₃, 33509 / 10 ^ 5, 20849 / 50000
  · sl1 epWifiStorm_valid epWifiStorm wf_ll_s1_d1_v₃, 23277 / 10 ^ 5, 31153 / 10 ^ 5
  · sl1 epWifiStorm_valid epWifiStorm wf_ll_s1_d1_v₃, 647 / 4000, 23277 / 10 ^ 5
  · sl1 epWifiStorm_valid epWifiStorm wf_ll_s1_d1_v₃, 11249 / 10 ^ 5, 4349 / 25000

private theorem wf_ll_s1_d1_hv₅ : ∀ k : Fin 7,
    scaledLonger 1 epRtHost expNegQuad ((k.val : ℝ) * (1973377 / 13536000))
      ≤ wf_ll_s1_d1_v₅ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epRtHost wf_ll_s1_d1_v₅
  · sl1 epRtHost_valid epRtHost wf_ll_s1_d1_v₅, 20361 / 10 ^ 9, 81739 / 10 ^ 9
  · sl1 epRtHost_valid epRtHost wf_ll_s1_d1_v₅, 5413 / (25 * 10 ^ 9), 19203 / (2 * 10 ^ 10)
  · sl1 epRtHost_valid epRtHost wf_ll_s1_d1_v₅, 13897 / 10 ^ 12, 63319 / 10 ^ 12
  · sl1 epRtHost_valid epRtHost wf_ll_s1_d1_v₅, 19389 / 10 ^ 13, 89447 / 10 ^ 13
  · sl1 epRtHost_valid epRtHost wf_ll_s1_d1_v₅, 41729 / 10 ^ 14, 19389 / 10 ^ 13
  · sl1 epRtHost_valid epRtHost wf_ll_s1_d1_v₅, 5923 / (5 * 10 ^ 13), 27647 / (5 * 10 ^ 13)

private theorem wf_ll_s1_d1 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {r : RegimeLayout} {s : Fin 2} {D : Ω → Draw (Fin 3) 2}
    (hD : Prior r.told (mkRegimeMember r) P D)
    (ep : DelayEpisodeSpecs r.told (mkRegimeMember r) 0 (r.told.host s))
    (jr : JitterExpRates r.told (mkRegimeMember r) 0 (r.told.host s))
    (hht : ep.hostTx = epLapHost) (hlp : ep.linkPause = epWifiLink)
    (hms : ep.mediumStorm = epWifiStorm) (hcs : ep.channelStorm = epWifiStorm)
    (hhr : ep.hostRx = epRtHost)
    (htx : jr.txRate = 1000) (hown : jr.ownRate = 500) (hpkt : jr.pktRate = 500)
    (hrx : 1000 ≤ jr.rxRate)
    (hrtt : (mkRegimeMember r).roundTrip 0 (r.told.host s) = 1 / 125)
    (hsc : (mkRegimeMember r).stormCoupling 0 (r.told.host s) = 1)
    (hcc : (mkRegimeMember r).channelCoupling 0 (r.told.host s) = 1)
    (hsf : (mkRegimeMember r).stormJitterFactor 0 (r.told.host s) = 1)
    (hcf : (mkRegimeMember r).channelJitterFactor 0 (r.told.host s) = 1)
    (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember r) (D ω) 0 (r.told.host s)
        t q (635 / 384 - 7 / 10)} ≤ ENNReal.ofReal (609 / (125 * 10 ^ 6)) := by
  have hne : (0 : Fin 3) ≠ r.told.host s := by
    exact regime_host_ne_zero r s
  have hu₁ : ∀ k : Fin 7, min (ep).hostTx.load ((ep).hostTx.longer expNegQuad ((k.val :
    ℝ) * (1973377 / 13536000))) ≤ wf_ll_s1_d1_u₁ k := by
    rw [hht]; exact wf_ll_s1_d1_hu₁
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (ep).linkPause expNegQuad ((k.val :
    ℝ) * (1973377 / 13536000)) ≤ wf_ll_s1_d1_v₂ k := by
    rw [hlp]; exact wf_ll_s1_d1_hv₂
  have hv₃ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember r).stormCoupling 0 (r.told.host s)) (ep).mediumStorm expNegQuad
    ((k.val : ℝ) * (1973377 / 13536000)) ≤ wf_ll_s1_d1_v₃ k := by
    rw [hsc, hms]; exact wf_ll_s1_d1_hv₃
  have hv₄ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember r).channelCoupling 0 (r.told.host s)) ep.channelStorm expNegQuad
    ((k.val : ℝ) * (1973377 / 13536000)) ≤ wf_ll_s1_d1_v₃ k :=
    fun k => by rw [hcc, hcs, ← hsc, ← hms]; exact hv₃ k
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (ep).hostRx expNegQuad ((k.val :
    ℝ) * (1973377 / 13536000)) ≤ wf_ll_s1_d1_v₅ k := by
    rw [hhr]; exact wf_ll_s1_d1_hv₅
  have hstep2 : ∀ k : Fin 7, abelConvAt wf_ll_s1_d1_u₁ wf_ll_s1_d1_v₂ k ≤ wf_ll_s1_d1_u₂ k := by abel7 wf_ll_s1_d1_u₁ wf_ll_s1_d1_v₂ wf_ll_s1_d1_u₂
  have hstep3 : ∀ k : Fin 7, abelConvAt wf_ll_s1_d1_u₂ wf_ll_s1_d1_v₃ k ≤ wf_ll_s1_d1_u₃ k := by abel7 wf_ll_s1_d1_u₂ wf_ll_s1_d1_v₃ wf_ll_s1_d1_u₃
  have hstep4 : ∀ k : Fin 7, abelConvAt wf_ll_s1_d1_u₃ wf_ll_s1_d1_v₃ k ≤ wf_ll_s1_d1_u₄ k := by abel7 wf_ll_s1_d1_u₃ wf_ll_s1_d1_v₃ wf_ll_s1_d1_u₄
  have hstep5 : abelConvAt wf_ll_s1_d1_u₄ wf_ll_s1_d1_v₅ (Fin.last 6) ≤ 237 / (5 * 10 ^ 7) :=
    abelConvAt_last_fin7 (by norm_num [wf_ll_s1_d1_u₄, wf_ll_s1_d1_v₅])
  mkj_rx hj00 jr htx hown hpkt hrx, 1, 450, 10 / 141, 1879 / (25 * 10 ^ 5), 211 / (2 * 10 ^ 12)
  mkj_rx hj10 jr htx hown hpkt hrx, 2, 475 / 2, 10 / 141, 7929 / (5 * 10 ^ 5), 259 / (625 * 10 ^ 5)
  mkj_rx hj01 jr htx hown hpkt hrx, 2, 475 / 2, 10 / 141, 7929 / (5 * 10 ^ 5), 259 / (625 * 10 ^ 5)
  mkj_rx hj11 jr htx hown hpkt hrx, 3, 150, 10 / 141, 35203 / (5 * 10 ^ 5), 4859 / 10 ^ 7
  exact obsDelay6_fullStorm_le hD hne (ep) (jr)
    (h := 1973377 / 13536000) (B_jit := 10 / 141) (q_ep := 237 / (5 * 10 ^ 7)) (q_jit :=
      329 / (25 * 10 ^ 8))
    (θ₀₀ := 450) (θ₁₀ := 475 / 2) (θ₀₁ := 475 / 2) (θ₁₁ := 150)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p wf_ll_s1_d1_u₁) (by fin7_p wf_ll_s1_d1_v₂) (by fin7_p wf_ll_s1_d1_v₂) (by fin7_a wf_ll_s1_d1_v₂) (by fin7_p wf_ll_s1_d1_u₂)
    (by fin7_p wf_ll_s1_d1_v₃) (by fin7_p wf_ll_s1_d1_v₃) (by fin7_a wf_ll_s1_d1_v₃) (by fin7_p wf_ll_s1_d1_u₃)
    (by fin7_p wf_ll_s1_d1_v₃) (by fin7_p wf_ll_s1_d1_v₃) (by fin7_a wf_ll_s1_d1_v₃) (by fin7_p wf_ll_s1_d1_u₄)
    (by fin7_p wf_ll_s1_d1_v₅) (by fin7_p wf_ll_s1_d1_v₅) (by fin7_a wf_ll_s1_d1_v₅)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₃ hstep3 hv₄ hstep4 hv₅ hstep5
    (by rw [htx, hown, hpkt]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith⟩)
    (by rw [htx, hown, hpkt, hsf]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith⟩)
    (by rw [htx, hown, hpkt, hcf]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith⟩)
    (by rw [htx, hown, hpkt, hsf, hcf]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith⟩)
    (by
      rw [hsf, hcf]; norm_num only
      have hlm : ep.mediumStorm.load = 1 / 100 := by
        rw [hms]; norm_num [epWifiStorm, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      have hlc : ep.channelStorm.load = 1 / 100 := by
        rw [hcs]; norm_num [epWifiStorm, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      rw [hlm, hlc]; linarith [hj00, hj10, hj01, hj11])
    (by norm_num) t q

private def wf_ll_s1_d2_u₁ : Fin 7 → ℝ := ![
    1 / 500, 28 / 78125, 79 / 1250000, 1117 / 10 ^ 8, 247 / (125 * 10 ^ 6), 1759 / (5 * 10 ^ 9),
    6327 / 10 ^ 11]

private def wf_ll_s1_d2_v₂ : Fin 7 → ℝ := ![
    1 / 100, 661 / 125000, 2659 / 10 ^ 6, 1339 / 10 ^ 6, 6747 / 10 ^ 7, 1703 / (5 * 10 ^ 6),
    1723 / 10 ^ 7]

private def wf_ll_s1_d2_u₂ : Fin 7 → ℝ := ![
    599 / 50000, 5653 / 10 ^ 6, 2729 / 10 ^ 6, 677 / (5 * 10 ^ 5), 6787 / 10 ^ 7,
    171 / (5 * 10 ^ 5), 1729 / 10 ^ 7]

private def wf_ll_s1_d2_v₃ : Fin 7 → ℝ := ![
    1 / 100, 373 / 50000, 661 / 125000, 3749 / 10 ^ 6, 2659 / 10 ^ 6, 943 / (5 * 10 ^ 5),
    1339 / 10 ^ 6]

private def wf_ll_s1_d2_u₃ : Fin 7 → ℝ := ![
    2187 / 10 ^ 5, 1309 / 10 ^ 5, 8031 / 10 ^ 6, 641 / 125000, 3363 / 10 ^ 6, 2249 / 10 ^ 6,
    1529 / 10 ^ 6]

private def wf_ll_s1_d2_u₄ : Fin 7 → ℝ := ![
    1583 / 50000, 64 / 3125, 333 / 25000, 8909 / 10 ^ 6, 6063 / 10 ^ 6, 261 / 62500,
    581 / (2 * 10 ^ 5)]

private def wf_ll_s1_d2_v₅ : Fin 7 → ℝ := ![
    1 / 120000, 1669 / (2 * 10 ^ 14), 203 / (4 * 10 ^ 18), 109 / (2 * 10 ^ 22), 4651 / 10 ^ 27,
    1559 / 10 ^ 29, 1339 / 10 ^ 31]

private theorem wf_ll_s1_d2_hu₁ : ∀ k : Fin 7,
    min epLapHost.load (epLapHost.longer expNegQuad ((k.val : ℝ) * (190429 / 5472000)))
      ≤ wf_ll_s1_d2_u₁ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ml0 epLapHost wf_ll_s1_d2_u₁
  · ml1 epLapHost_valid epLapHost wf_ll_s1_d2_u₁, 32363 / 50000, 13639 / 20000
  · ml1 epLapHost_valid epLapHost wf_ll_s1_d2_u₁, 8379 / 20000, 9301 / 20000
  · ml1 epLapHost_valid epLapHost wf_ll_s1_d2_u₁, 27119 / 10 ^ 5, 6343 / 20000
  · ml1 epLapHost_valid epLapHost wf_ll_s1_d2_u₁, 439 / 2500, 676 / 3125
  · ml1 epLapHost_valid epLapHost wf_ll_s1_d2_u₁, 5691 / 50000, 14761 / 10 ^ 5
  · ml1 epLapHost_valid epLapHost wf_ll_s1_d2_u₁, 14787 / (2 * 10 ^ 5), 2521 / 25000

private theorem wf_ll_s1_d2_hv₂ : ∀ k : Fin 7,
    scaledLonger 1 epWifiLink expNegQuad ((k.val : ℝ) * (190429 / 5472000))
      ≤ wf_ll_s1_d2_v₂ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epWifiLink wf_ll_s1_d2_v₂
  · sl1 epWifiLink_valid epWifiLink wf_ll_s1_d2_v₂, 8403 / 10000, 43503 / 50000
  · sl1 epWifiLink_valid epWifiLink wf_ll_s1_d2_v₂, 7061 / 10000, 757 / 1000
  · sl1 epWifiLink_valid epWifiLink wf_ll_s1_d2_v₂, 59333 / 10 ^ 5, 65863 / 10 ^ 5
  · sl1 epWifiLink_valid epWifiLink wf_ll_s1_d2_v₂, 49857 / 10 ^ 5, 7163 / 12500
  · sl1 epWifiLink_valid epWifiLink wf_ll_s1_d2_v₂, 8379 / 20000, 49857 / 10 ^ 5
  · sl1 epWifiLink_valid epWifiLink wf_ll_s1_d2_v₂, 7041 / 20000, 43379 / 10 ^ 5

private theorem wf_ll_s1_d2_hv₃ : ∀ k : Fin 7,
    scaledLonger 1 epWifiStorm expNegQuad ((k.val : ℝ) * (190429 / 5472000))
      ≤ wf_ll_s1_d2_v₃ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epWifiStorm wf_ll_s1_d2_v₃
  · sl1 epWifiStorm_valid epWifiStorm wf_ll_s1_d2_v₃, 22917 / 25000, 93277 / 10 ^ 5
  · sl1 epWifiStorm_valid epWifiStorm wf_ll_s1_d2_v₃, 8403 / 10000, 43503 / 50000
  · sl1 epWifiStorm_valid epWifiStorm wf_ll_s1_d2_v₃, 19257 / 25000, 20289 / 25000
  · sl1 epWifiStorm_valid epWifiStorm wf_ll_s1_d2_v₃, 7061 / 10000, 757 / 1000
  · sl1 epWifiStorm_valid epWifiStorm wf_ll_s1_d2_v₃, 32363 / 50000, 7061 / 10000
  · sl1 epWifiStorm_valid epWifiStorm wf_ll_s1_d2_v₃, 59333 / 10 ^ 5, 65863 / 10 ^ 5

private theorem wf_ll_s1_d2_hv₅ : ∀ k : Fin 7,
    scaledLonger 1 epRtHost expNegQuad ((k.val : ℝ) * (190429 / 5472000))
      ≤ wf_ll_s1_d2_v₅ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epRtHost wf_ll_s1_d2_v₅
  · sl1 epRtHost_valid epRtHost wf_ll_s1_d2_v₅, 7907 / 250000, 62279 / 10 ^ 6
  · sl1 epRtHost_valid epRtHost wf_ll_s1_d2_v₅, 3139 / (2 * 10 ^ 6), 23831 / (5 * 10 ^ 6)
  · sl1 epRtHost_valid epRtHost wf_ll_s1_d2_v₅, 7981 / (5 * 10 ^ 7), 7281 / (125 * 10 ^ 5)
  · sl1 epRtHost_valid epRtHost wf_ll_s1_d2_v₅, 13631 / (5 * 10 ^ 8), 2707 / (25 * 10 ^ 6)
  · sl1 epRtHost_valid epRtHost wf_ll_s1_d2_v₅, 65561 / 10 ^ 10, 13631 / (5 * 10 ^ 8)
  · sl1 epRtHost_valid epRtHost wf_ll_s1_d2_v₅, 1247 / (625 * 10 ^ 6), 85327 / 10 ^ 10

private theorem wf_ll_s1_d2 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {r : RegimeLayout} {s : Fin 2} {D : Ω → Draw (Fin 3) 2}
    (hD : Prior r.told (mkRegimeMember r) P D)
    (ep : DelayEpisodeSpecs r.told (mkRegimeMember r) 0 (r.told.host s))
    (jr : JitterExpRates r.told (mkRegimeMember r) 0 (r.told.host s))
    (hht : ep.hostTx = epLapHost) (hlp : ep.linkPause = epWifiLink)
    (hms : ep.mediumStorm = epWifiStorm) (hcs : ep.channelStorm = epWifiStorm)
    (hhr : ep.hostRx = epRtHost)
    (htx : jr.txRate = 1000) (hown : jr.ownRate = 500) (hpkt : jr.pktRate = 500)
    (hrx : 1000 ≤ jr.rxRate)
    (hrtt : (mkRegimeMember r).roundTrip 0 (r.told.host s) = 1 / 125)
    (hsc : (mkRegimeMember r).stormCoupling 0 (r.told.host s) = 1)
    (hcc : (mkRegimeMember r).channelCoupling 0 (r.told.host s) = 1)
    (hsf : (mkRegimeMember r).stormJitterFactor 0 (r.told.host s) = 1)
    (hcf : (mkRegimeMember r).channelJitterFactor 0 (r.told.host s) = 1)
    (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember r) (D ω) 0 (r.told.host s)
        t q (635 / 384 - 2 * (7 / 10))} ≤ ENNReal.ofReal (193 / 62500) := by
  have hne : (0 : Fin 3) ≠ r.told.host s := by
    exact regime_host_ne_zero r s
  have hu₁ : ∀ k : Fin 7, min (ep).hostTx.load ((ep).hostTx.longer expNegQuad ((k.val :
    ℝ) * (190429 / 5472000))) ≤ wf_ll_s1_d2_u₁ k := by
    rw [hht]; exact wf_ll_s1_d2_hu₁
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (ep).linkPause expNegQuad ((k.val :
    ℝ) * (190429 / 5472000)) ≤ wf_ll_s1_d2_v₂ k := by
    rw [hlp]; exact wf_ll_s1_d2_hv₂
  have hv₃ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember r).stormCoupling 0 (r.told.host s)) (ep).mediumStorm expNegQuad
    ((k.val : ℝ) * (190429 / 5472000)) ≤ wf_ll_s1_d2_v₃ k := by
    rw [hsc, hms]; exact wf_ll_s1_d2_hv₃
  have hv₄ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember r).channelCoupling 0 (r.told.host s)) ep.channelStorm expNegQuad
    ((k.val : ℝ) * (190429 / 5472000)) ≤ wf_ll_s1_d2_v₃ k :=
    fun k => by rw [hcc, hcs, ← hsc, ← hms]; exact hv₃ k
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (ep).hostRx expNegQuad ((k.val :
    ℝ) * (190429 / 5472000)) ≤ wf_ll_s1_d2_v₅ k := by
    rw [hhr]; exact wf_ll_s1_d2_hv₅
  have hstep2 : ∀ k : Fin 7, abelConvAt wf_ll_s1_d2_u₁ wf_ll_s1_d2_v₂ k ≤ wf_ll_s1_d2_u₂ k := by abel7 wf_ll_s1_d2_u₁ wf_ll_s1_d2_v₂ wf_ll_s1_d2_u₂
  have hstep3 : ∀ k : Fin 7, abelConvAt wf_ll_s1_d2_u₂ wf_ll_s1_d2_v₃ k ≤ wf_ll_s1_d2_u₃ k := by abel7 wf_ll_s1_d2_u₂ wf_ll_s1_d2_v₃ wf_ll_s1_d2_u₃
  have hstep4 : ∀ k : Fin 7, abelConvAt wf_ll_s1_d2_u₃ wf_ll_s1_d2_v₃ k ≤ wf_ll_s1_d2_u₄ k := by abel7 wf_ll_s1_d2_u₃ wf_ll_s1_d2_v₃ wf_ll_s1_d2_u₄
  have hstep5 : abelConvAt wf_ll_s1_d2_u₄ wf_ll_s1_d2_v₅ (Fin.last 6) ≤ 1453 / (5 * 10 ^ 5) :=
    abelConvAt_last_fin7 (by norm_num [wf_ll_s1_d2_u₄, wf_ll_s1_d2_v₅])
  mkj_rx hj00 jr htx hown hpkt hrx, 1, 425, 7 / 190, 10459 / (5 * 10 ^ 5), 1287 / (5 * 10 ^ 7)
  mkj_rx hj10 jr htx hown hpkt hrx, 2, 425 / 2, 7 / 190, 14139 / 10 ^ 5, 467 / 62500
  mkj_rx hj01 jr htx hown hpkt hrx, 2, 425 / 2, 7 / 190, 14139 / 10 ^ 5, 467 / 62500
  mkj_rx hj11 jr htx hown hpkt hrx, 3, 400 / 3, 7 / 190, 29287 / 10 ^ 5, 6679 / 10 ^ 5
  exact obsDelay6_fullStorm_le hD hne (ep) (jr)
    (h := 190429 / 5472000) (B_jit := 7 / 190) (q_ep := 1453 / (5 * 10 ^ 5)) (q_jit :=
      1819 / 10 ^ 7)
    (θ₀₀ := 425) (θ₁₀ := 425 / 2) (θ₀₁ := 425 / 2) (θ₁₁ := 400 / 3)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p wf_ll_s1_d2_u₁) (by fin7_p wf_ll_s1_d2_v₂) (by fin7_p wf_ll_s1_d2_v₂) (by fin7_a wf_ll_s1_d2_v₂) (by fin7_p wf_ll_s1_d2_u₂)
    (by fin7_p wf_ll_s1_d2_v₃) (by fin7_p wf_ll_s1_d2_v₃) (by fin7_a wf_ll_s1_d2_v₃) (by fin7_p wf_ll_s1_d2_u₃)
    (by fin7_p wf_ll_s1_d2_v₃) (by fin7_p wf_ll_s1_d2_v₃) (by fin7_a wf_ll_s1_d2_v₃) (by fin7_p wf_ll_s1_d2_u₄)
    (by fin7_p wf_ll_s1_d2_v₅) (by fin7_p wf_ll_s1_d2_v₅) (by fin7_a wf_ll_s1_d2_v₅)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₃ hstep3 hv₄ hstep4 hv₅ hstep5
    (by rw [htx, hown, hpkt]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith⟩)
    (by rw [htx, hown, hpkt, hsf]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith⟩)
    (by rw [htx, hown, hpkt, hcf]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith⟩)
    (by rw [htx, hown, hpkt, hsf, hcf]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith⟩)
    (by
      rw [hsf, hcf]; norm_num only
      have hlm : ep.mediumStorm.load = 1 / 100 := by
        rw [hms]; norm_num [epWifiStorm, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      have hlc : ep.channelStorm.load = 1 / 100 := by
        rw [hcs]; norm_num [epWifiStorm, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      rw [hlm, hlc]; linarith [hj00, hj10, hj01, hj11])
    (by norm_num) t q

private theorem wf_ll_spk_miss_le_ho_cramer :
    epBusyCramer epWifiOut expNegQuad (0) ≤ 3 / 400 ∧
    epTwiceCramer epWifiOut expNegQuad (0) ≤ 3 / 400 ∧
    epBusyCramer epWifiOut expNegQuad (7 / 40) ≤ 25493 / 10 ^ 7 ∧
    epTwiceCramer epWifiOut expNegQuad (7 / 40) ≤ 3257 / 1250000 ∧
    epBusyCramer epWifiOut expNegQuad (7 / 20) ≤ 17267 / (2 * 10 ^ 7) ∧
    epTwiceCramer epWifiOut expNegQuad (7 / 20) ≤ 2299 / (25 * 10 ^ 5) ∧
    epBusyCramer epWifiOut expNegQuad (21 / 40) ≤ 15189 / (5 * 10 ^ 7) ∧
    epTwiceCramer epWifiOut expNegQuad (21 / 40) ≤ 36003 / 10 ^ 8 ∧
    epBusyCramer epWifiOut expNegQuad (7 / 10) ≤ 2231 / (2 * 10 ^ 7) ∧
    epTwiceCramer epWifiOut expNegQuad (7 / 10) ≤ 839 / (5 * 10 ^ 6) ∧
    epBusyCramer epWifiOut expNegQuad (7 / 8) ≤ 42773 / 10 ^ 9 ∧
    epTwiceCramer epWifiOut expNegQuad (7 / 8) ≤ 99023 / 10 ^ 9 ∧
    epBusyCramer epWifiOut expNegQuad (21 / 20) ≤ 17069 / 10 ^ 9 ∧
    epTwiceCramer epWifiOut expNegQuad (21 / 20) ≤ 73319 / 10 ^ 9 ∧
    epBusyCramer epWifiOut expNegQuad (49 / 40) ≤ 70433 / 10 ^ 10 ∧
    epTwiceCramer epWifiOut expNegQuad (49 / 40) ≤ 31647 / (5 * 10 ^ 8) ∧
    epBusyCramer epWifiOut expNegQuad (7 / 5) ≤ 29831 / 10 ^ 10 ∧
    epTwiceCramer epWifiOut expNegQuad (7 / 5) ≤ 29617 / (5 * 10 ^ 8) := by
  mkB0 hoB_0 ho2_0 epWifiOut, 0, 3 / 400, 3 / 400
  mkB1 hoB_1 ho2_1 epWifiOut_valid epWifiOut, 7 / 40, 25493 / 10 ^ 7, 3257 / 1250000,
    12211 / (5 * 10 ^ 6), 49891 / 50000, 80273 / 10 ^ 5, 37351 / 50000, 79653 / 10 ^ 5
  mkB1 hoB_2 ho2_2 epWifiOut_valid epWifiOut, 7 / 20, 17267 / (2 * 10 ^ 7), 2299 / (25 * 10 ^ 5),
    77021 / 10 ^ 8, 24891 / 25000, 64437 / 10 ^ 5, 13951 / 25000, 12689 / 20000
  mkB1 hoB_3 ho2_3 epWifiOut_valid epWifiOut, 21 / 40, 15189 / (5 * 10 ^ 7), 36003 / 10 ^ 8,
    24377 / 10 ^ 8, 49673 / 50000, 2069 / 4000, 41687 / 10 ^ 5, 6317 / 12500
  mkB1 hoB_4 ho2_4 epWifiOut_valid epWifiOut, 7 / 10, 2231 / (2 * 10 ^ 7), 839 / (5 * 10 ^ 6),
    19373 / (25 * 10 ^ 7), 99129 / 10 ^ 5, 41521 / 10 ^ 5, 15571 / 50000, 40253 / 10 ^ 5
  mkB1 hoB_5 ho2_5 epWifiOut_valid epWifiOut, 7 / 8, 42773 / 10 ^ 9, 99023 / 10 ^ 9,
    12387 / (5 * 10 ^ 8), 98913 / 10 ^ 5, 33331 / 10 ^ 5, 11633 / 50000, 32063 / 10 ^ 5
  mkB1 hoB_6 ho2_6 epWifiOut_valid epWifiOut, 21 / 20, 17069 / 10 ^ 9, 73319 / 10 ^ 9,
    4987 / (625 * 10 ^ 6), 98697 / 10 ^ 5, 26757 / 10 ^ 5, 8693 / 50000, 25541 / 10 ^ 5
  mkB1 hoB_7 ho2_7 epWifiOut_valid epWifiOut, 49 / 40, 70433 / 10 ^ 10, 31647 / (5 * 10 ^ 8),
    5189 / (2 * 10 ^ 9), 98481 / 10 ^ 5, 21481 / 10 ^ 5, 6499 / 50000, 20347 / 10 ^ 5
  mkB1 hoB_8 ho2_8 epWifiOut_valid epWifiOut, 7 / 5, 29831 / 10 ^ 10, 29617 / (5 * 10 ^ 8),
    42683 / (5 * 10 ^ 10), 49133 / 50000, 17249 / 10 ^ 5, 97247 / 10 ^ 6, 16213 / 10 ^ 5
  exact ⟨hoB_0, ho2_0, hoB_1, ho2_1, hoB_2, ho2_2, hoB_3, ho2_3, hoB_4, ho2_4, hoB_5, ho2_5, hoB_6, ho2_6, hoB_7, ho2_7, hoB_8, ho2_8⟩

private theorem wf_ll_spk_miss_le_hm_cramer :
    epBusyCramer epWifiStorm expNegQuad (0) ≤ 1 / 100 ∧
    epTwiceCramer epWifiStorm expNegQuad (0) ≤ 1 / 100 ∧
    epBusyCramer epWifiStorm expNegQuad (7 / 40) ≤ 20789 / 10 ^ 7 ∧
    epTwiceCramer epWifiStorm expNegQuad (7 / 40) ≤ 21789 / 10 ^ 7 ∧
    epBusyCramer epWifiStorm expNegQuad (7 / 20) ≤ 45139 / 10 ^ 8 ∧
    epTwiceCramer epWifiStorm expNegQuad (7 / 20) ≤ 55139 / 10 ^ 8 ∧
    epBusyCramer epWifiStorm expNegQuad (21 / 40) ≤ 10843 / 10 ^ 8 ∧
    epTwiceCramer epWifiStorm expNegQuad (21 / 40) ≤ 20843 / 10 ^ 8 ∧
    epBusyCramer epWifiStorm expNegQuad (7 / 10) ≤ 28369 / 10 ^ 9 ∧
    epTwiceCramer epWifiStorm expNegQuad (7 / 10) ≤ 12837 / 10 ^ 8 ∧
    epBusyCramer epWifiStorm expNegQuad (7 / 8) ≤ 39359 / (5 * 10 ^ 9) ∧
    epTwiceCramer epWifiStorm expNegQuad (7 / 8) ≤ 2697 / (25 * 10 ^ 6) ∧
    epBusyCramer epWifiStorm expNegQuad (21 / 20) ≤ 22609 / 10 ^ 10 ∧
    epTwiceCramer epWifiStorm expNegQuad (21 / 20) ≤ 10227 / 10 ^ 8 ∧
    epBusyCramer epWifiStorm expNegQuad (49 / 40) ≤ 33051 / (5 * 10 ^ 10) ∧
    epTwiceCramer epWifiStorm expNegQuad (49 / 40) ≤ 10067 / 10 ^ 8 ∧
    epBusyCramer epWifiStorm expNegQuad (7 / 5) ≤ 19529 / 10 ^ 11 ∧
    epTwiceCramer epWifiStorm expNegQuad (7 / 5) ≤ 501 / (5 * 10 ^ 6) := by
  mkB0 hmB_0 hm2_0 epWifiStorm, 0, 1 / 100, 1 / 100
  mkB1 hmB_1 hm2_1 epWifiStorm_valid epWifiStorm, 7 / 40, 20789 / 10 ^ 7, 21789 / 10 ^ 7,
    4669 / (25 * 10 ^ 5), 24891 / 25000, 71713 / 10 ^ 5, 12913 / 20000, 70469 / 10 ^ 5
  mkB1 hmB_2 hm2_2 epWifiStorm_valid epWifiStorm, 7 / 20, 45139 / 10 ^ 8, 55139 / 10 ^ 8,
    33401 / 10 ^ 8, 99129 / 10 ^ 5, 12857 / 25000, 41687 / 10 ^ 5, 49659 / 10 ^ 5
  mkB1 hmB_3 hm2_3 epWifiStorm_valid epWifiStorm, 21 / 40, 10843 / 10 ^ 8, 20843 / 10 ^ 8,
    15097 / (25 * 10 ^ 7), 98697 / 10 ^ 5, 36881 / 10 ^ 5, 26917 / 10 ^ 5, 6999 / 20000
  mkB1 hmB_4 hm2_4 epWifiStorm_valid epWifiStorm, 7 / 10, 28369 / 10 ^ 9, 12837 / 10 ^ 8,
    2217 / (2 * 10 ^ 8), 49133 / 50000, 529 / 2000, 8693 / 50000, 24663 / 10 ^ 5
  mkB1 hmB_5 hm2_5 epWifiStorm_valid epWifiStorm, 7 / 8, 39359 / (5 * 10 ^ 9),
    2697 / (25 * 10 ^ 6), 10391 / (5 * 10 ^ 9), 97837 / 10 ^ 5, 18973 / 10 ^ 5, 5621 / 50000,
    8693 / 50000
  mkB1 hmB_6 hm2_6 epWifiStorm_valid epWifiStorm, 21 / 20, 22609 / 10 ^ 10, 10227 / 10 ^ 8,
    20037 / (5 * 10 ^ 10), 9741 / 10000, 13617 / 10 ^ 5, 72851 / 10 ^ 6, 1533 / 12500
  mkB1 hmB_7 hm2_7 epWifiStorm_valid epWifiStorm, 49 / 40, 33051 / (5 * 10 ^ 10), 10067 / 10 ^ 8,
    80119 / 10 ^ 12, 12123 / 12500, 24453 / 250000, 23701 / (5 * 10 ^ 5), 86621 / 10 ^ 6
  mkB1 hmB_8 hm2_8 epWifiStorm_valid epWifiStorm, 7 / 5, 19529 / 10 ^ 11, 501 / (5 * 10 ^ 6),
    3341 / (2 * 10 ^ 11), 96561 / 10 ^ 5, 70377 / 10 ^ 6, 7757 / 250000, 61309 / 10 ^ 6
  exact ⟨hmB_0, hm2_0, hmB_1, hm2_1, hmB_2, hm2_2, hmB_3, hm2_3, hmB_4, hm2_4, hmB_5, hm2_5, hmB_6, hm2_6, hmB_7, hm2_7, hmB_8, hm2_8⟩

private theorem wf_ll_spk_miss_le_hl_cramer :
    epBusyCramer epWifiBurst expNegQuad (0) ≤ 1 / 50 ∧
    epTwiceCramer epWifiBurst expNegQuad (0) ≤ 1 / 50 ∧
    epBusyCramer epWifiBurst expNegQuad (7 / 40) ≤ 35443 / (5 * 10 ^ 7) ∧
    epTwiceCramer epWifiBurst expNegQuad (7 / 40) ≤ 11089 / 10 ^ 7 ∧
    epBusyCramer epWifiBurst expNegQuad (7 / 20) ≤ 40129 / 10 ^ 9 ∧
    epTwiceCramer epWifiBurst expNegQuad (7 / 20) ≤ 44013 / 10 ^ 8 ∧
    epBusyCramer epWifiBurst expNegQuad (21 / 40) ≤ 3703 / (2 * 10 ^ 9) ∧
    epTwiceCramer epWifiBurst expNegQuad (21 / 40) ≤ 20093 / (5 * 10 ^ 7) ∧
    epBusyCramer epWifiBurst expNegQuad (7 / 10) ≤ 40849 / (5 * 10 ^ 11) ∧
    epTwiceCramer epWifiBurst expNegQuad (7 / 10) ≤ 40009 / 10 ^ 8 ∧
    epBusyCramer epWifiBurst expNegQuad (7 / 8) ≤ 39607 / 10 ^ 13 ∧
    epTwiceCramer epWifiBurst expNegQuad (7 / 8) ≤ 40001 / 10 ^ 8 ∧
    epBusyCramer epWifiBurst expNegQuad (21 / 20) ≤ 21793 / 10 ^ 14 ∧
    epTwiceCramer epWifiBurst expNegQuad (21 / 20) ≤ 40001 / 10 ^ 8 ∧
    epBusyCramer epWifiBurst expNegQuad (49 / 40) ≤ 13947 / 10 ^ 15 ∧
    epTwiceCramer epWifiBurst expNegQuad (49 / 40) ≤ 40001 / 10 ^ 8 ∧
    epBusyCramer epWifiBurst expNegQuad (7 / 5) ≤ 2621 / (25 * 10 ^ 14) ∧
    epTwiceCramer epWifiBurst expNegQuad (7 / 5) ≤ 40001 / 10 ^ 8 := by
  mkB0 hlB_0 hl2_0 epWifiBurst, 0, 1 / 50, 1 / 50
  mkB1 hlB_1 hl2_1 epWifiBurst_valid epWifiBurst, 7 / 40, 35443 / (5 * 10 ^ 7), 11089 / 10 ^ 7,
    31891 / 10 ^ 8, 97837 / 10 ^ 5, 45499 / 10 ^ 5, 33497 / 10 ^ 5, 41687 / 10 ^ 5
  mkB1 hlB_2 hl2_2 epWifiBurst_valid epWifiBurst, 7 / 20, 40129 / 10 ^ 9, 44013 / 10 ^ 8,
    209 / (4 * 10 ^ 7), 2393 / 2500, 10353 / 50000, 5621 / 50000, 8693 / 50000
  mkB1 hlB_3 hl2_3 epWifiBurst_valid epWifiBurst, 21 / 40, 3703 / (2 * 10 ^ 9),
    20093 / (5 * 10 ^ 7), 10571 / 10 ^ 11, 93649 / 10 ^ 5, 11809 / 125000, 38317 / 10 ^ 6,
    72851 / 10 ^ 6
  mkB1 hlB_4 hl2_4 epWifiBurst_valid epWifiBurst, 7 / 10, 40849 / (5 * 10 ^ 11), 40009 / 10 ^ 8,
    6877 / (25 * 10 ^ 11), 45811 / 50000, 21763 / (5 * 10 ^ 5), 6817 / (5 * 10 ^ 5), 7757 / 250000
  mkB1 hlB_5 hl2_5 epWifiBurst_valid epWifiBurst, 7 / 8, 39607 / 10 ^ 13, 40001 / 10 ^ 8,
    45617 / (5 * 10 ^ 14), 2241 / 2500, 2047 / 10 ^ 5, 51843 / 10 ^ 7, 6817 / (5 * 10 ^ 5)
  mkB1 hlB_6 hl2_6 epWifiBurst_valid epWifiBurst, 21 / 20, 21793 / 10 ^ 14, 40001 / 10 ^ 8,
    4759 / (125 * 10 ^ 13), 877 / 1000, 19851 / (2 * 10 ^ 6), 5321 / (25 * 10 ^ 5), 62527 / 10 ^ 7
  mkB1 hlB_7 hl2_7 epWifiBurst_valid epWifiBurst, 49 / 40, 13947 / 10 ^ 15, 40001 / 10 ^ 8,
    3967 / (2 * 10 ^ 16), 85803 / 10 ^ 5, 9991 / (2 * 10 ^ 6), 47131 / (5 * 10 ^ 7),
    15053 / (5 * 10 ^ 6)
  mkB1 hlB_8 hl2_8 epWifiBurst_valid epWifiBurst, 7 / 5, 2621 / (25 * 10 ^ 14), 40001 / 10 ^ 8,
    12763 / 10 ^ 18, 41973 / 50000, 3271 / 1250000, 44767 / 10 ^ 8, 15231 / 10 ^ 7
  exact ⟨hlB_0, hl2_0, hlB_1, hl2_1, hlB_2, hl2_2, hlB_3, hl2_3, hlB_4, hl2_4, hlB_5, hl2_5, hlB_6, hl2_6, hlB_7, hl2_7, hlB_8, hl2_8⟩

private abbrev wf_ll_spk_miss_le_uR : Fin 5 → ℝ := ![
    1 / 500, 3349 / 10 ^ 10, 7739 / 10 ^ 14, 249 / (5 * 10 ^ 15), 13 / (125 * 10 ^ 15)]
private abbrev wf_ll_spk_miss_le_vR : Fin 5 → ℝ := ![
    1 / 100, 3341 / 10 ^ 7, 1109 / 10 ^ 8, 501 / (125 * 10 ^ 7), 1671 / 10 ^ 11]
private abbrev wf_ll_spk_miss_le_rR : Fin 5 → ℝ := ![
    599 / 50000, 1769 / (5 * 10 ^ 6), 587 / (5 * 10 ^ 7), 4223 / 10 ^ 10, 1749 / 10 ^ 11]
private abbrev wf_ll_spk_miss_le_fL01 : Fin 5 → ℝ := ![
    87 / (5 * 10 ^ 5), 3663 / 10 ^ 7, 4631 / (5 * 10 ^ 6), 2617 / 10 ^ 6, 79 / 10000]
private abbrev wf_ll_spk_miss_le_fL02 : Fin 5 → ℝ := ![
    327 / (5 * 10 ^ 6), 3473 / (5 * 10 ^ 7), 7949 / 10 ^ 8, 263 / (25 * 10 ^ 5), 87 / (5 * 10 ^ 5)]
private abbrev wf_ll_spk_miss_le_fL012 : Fin 5 → ℝ := ![
    5241 / 10 ^ 9, 247 / (2 * 10 ^ 7), 1561 / (5 * 10 ^ 7), 1673 / (2 * 10 ^ 7), 87 / (5 * 10 ^ 5)]
private abbrev wf_ll_spk_miss_le_fS01 : Fin 5 → ℝ := ![
    571 / 1250000, 6169 / 10 ^ 7, 1303 / 10 ^ 6, 2279 / (5 * 10 ^ 5), 1 / 50]
private abbrev wf_ll_spk_miss_le_fS02 : Fin 5 → ℝ := ![
    1001 / (25 * 10 ^ 5), 2007 / (5 * 10 ^ 6), 2023 / (5 * 10 ^ 6), 2079 / (5 * 10 ^ 6),
    571 / 1250000]
private abbrev wf_ll_spk_miss_le_fo1 : Fin 5 → ℝ := ![
    839 / (5 * 10 ^ 6), 3601 / 10 ^ 7, 2299 / (25 * 10 ^ 5), 1303 / (5 * 10 ^ 5), 3 / 400]
private abbrev wf_ll_spk_miss_le_fo2 : Fin 5 → ℝ := ![
    1481 / (25 * 10 ^ 6), 633 / 10 ^ 7, 1833 / (25 * 10 ^ 6), 9903 / 10 ^ 8, 839 / (5 * 10 ^ 6)]
private abbrev wf_ll_spk_miss_le_fl1 : Fin 5 → ℝ := ![4001 / 10 ^ 7, 4019 / 10 ^ 7, 2201 / (5 * 10 ^ 6), 1109 / 10 ^ 6, 1 / 50]
private abbrev wf_ll_spk_miss_le_fl2 : Fin 5 → ℝ := ![
    4001 / 10 ^ 7, 4001 / 10 ^ 7, 4001 / 10 ^ 7, 4001 / 10 ^ 7, 4001 / 10 ^ 7]

private theorem wf_ll_spk_miss_le_prep :
    (∀ k : Fin 5, min epLapHost.load (epLapHost.longer expNegQuad ((k.val :
    ℝ) * ((7 / 10) / 4))) ≤ wf_ll_spk_miss_le_uR k) ∧ (∀ k : Fin 5, scaledLonger 1 epWifiLink expNegQuad ((k.val :
    ℝ) * ((7 / 10) / 4)) ≤ wf_ll_spk_miss_le_vR k) ∧ (∀ k : Fin 5, abelConvAt wf_ll_spk_miss_le_uR wf_ll_spk_miss_le_vR k ≤ wf_ll_spk_miss_le_rR k) ∧ (∀ k :
    Fin 5,
    lossTwiceCramer expNegQuad epWifiOut epWifiStorm epWifiStorm epWifiBurst (max 0 (7 / 10 -
    (k.val : ℝ) * ((7 / 10) / 4))) ≤ wf_ll_spk_miss_le_fL01 k) ∧ (∀ k :
    Fin 5,
    lossTwiceCramer expNegQuad epWifiOut epWifiStorm epWifiStorm epWifiBurst (max 0 (2 *
    (7 / 10) - (k.val : ℝ) * ((7 / 10) / 4))) ≤ wf_ll_spk_miss_le_fL02 k) ∧ (∀ k :
    Fin 5, stormTwiceCramer expNegQuad epWifiStorm epWifiStorm (max 0 (7 / 10 - (k.val :
    ℝ) * ((7 / 10) / 4))) ≤ wf_ll_spk_miss_le_fS01 k) ∧ (∀ k :
    Fin 5, stormTwiceCramer expNegQuad epWifiStorm epWifiStorm (max 0 (2 * (7 / 10) - (k.val :
    ℝ) * ((7 / 10) / 4))) ≤ wf_ll_spk_miss_le_fS02 k) ∧ (∀ k : Fin 5, epTwiceCramer epWifiOut expNegQuad (max 0 (7 / 10 - (k.val :
    ℝ) * ((7 / 10) / 4))) ≤ wf_ll_spk_miss_le_fo1 k) ∧ (∀ k : Fin 5, epTwiceCramer epWifiOut expNegQuad (max 0 (2 * (7 / 10) - (k.val :
    ℝ) * ((7 / 10) / 4))) ≤ wf_ll_spk_miss_le_fo2 k) ∧ (∀ k : Fin 5, epTwiceCramer epWifiBurst expNegQuad (max 0 (7 / 10 - (k.val :
    ℝ) * ((7 / 10) / 4))) ≤ wf_ll_spk_miss_le_fl1 k) ∧ (∀ k : Fin 5, epTwiceCramer epWifiBurst expNegQuad (max 0 (2 * (7 / 10) - (k.val :
    ℝ) * ((7 / 10) / 4))) ≤ wf_ll_spk_miss_le_fl2 k) ∧ (∀ k :
    Fin 5,
    lossThreeCramer expNegQuad epWifiOut epWifiStorm epWifiStorm epWifiBurst (max 0 (7 / 10 -
    (k.val : ℝ) * ((7 / 10) / 4))) (max 0 (7 / 10 - (k.val :
    ℝ) * ((7 / 10) / 4))) (max 0 (2 * (7 / 10) - (k.val : ℝ) * ((7 / 10) / 4))) ≤ wf_ll_spk_miss_le_fL012 k) := by
  let uR : Fin 5 → ℝ := wf_ll_spk_miss_le_uR
  let vR : Fin 5 → ℝ := wf_ll_spk_miss_le_vR
  let rR : Fin 5 → ℝ := wf_ll_spk_miss_le_rR
  have huR : ∀ k : Fin 5, min epLapHost.load (epLapHost.longer expNegQuad ((k.val :
    ℝ) * ((7 / 10) / 4))) ≤ uR k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · ml0 epLapHost uR
    · ml1 epLapHost_valid epLapHost uR, 5621 / 50000, 14601 / 10 ^ 5
    · ml1 epLapHost_valid epLapHost uR, 6817 / (5 * 10 ^ 5), 22229 / 10 ^ 6
    · ml1 epLapHost_valid epLapHost uR, 5321 / (25 * 10 ^ 5), 40089 / 10 ^ 7
    · ml1 epLapHost_valid epLapHost uR, 44767 / 10 ^ 8, 91377 / 10 ^ 8
  have hvR : ∀ k : Fin 5, scaledLonger 1 epWifiLink expNegQuad ((k.val :
    ℝ) * ((7 / 10) / 4)) ≤ vR k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · sl0 epWifiLink vR
    · sl1 epWifiLink_valid epWifiLink vR, 41687 / 10 ^ 5, 49659 / 10 ^ 5
    · sl1 epWifiLink_valid epWifiLink vR, 8693 / 50000, 24663 / 10 ^ 5
    · sl1 epWifiLink_valid epWifiLink vR, 72851 / 10 ^ 6, 1533 / 12500
    · sl1 epWifiLink_valid epWifiLink vR, 7757 / 250000, 61309 / 10 ^ 6
  have hstepR : ∀ k : Fin 5, abelConvAt uR vR k ≤ rR k := by abel5 uR vR rR
  obtain ⟨hoB_0, ho2_0, hoB_1, ho2_1, hoB_2, ho2_2, hoB_3, ho2_3, hoB_4, ho2_4, hoB_5, ho2_5, hoB_6, ho2_6, hoB_7, ho2_7, hoB_8, ho2_8⟩ := wf_ll_spk_miss_le_ho_cramer
  obtain ⟨hmB_0, hm2_0, hmB_1, hm2_1, hmB_2, hm2_2, hmB_3, hm2_3, hmB_4, hm2_4, hmB_5, hm2_5, hmB_6, hm2_6, hmB_7, hm2_7, hmB_8, hm2_8⟩ := wf_ll_spk_miss_le_hm_cramer
  obtain ⟨hlB_0, hl2_0, hlB_1, hl2_1, hlB_2, hl2_2, hlB_3, hl2_3, hlB_4, hl2_4, hlB_5, hl2_5, hlB_6, hl2_6, hlB_7, hl2_7, hlB_8, hl2_8⟩ := wf_ll_spk_miss_le_hl_cramer
  mks2 hst2_0 hm2_0 hm2_0 epWifiStorm epWifiStorm, 1 / 50
  mks2 hst2_1 hm2_1 hm2_1 epWifiStorm epWifiStorm, 22789 / (5 * 10 ^ 6)
  mks2 hst2_2 hm2_2 hm2_2 epWifiStorm epWifiStorm, 3257 / (25 * 10 ^ 5)
  mks2 hst2_3 hm2_3 hm2_3 epWifiStorm epWifiStorm, 30843 / (5 * 10 ^ 7)
  mks2 hst2_4 hm2_4 hm2_4 epWifiStorm epWifiStorm, 22837 / (5 * 10 ^ 7)
  mks2 hst2_5 hm2_5 hm2_5 epWifiStorm epWifiStorm, 5197 / (125 * 10 ^ 5)
  mks2 hst2_6 hm2_6 hm2_6 epWifiStorm epWifiStorm, 20227 / (5 * 10 ^ 7)
  mks2 hst2_7 hm2_7 hm2_7 epWifiStorm epWifiStorm, 20067 / (5 * 10 ^ 7)
  mks2 hst2_8 hm2_8 hm2_8 epWifiStorm epWifiStorm, 1001 / (25 * 10 ^ 5)
  mkl2 hlt2_0 epWifiStorm_valid epWifiStorm_valid epWifiBurst_valid ho2_0 hst2_0 hl2_0 epWifiOut
    epWifiStorm epWifiStorm epWifiBurst, 79 / 10000
  mkl2 hlt2_1 epWifiStorm_valid epWifiStorm_valid epWifiBurst_valid ho2_1 hst2_1 hl2_1 epWifiOut
    epWifiStorm epWifiStorm epWifiBurst, 26167 / 10 ^ 7
  mkl2 hlt2_2 epWifiStorm_valid epWifiStorm_valid epWifiBurst_valid ho2_2 hst2_2 hl2_2 epWifiOut
    epWifiStorm epWifiStorm epWifiBurst, 46309 / (5 * 10 ^ 7)
  mkl2 hlt2_3 epWifiStorm_valid epWifiStorm_valid epWifiBurst_valid ho2_3 hst2_3 hl2_3 epWifiOut
    epWifiStorm epWifiStorm epWifiBurst, 9157 / (25 * 10 ^ 6)
  mkl2 hlt2_4 epWifiStorm_valid epWifiStorm_valid epWifiBurst_valid ho2_4 hst2_4 hl2_4 epWifiOut
    epWifiStorm epWifiStorm epWifiBurst, 17399 / 10 ^ 8
  mkl2 hlt2_5 epWifiStorm_valid epWifiStorm_valid epWifiBurst_valid ho2_5 hst2_5 hl2_5 epWifiOut
    epWifiStorm epWifiStorm epWifiBurst, 10519 / 10 ^ 8
  mkl2 hlt2_6 epWifiStorm_valid epWifiStorm_valid epWifiBurst_valid ho2_6 hst2_6 hl2_6 epWifiOut
    epWifiStorm epWifiStorm epWifiBurst, 79481 / 10 ^ 9
  mkl2 hlt2_7 epWifiStorm_valid epWifiStorm_valid epWifiBurst_valid ho2_7 hst2_7 hl2_7 epWifiOut
    epWifiStorm epWifiStorm epWifiBurst, 13891 / (2 * 10 ^ 8)
  mkl2 hlt2_8 epWifiStorm_valid epWifiStorm_valid epWifiBurst_valid ho2_8 hst2_8 hl2_8 epWifiOut
    epWifiStorm epWifiStorm epWifiBurst, 13079 / (2 * 10 ^ 8)
  let fL01 : Fin 5 → ℝ := wf_ll_spk_miss_le_fL01
  let fL02 : Fin 5 → ℝ := wf_ll_spk_miss_le_fL02
  let fL012 : Fin 5 → ℝ := wf_ll_spk_miss_le_fL012
  let fS01 : Fin 5 → ℝ := wf_ll_spk_miss_le_fS01
  let fS02 : Fin 5 → ℝ := wf_ll_spk_miss_le_fS02
  let fo1 : Fin 5 → ℝ := wf_ll_spk_miss_le_fo1
  let fo2 : Fin 5 → ℝ := wf_ll_spk_miss_le_fo2
  let fl1 : Fin 5 → ℝ := wf_ll_spk_miss_le_fl1
  let fl2 : Fin 5 → ℝ := wf_ll_spk_miss_le_fl2
  have hfL01_ge : ∀ k :
    Fin 5,
    lossTwiceCramer expNegQuad epWifiOut epWifiStorm epWifiStorm epWifiBurst (max 0 (7 / 10 -
    (k.val : ℝ) * ((7 / 10) / 4))) ≤ fL01 k := by
    lk5_all fL01 hlt2_4 hlt2_3 hlt2_2 hlt2_1 hlt2_0
  have hfL02_ge : ∀ k :
    Fin 5,
    lossTwiceCramer expNegQuad epWifiOut epWifiStorm epWifiStorm epWifiBurst (max 0 (2 *
    (7 / 10) - (k.val : ℝ) * ((7 / 10) / 4))) ≤ fL02 k := by
    lk5_all fL02 hlt2_8 hlt2_7 hlt2_6 hlt2_5 hlt2_4
  have hfS01_ge : ∀ k :
    Fin 5, stormTwiceCramer expNegQuad epWifiStorm epWifiStorm (max 0 (7 / 10 - (k.val :
    ℝ) * ((7 / 10) / 4))) ≤ fS01 k := by
    lk5_all fS01 hst2_4 hst2_3 hst2_2 hst2_1 hst2_0
  have hfS02_ge : ∀ k :
    Fin 5, stormTwiceCramer expNegQuad epWifiStorm epWifiStorm (max 0 (2 * (7 / 10) - (k.val :
    ℝ) * ((7 / 10) / 4))) ≤ fS02 k := by
    lk5_all fS02 hst2_8 hst2_7 hst2_6 hst2_5 hst2_4
  have hfo1_ge : ∀ k : Fin 5, epTwiceCramer epWifiOut expNegQuad (max 0 (7 / 10 - (k.val :
    ℝ) * ((7 / 10) / 4))) ≤ fo1 k := by
    lk5_all fo1 ho2_4 ho2_3 ho2_2 ho2_1 ho2_0
  have hfo2_ge : ∀ k : Fin 5, epTwiceCramer epWifiOut expNegQuad (max 0 (2 * (7 / 10) - (k.val :
    ℝ) * ((7 / 10) / 4))) ≤ fo2 k := by
    lk5_all fo2 ho2_8 ho2_7 ho2_6 ho2_5 ho2_4
  have hfl1_ge : ∀ k : Fin 5, epTwiceCramer epWifiBurst expNegQuad (max 0 (7 / 10 - (k.val :
    ℝ) * ((7 / 10) / 4))) ≤ fl1 k := by
    lk5_all fl1 hl2_4 hl2_3 hl2_2 hl2_1 hl2_0
  have hfl2_ge : ∀ k : Fin 5, epTwiceCramer epWifiBurst expNegQuad (max 0 (2 * (7 / 10) - (k.val :
    ℝ) * ((7 / 10) / 4))) ≤ fl2 k := by
    lk5_all fl2 hl2_8 hl2_7 hl2_6 hl2_5 hl2_4
  have hfL012_ge : ∀ k :
    Fin 5,
    lossThreeCramer expNegQuad epWifiOut epWifiStorm epWifiStorm epWifiBurst (max 0 (7 / 10 -
    (k.val : ℝ) * ((7 / 10) / 4))) (max 0 (7 / 10 - (k.val :
    ℝ) * ((7 / 10) / 4))) (max 0 (2 * (7 / 10) - (k.val : ℝ) * ((7 / 10) / 4))) ≤ fL012 k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · have h1e : max 0 (7 / 10 - ((0 : Fin 5).val : ℝ) * ((7 / 10) / 4)) = 7 / 10 := by norm_num
      have h2e : max 0 (2 * (7 / 10) - ((0 : Fin 5).val : ℝ) * ((7 / 10) / 4)) = 7 / 5 := by
        norm_num
      rw [h1e, h2e]
      mk3 ho3 epWifiOut_valid ho2_8 hoB_8 hoB_4 epWifiOut, 50783 / 10 ^ 10
      mk3 hm3 epWifiStorm_valid hm2_8 hmB_8 hmB_4 epWifiStorm, 17627 / 10 ^ 10
      mk3 hl3 epWifiBurst_valid hl2_8 hlB_8 hlB_4 epWifiBurst, 80033 / 10 ^ 10
      mks3 hs3 epWifiStorm_valid epWifiStorm_valid hst2_8 hm3 hm3 hm2_4 hm2_8 hm2_4 hm2_8
        epWifiStorm epWifiStorm, 2133 / (2 * 10 ^ 8)
      exact loss_three_le epWifiOut_valid epWifiStorm_valid epWifiStorm_valid epWifiBurst_valid
        (by norm_num) (by norm_num)
        (by norm_num) hlt2_8 ho3 hs3 hl3 ho2_4 ho2_8 ho2_4 hst2_4 hst2_8 hst2_4 hl2_4 hl2_8 hl2_4
        (by norm_num [epWifiOut, epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, fL012])
    · have h1e : max 0 (7 / 10 - ((1 : Fin 5).val : ℝ) * ((7 / 10) / 4)) = 21 / 40 := by norm_num
      have h2e : max 0 (2 * (7 / 10) - ((1 : Fin 5).val : ℝ) * ((7 / 10) / 4)) = 49 / 40 := by
        norm_num
      rw [h1e, h2e]
      mk3 ho3 epWifiOut_valid ho2_7 hoB_7 hoB_3 epWifiOut, 6011 / (5 * 10 ^ 8)
      mk3 hm3 epWifiStorm_valid hm2_7 hmB_7 hmB_3 epWifiStorm, 38297 / 10 ^ 10
      mk3 hl3 epWifiBurst_valid hl2_7 hlB_7 hlB_3 epWifiBurst, 80741 / 10 ^ 10
      mks3 hs3 epWifiStorm_valid epWifiStorm_valid hst2_7 hm3 hm3 hm2_3 hm2_7 hm2_3 hm2_7
        epWifiStorm epWifiStorm, 1801 / 10 ^ 8
      exact loss_three_le epWifiOut_valid epWifiStorm_valid epWifiStorm_valid epWifiBurst_valid
        (by norm_num) (by norm_num)
        (by norm_num) hlt2_7 ho3 hs3 hl3 ho2_3 ho2_7 ho2_3 hst2_3 hst2_7 hst2_3 hl2_3 hl2_7 hl2_3
        (by norm_num [epWifiOut, epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, fL012])
    · have h1e : max 0 (7 / 10 - ((2 : Fin 5).val : ℝ) * ((7 / 10) / 4)) = 7 / 20 := by norm_num
      have h2e : max 0 (2 * (7 / 10) - ((2 : Fin 5).val : ℝ) * ((7 / 10) / 4)) = 21 / 20 := by
        norm_num
      rw [h1e, h2e]
      mk3 ho3 epWifiOut_valid ho2_6 hoB_6 hoB_2 epWifiOut, 15221 / (5 * 10 ^ 8)
      mk3 hm3 epWifiStorm_valid hm2_6 hmB_6 hmB_2 epWifiStorm, 12289 / 10 ^ 9
      mk3 hl3 epWifiBurst_valid hl2_6 hlB_6 hlB_2 epWifiBurst, 48027 / (5 * 10 ^ 9)
      mks3 hs3 epWifiStorm_valid epWifiStorm_valid hst2_6 hm3 hm3 hm2_2 hm2_6 hm2_2 hm2_6
        epWifiStorm epWifiStorm, 48679 / 10 ^ 9
      exact loss_three_le epWifiOut_valid epWifiStorm_valid epWifiStorm_valid epWifiBurst_valid
        (by norm_num) (by norm_num)
        (by norm_num) hlt2_6 ho3 hs3 hl3 ho2_2 ho2_6 ho2_2 hst2_2 hst2_6 hst2_2 hl2_2 hl2_6 hl2_2
        (by norm_num [epWifiOut, epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, fL012])
    · have h1e : max 0 (7 / 10 - ((3 : Fin 5).val : ℝ) * ((7 / 10) / 4)) = 7 / 40 := by norm_num
      have h2e : max 0 (2 * (7 / 10) - ((3 : Fin 5).val : ℝ) * ((7 / 10) / 4)) = 7 / 8 := by
        norm_num
      rw [h1e, h2e]
      mk3 ho3 epWifiOut_valid ho2_5 hoB_5 hoB_1 epWifiOut, 16287 / (2 * 10 ^ 8)
      mk3 hm3 epWifiStorm_valid hm2_5 hmB_5 hmB_1 epWifiStorm, 1009 / (2 * 10 ^ 7)
      mk3 hl3 epWifiBurst_valid hl2_5 hlB_5 hlB_1 epWifiBurst, 36359 / 10 ^ 9
      mks3 hs3 epWifiStorm_valid epWifiStorm_valid hst2_5 hm3 hm3 hm2_1 hm2_5 hm2_1 hm2_5
        epWifiStorm epWifiStorm, 9511 / (5 * 10 ^ 7)
      exact loss_three_le epWifiOut_valid epWifiStorm_valid epWifiStorm_valid epWifiBurst_valid
        (by norm_num) (by norm_num)
        (by norm_num) hlt2_5 ho3 hs3 hl3 ho2_1 ho2_5 ho2_1 hst2_1 hst2_5 hst2_1 hl2_1 hl2_5 hl2_1
        (by norm_num [epWifiOut, epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, fL012])
    · have h1e : max 0 (7 / 10 - ((4 : Fin 5).val : ℝ) * ((7 / 10) / 4)) = 0 := by norm_num
      have h2e : max 0 (2 * (7 / 10) - ((4 : Fin 5).val : ℝ) * ((7 / 10) / 4)) = 7 / 10 := by
        norm_num
      rw [h1e, h2e]
      mk3 ho3 epWifiOut_valid ho2_4 hoB_4 hoB_0 epWifiOut, 839 / (5 * 10 ^ 6)
      mk3 hm3 epWifiStorm_valid hm2_4 hmB_4 hmB_0 epWifiStorm, 12837 / 10 ^ 8
      mk3 hl3 epWifiBurst_valid hl2_4 hlB_4 hlB_0 epWifiBurst, 40009 / 10 ^ 8
      mks3 hs3 epWifiStorm_valid epWifiStorm_valid hst2_4 hm3 hm3 hm2_0 hm2_4 hm2_0 hm2_4
        epWifiStorm epWifiStorm, 22837 / (5 * 10 ^ 7)
      exact loss_three_le epWifiOut_valid epWifiStorm_valid epWifiStorm_valid epWifiBurst_valid
        (by norm_num) (by norm_num)
        (by norm_num) hlt2_4 ho3 hs3 hl3 ho2_0 ho2_4 ho2_0 hst2_0 hst2_4 hst2_0 hl2_0 hl2_4 hl2_0
        (by norm_num [epWifiOut, epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, fL012])
  exact ⟨huR, hvR, hstepR, hfL01_ge, hfL02_ge, hfS01_ge, hfS02_ge, hfo1_ge, hfo2_ge, hfl1_ge, hfl2_ge, hfL012_ge⟩

private theorem wf_ll_spk_miss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {r : RegimeLayout} {s : Fin 2} {D : Ω → Draw (Fin 3) 2}
    (hD : Prior r.told (mkRegimeMember r) P D)
    (ep : DelayEpisodeSpecs r.told (mkRegimeMember r) 0 (r.told.host s))
    (spec : TwoPhaseLinkEpisodes r.told (mkRegimeMember r) 0 (r.told.host s))
    (jr : JitterExpRates r.told (mkRegimeMember r) 0 (r.told.host s))
    (hht : ep.hostTx = epLapHost) (hlp : ep.linkPause = epWifiLink)
    (hms : ep.mediumStorm = epWifiStorm) (hcs : ep.channelStorm = epWifiStorm)
    (hhr : ep.hostRx = epRtHost)
    (ho_eq : spec.outage = epWifiOut) (hm_eq : spec.medium = epWifiStorm)
    (hc_eq : spec.channel = epWifiStorm) (hb_eq : spec.burst = epWifiBurst)
    (htx : jr.txRate = 1000) (hown : jr.ownRate = 500) (hpkt : jr.pktRate = 500)
    (hrx : 1000 ≤ jr.rxRate) (hloss : (r.link 0 (r.told.host s)).loss = 1 / 100)
    (hrtt : (mkRegimeMember r).roundTrip 0 (r.told.host s) = 1 / 125)
    (hsc : (mkRegimeMember r).stormCoupling 0 (r.told.host s) = 1)
    (hcc : (mkRegimeMember r).channelCoupling 0 (r.told.host s) = 1)
    (hsf : (mkRegimeMember r).stormJitterFactor 0 (r.told.host s) = 1)
    (hcf : (mkRegimeMember r).channelJitterFactor 0 (r.told.host s) = 1)
    {ι : Type*} {st : ι → Time} {sq : ι → ℕ} {sym : Fin (4 + 2) → ι}
    {ℓ : Fin (4 + 2)} {att : ℕ → ι} {tCap : Time} {missed : Set Ω}
    (hsch :
      EvalLinkSchedule r s (piecewiseGrid5 ⟨85,
      by decide⟩) 3 (7 / 10) st sq sym ℓ att tCap D missed) :
    P missed ≤ ENNReal.ofReal (209 / (125 * 10 ^ 5)) := by
  have hov : evalSpeakerOverhead r s ≤ 205 / 9600 := evalSpeakerOverhead_le r s
  let uR := wf_ll_spk_miss_le_uR
  let vR := wf_ll_spk_miss_le_vR
  let rR := wf_ll_spk_miss_le_rR
  let fL01 := wf_ll_spk_miss_le_fL01
  let fL02 := wf_ll_spk_miss_le_fL02
  let fL012 := wf_ll_spk_miss_le_fL012
  let fS01 := wf_ll_spk_miss_le_fS01
  let fS02 := wf_ll_spk_miss_le_fS02
  let fo1 := wf_ll_spk_miss_le_fo1
  let fo2 := wf_ll_spk_miss_le_fo2
  let fl1 := wf_ll_spk_miss_le_fl1
  let fl2 := wf_ll_spk_miss_le_fl2
  obtain ⟨huR, hvR, hstepR, hfL01_ge, hfL02_ge, hfS01_ge, hfS02_ge, hfo1_ge, hfo2_ge, hfl1_ge, hfl2_ge, hfL012_ge⟩ := wf_ll_spk_miss_le_prep
  exact
    evalK3_full_miss_le hD (ep) (spec) hsch (Dnet := 635 / 384)
      (by have hL : piecewiseGrid5 ⟨85, by decide⟩ = 67 / 40 := by norm_num [piecewiseGrid5]
          rw [hL]; linarith only [hov]) (by norm_num)
      (hDsym := (fun j' => wf_ll_s1_dsym hD ep jr hht hlp hms hcs hhr htx hown hpkt hrx hrtt hsc hcc hsf hcf
        _ _))
      (hD0 := (wf_ll_s1_d0 hD ep jr hht hlp hms hcs hhr htx hown hpkt hrx hrtt hsc hcc hsf hcf _ _))
      (hD1 := (wf_ll_s1_d1 hD ep jr hht hlp hms hcs hhr htx hown hpkt hrx hrtt hsc hcc hsf hcf _ _))
      (hD2 := (wf_ll_s1_d2 hD ep jr hht hlp hms hcs hhr htx hown hpkt hrx hrtt hsc hcc hsf hcf _ _))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (uR := uR) (vR := vR) (rR := rR) (fL01 := fL01) (fL02 := fL02) (fL012 := fL012)
      (fS01 := fS01) (fS02 := fS02) (fo1 := fo1) (fo2 := fo2) (fl1 := fl1) (fl2 := fl2)
      (by fin5_p uR) (by fin5_p vR) (by fin5_p vR) (by fin5_a vR) (by fin5_p rR)
      (by simpa [hht, hlp] using huR) (by simpa [hht, hlp] using hvR) hstepR
      (by norm_num [fL01]) (by fin5_m fL01) (by norm_num [fL01, ho_eq, hm_eq, hc_eq, hb_eq,
        epWifiOut, epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, lossOnceBound]) (by simpa [ho_eq, hm_eq, hc_eq,
        hb_eq] using hfL01_ge)
      (by norm_num [fL02]) (by fin5_m fL02) (by norm_num [fL02, ho_eq, hm_eq, hc_eq, hb_eq,
        epWifiOut, epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, lossOnceBound]) (by simpa [ho_eq, hm_eq, hc_eq,
        hb_eq] using hfL02_ge)
      (by norm_num [fL012]) (by fin5_m fL012) (by norm_num [fL012, ho_eq, hm_eq, hc_eq, hb_eq,
        epWifiOut, epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, lossOnceBound]) (by simpa [ho_eq, hm_eq, hc_eq,
        hb_eq] using hfL012_ge)
      (by norm_num [fS01]) (by fin5_m fS01) (by norm_num [fS01, ho_eq, hm_eq, hc_eq, hb_eq,
        epWifiOut, epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, lossOnceBound]) (by simpa [ho_eq, hm_eq, hc_eq,
        hb_eq] using hfS01_ge)
      (by norm_num [fS02]) (by fin5_m fS02) (by norm_num [fS02, ho_eq, hm_eq, hc_eq, hb_eq,
        epWifiOut, epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, lossOnceBound]) (by simpa [ho_eq, hm_eq, hc_eq,
        hb_eq] using hfS02_ge)
      (by norm_num [fo1]) (by fin5_m fo1) (by norm_num [fo1, ho_eq, hm_eq, hc_eq, hb_eq, epWifiOut,
        epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [ho_eq, hm_eq, hc_eq, hb_eq] using hfo1_ge)
      (by norm_num [fo2]) (by fin5_m fo2) (by norm_num [fo2, ho_eq, hm_eq, hc_eq, hb_eq, epWifiOut,
        epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [ho_eq, hm_eq, hc_eq, hb_eq] using hfo2_ge)
      (by norm_num [fl1]) (by fin5_m fl1) (by norm_num [fl1, ho_eq, hm_eq, hc_eq, hb_eq, epWifiOut,
        epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [ho_eq, hm_eq, hc_eq, hb_eq] using hfl1_ge)
      (by norm_num [fl2]) (by fin5_m fl2) (by norm_num [fl2, ho_eq, hm_eq, hc_eq, hb_eq, epWifiOut,
        epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [ho_eq, hm_eq, hc_eq, hb_eq] using hfl2_ge)
      (pL01 := 883 / (5 * 10 ^ 6)) (pL02 := 3273 / (5 * 10 ^ 7)) (pL012 := 5427 / 10 ^ 9)
      (pS01 := 4591 / 10 ^ 7) (pS02 := 801 / (2 * 10 ^ 6))
      (pL01D2 := 2473 / 10 ^ 9) (pL02D1 := 2197 / (5 * 10 ^ 11)) (pL12D0 := 2177 / (5 * 10 ^ 12))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      (abelRelBound_fin5_le (by norm_num [rR, fL01, ho_eq, hm_eq, hc_eq, hb_eq, epWifiOut,
        epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]))
      (abelRelBound_fin5_le (by norm_num [rR, fL02, ho_eq, hm_eq, hc_eq, hb_eq, epWifiOut,
        epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]))
      (abelRelBound_fin5_le (by norm_num [rR, fL012, ho_eq, hm_eq, hc_eq, hb_eq, epWifiOut,
        epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]))
      (abelRelBound_fin5_le (by norm_num [rR, fS01, ho_eq, hm_eq, hc_eq, hb_eq, epWifiOut,
        epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]))
      (abelRelBound_fin5_le (by norm_num [rR, fS02, ho_eq, hm_eq, hc_eq, hb_eq, epWifiOut,
        epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]))
      (by
        have h1 := abelRelBound_fin5_le (pE := 193 / 62500) (r := rR) (f := fo1) (fTop :=
          epWifiOut.load) (q :=
          13319 / 10 ^ 10) (by norm_num [rR, fo1, epWifiOut, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        have h2 := abelRelBound_fin5_le (pE := min (193 / 62500) (4591 / 10 ^ 7)) (r := rR) (f :=
          fl1) (fTop := epWifiBurst.load) (q :=
          2139 / 10 ^ 10) (by norm_num [rR, fl1, epWifiBurst, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        rw [ho_eq, hm_eq, hc_eq, hb_eq]; norm_num [epWifiOut, epWifiStorm, epWifiStorm,
          epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
          lossOnceBound] at h1 h2 ⊢; linarith)
      (by
        have h1 := abelRelBound_fin5_le (pE := 609 / (125 * 10 ^ 6)) (r := rR) (f := fo2) (fTop :=
          epWifiOut.load) (q :=
          7997 / (125 * 10 ^ 11)) (by norm_num [rR, fo2, epWifiOut, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        have h2 := abelRelBound_fin5_le (pE :=
          min (609 / (125 * 10 ^ 6)) (801 / (2 * 10 ^ 6))) (r := rR) (f := fl2) (fTop :=
          epWifiBurst.load) (q :=
          22921 / 10 ^ 13) (by norm_num [rR, fl2, epWifiBurst, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        rw [ho_eq, hm_eq, hc_eq, hb_eq]; norm_num [epWifiOut, epWifiStorm, epWifiStorm,
          epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
          lossOnceBound] at h1 h2 ⊢; linarith)
      (by
        have h1 := abelRelBound_fin5_le (pE := 783 / (5 * 10 ^ 10)) (r := rR) (f := fo1) (fTop :=
          epWifiOut.load) (q :=
          2349 / (2 * 10 ^ 13)) (by norm_num [rR, fo1, epWifiOut, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        have h2 := abelRelBound_fin5_le (pE := min (783 / (5 * 10 ^ 10)) (4591 / 10 ^ 7)) (r :=
          rR) (f := fl1) (fTop := epWifiBurst.load) (q :=
          783 / (25 * 10 ^ 11)) (by norm_num [rR, fl1, epWifiBurst, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        rw [ho_eq, hm_eq, hc_eq, hb_eq]; norm_num [epWifiOut, epWifiStorm, epWifiStorm,
          epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
          lossOnceBound] at h1 h2 ⊢; linarith)
      (by rw [hloss, ho_eq, hm_eq, hc_eq, hb_eq]; norm_num [fecArqK3MissBound, epWifiOut,
        epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound])

/-- Certified `(4 + 2, 4)` MDS-FEC + `K = 3` ARQ per-speaker miss bounds for `wifi`
under `lowLatencyWeights` at `piecewiseGrid5 ⟨85, _⟩ = 67 / 40` (`δ = 7 / 10`). -/
theorem wifi_lowLatency_evalMiss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior wifi.told (mkRegimeMember wifi) P D)
    {ι₀ ι₁ : Type*} {st₀ : ι₀ → Time} {sq₀ : ι₀ → ℕ} {sym₀ : Fin (4 + 2) → ι₀}
    {ℓ₀ : Fin (4 + 2)} {att₀ : ℕ → ι₀} {tCap₀ : Time} {m₀ : Set Ω}
    {st₁ : ι₁ → Time} {sq₁ : ι₁ → ℕ} {sym₁ : Fin (4 + 2) → ι₁}
    {ℓ₁ : Fin (4 + 2)} {att₁ : ℕ → ι₁} {tCap₁ : Time} {m₁ : Set Ω}
    (hsch₀ :
      EvalLinkSchedule wifi 0 (piecewiseGrid5 ⟨85,
      by decide⟩) 3 (7 / 10) st₀ sq₀ sym₀ ℓ₀ att₀ tCap₀ D m₀)
    (hsch₁ :
      EvalLinkSchedule wifi 1 (piecewiseGrid5 ⟨85,
      by decide⟩) 3 (7 / 10) st₁ sq₁ sym₁ ℓ₁ att₁ tCap₁ D m₁) :
    P m₀ ≤ ENNReal.ofReal (209 / (125 * 10 ^ 5)) ∧ P m₁ ≤ ENNReal.ofReal (209 / (125 * 10 ^ 5)) :=
  ⟨wf_ll_spk_miss_le hD (wifi_delaySpecs 0) (wifi_linkEpisodes 0)
    (wifi_jitterRates 0) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by norm_num [wifi_jitterRates]) rfl rfl (by norm_num [mkRegimeMember, wifi, RegimeLayout.told,
    mkRegimeTold, offDiagonal]) (by norm_num [mkRegimeMember, wifi, RegimeLayout.told,
    mkRegimeTold, offDiagonal]) (by norm_num [mkRegimeMember, wifi, RegimeLayout.told,
    mkRegimeTold, offDiagonal]) (by norm_num [mkRegimeMember, wifi, RegimeLayout.told,
    mkRegimeTold, offDiagonal]) hsch₀,
   wf_ll_spk_miss_le hD (wifi_delaySpecs 1) (wifi_linkEpisodes 1)
     (wifi_jitterRates 1) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
     (by norm_num [wifi_jitterRates]) rfl rfl (by norm_num [mkRegimeMember, wifi,
     RegimeLayout.told, mkRegimeTold, offDiagonal]) (by norm_num [mkRegimeMember, wifi,
     RegimeLayout.told, mkRegimeTold, offDiagonal]) (by norm_num [mkRegimeMember, wifi,
     RegimeLayout.told, mkRegimeTold, offDiagonal]) (by norm_num [mkRegimeMember, wifi,
     RegimeLayout.told, mkRegimeTold, offDiagonal]) hsch₁⟩

/-- Certified `coupledObj` upper bound for `wifi` under `lowLatencyWeights` on `piecewiseGrid5`
at `j = 85` (`L = 67 / 40`, `J ≤ 13292 / 5`), for constant-level and `coupledGridOpt`. -/
theorem wifi_lowLatency_evalCoupledObj_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Dw : Ω → Draw (Fin 3) 2} (hD : Prior wifi.told (mkRegimeMember wifi) P Dw)
    {ι₀ ι₁ : Type*} {st₀ : ι₀ → Time} {sq₀ : ι₀ → ℕ} {sym₀ : Fin (4 + 2) → ι₀}
    {ℓ₀ : Fin (4 + 2)} {att₀ : ℕ → ι₀} {tCap₀ : Time} {m₀ : Set Ω}
    {st₁ : ι₁ → Time} {sq₁ : ι₁ → ℕ} {sym₁ : Fin (4 + 2) → ι₁}
    {ℓ₁ : Fin (4 + 2)} {att₁ : ℕ → ι₁} {tCap₁ : Time} {m₁ : Set Ω}
    (hsch₀ :
      EvalLinkSchedule wifi 0 (piecewiseGrid5 ⟨85,
      by decide⟩) 3 (7 / 10) st₀ sq₀ sym₀ ℓ₀ att₀ tCap₀ Dw m₀)
    (hsch₁ :
      EvalLinkSchedule wifi 1 (piecewiseGrid5 ⟨85,
      by decide⟩) 3 (7 / 10) st₁ sq₁ sym₁ ℓ₁ att₁ tCap₁ Dw m₁)
    {D : Fin 2 → ℝ → ℝ}
    (hD₀ : D 0 (piecewiseGrid5 ⟨85,
      by decide⟩) ≤ evalMissWeight wifi lowLatencyWeights * (P m₀).toReal)
    (hD₁ : D 1 (piecewiseGrid5 ⟨85,
      by decide⟩) ≤ evalMissWeight wifi lowLatencyWeights * (P m₁).toReal) :
    coupledObj 2 lowLatencyWeights (1 / 20) D (fun _ => piecewiseGrid5 ⟨85, by decide⟩) ≤ 13292 / 5
    ∧ coupledObj 2 lowLatencyWeights (1 / 20) D (coupledGridOpt lowLatencyWeights
      (1 / 20) piecewiseGrid5 D) ≤ 13292 / 5 := by
  have _ := hD.prob
  obtain ⟨hm₀, hm₁⟩ := wifi_lowLatency_evalMiss_le hD hsch₀ hsch₁
  exact evalCoupledObj_of_miss_le wifi lowLatencyWeights ⟨85,
    by decide⟩ (by norm_num) (by norm_num) hm₀ hm₁ hD₀ hD₁
    (by rw [evalMissWeight_lowLatency]; norm_num [Optimal.V2.levelPenalty, lowLatencyWeights,
    piecewiseGrid5])

/-- Certified `(4 + 2, 4)` MDS-FEC + `K = 3` ARQ per-speaker miss bounds for `hybridWiredWifi`
under `lowLatencyWeights` at `piecewiseGrid5 ⟨85, _⟩ = 67 / 40` (`δ = 7 / 10`). -/
theorem hybridWiredWifi_lowLatency_evalMiss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior hybridWiredWifi.told (mkRegimeMember hybridWiredWifi) P D)
    {ι₀ ι₁ : Type*} {st₀ : ι₀ → Time} {sq₀ : ι₀ → ℕ} {sym₀ : Fin (4 + 2) → ι₀}
    {ℓ₀ : Fin (4 + 2)} {att₀ : ℕ → ι₀} {tCap₀ : Time} {m₀ : Set Ω}
    {st₁ : ι₁ → Time} {sq₁ : ι₁ → ℕ} {sym₁ : Fin (4 + 2) → ι₁}
    {ℓ₁ : Fin (4 + 2)} {att₁ : ℕ → ι₁} {tCap₁ : Time} {m₁ : Set Ω}
    (hsch₀ :
      EvalLinkSchedule hybridWiredWifi 0 (piecewiseGrid5 ⟨85,
      by decide⟩) 3 (7 / 10) st₀ sq₀ sym₀ ℓ₀ att₀ tCap₀ D m₀)
    (hsch₁ :
      EvalLinkSchedule hybridWiredWifi 1 (piecewiseGrid5 ⟨85,
      by decide⟩) 3 (7 / 10) st₁ sq₁ sym₁ ℓ₁ att₁ tCap₁ D m₁) :
    P m₀ ≤ ENNReal.ofReal (209 / (125 * 10 ^ 5)) ∧ P m₁ ≤ ENNReal.ofReal (209 / (125 * 10 ^ 5)) :=
  ⟨wf_ll_spk_miss_le hD (hybrid_delaySpecs 0) (hybrid_linkEpisodes 0)
    (hybrid_jitterRates 0) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by norm_num [hybrid_jitterRates]) rfl rfl (by norm_num [mkRegimeMember, hybridWiredWifi,
    RegimeLayout.told, mkRegimeTold, fromHost]) (by norm_num [mkRegimeMember, hybridWiredWifi,
    RegimeLayout.told, mkRegimeTold, incidentTo]) (by norm_num [mkRegimeMember, hybridWiredWifi,
    RegimeLayout.told, mkRegimeTold, fromHost]) (by norm_num [mkRegimeMember, hybridWiredWifi,
    RegimeLayout.told, mkRegimeTold, incidentTo]) hsch₀,
   wf_ll_spk_miss_le hD (hybrid_delaySpecs 1) (hybrid_linkEpisodes 1)
     (hybrid_jitterRates 1) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
     (by norm_num [hybrid_jitterRates]) rfl rfl (by norm_num [mkRegimeMember, hybridWiredWifi,
     RegimeLayout.told, mkRegimeTold, fromHost]) (by norm_num [mkRegimeMember, hybridWiredWifi,
     RegimeLayout.told, mkRegimeTold, incidentTo]) (by norm_num [mkRegimeMember, hybridWiredWifi,
     RegimeLayout.told, mkRegimeTold, fromHost]) (by norm_num [mkRegimeMember, hybridWiredWifi,
     RegimeLayout.told, mkRegimeTold, incidentTo]) hsch₁⟩

/-- Certified `coupledObj` upper bound for `hybridWiredWifi` under `lowLatencyWeights` on
  `piecewiseGrid5`
at `j = 85` (`L = 67 / 40`, `J ≤ 13292 / 5`), for constant-level and `coupledGridOpt`. -/
theorem hybridWiredWifi_lowLatency_evalCoupledObj_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Dw : Ω → Draw (Fin 3) 2} (hD :
      Prior hybridWiredWifi.told (mkRegimeMember hybridWiredWifi) P Dw)
    {ι₀ ι₁ : Type*} {st₀ : ι₀ → Time} {sq₀ : ι₀ → ℕ} {sym₀ : Fin (4 + 2) → ι₀}
    {ℓ₀ : Fin (4 + 2)} {att₀ : ℕ → ι₀} {tCap₀ : Time} {m₀ : Set Ω}
    {st₁ : ι₁ → Time} {sq₁ : ι₁ → ℕ} {sym₁ : Fin (4 + 2) → ι₁}
    {ℓ₁ : Fin (4 + 2)} {att₁ : ℕ → ι₁} {tCap₁ : Time} {m₁ : Set Ω}
    (hsch₀ :
      EvalLinkSchedule hybridWiredWifi 0 (piecewiseGrid5 ⟨85,
      by decide⟩) 3 (7 / 10) st₀ sq₀ sym₀ ℓ₀ att₀ tCap₀ Dw m₀)
    (hsch₁ :
      EvalLinkSchedule hybridWiredWifi 1 (piecewiseGrid5 ⟨85,
      by decide⟩) 3 (7 / 10) st₁ sq₁ sym₁ ℓ₁ att₁ tCap₁ Dw m₁)
    {D : Fin 2 → ℝ → ℝ}
    (hD₀ : D 0 (piecewiseGrid5 ⟨85,
      by decide⟩) ≤ evalMissWeight hybridWiredWifi lowLatencyWeights * (P m₀).toReal)
    (hD₁ : D 1 (piecewiseGrid5 ⟨85,
      by decide⟩) ≤ evalMissWeight hybridWiredWifi lowLatencyWeights * (P m₁).toReal) :
    coupledObj 2 lowLatencyWeights (1 / 20) D (fun _ => piecewiseGrid5 ⟨85, by decide⟩) ≤ 13292 / 5
    ∧ coupledObj 2 lowLatencyWeights (1 / 20) D (coupledGridOpt lowLatencyWeights
      (1 / 20) piecewiseGrid5 D) ≤ 13292 / 5 := by
  have _ := hD.prob
  obtain ⟨hm₀, hm₁⟩ := hybridWiredWifi_lowLatency_evalMiss_le hD hsch₀ hsch₁
  exact evalCoupledObj_of_miss_le hybridWiredWifi lowLatencyWeights ⟨85,
    by decide⟩ (by norm_num) (by norm_num) hm₀ hm₁ hD₀ hD₁
    (by rw [evalMissWeight_lowLatency]; norm_num [Optimal.V2.levelPenalty, lowLatencyWeights,
    piecewiseGrid5])

private def wf_ls_s1_dsym_u₁ : Fin 7 → ℝ := ![
    1 / 500, 2489 / 10 ^ 8, 3093 / 10 ^ 10, 4143 / 10 ^ 12, 6689 / 10 ^ 14, 57 / (4 * 10 ^ 13),
    2069 / (5 * 10 ^ 16)]

private def wf_ls_s1_dsym_v₂ : Fin 7 → ℝ := ![
    1 / 100, 1839 / 10 ^ 6, 3237 / 10 ^ 7, 5763 / 10 ^ 8, 521 / (5 * 10 ^ 7), 963 / (5 * 10 ^ 8),
    229 / (625 * 10 ^ 6)]

private def wf_ls_s1_dsym_u₂ : Fin 7 → ℝ := ![
    599 / 50000, 47 / 25000, 3273 / 10 ^ 7, 5821 / 10 ^ 8, 1053 / 10 ^ 8, 389 / (2 * 10 ^ 8),
    1849 / (5 * 10 ^ 9)]

private def wf_ls_s1_dsym_v₃ : Fin 7 → ℝ := ![
    1 / 100, 879 / (2 * 10 ^ 5), 1839 / 10 ^ 6, 963 / 1250000, 3237 / 10 ^ 7, 341 / (25 * 10 ^ 5),
    5763 / 10 ^ 8]

private def wf_ls_s1_dsym_u₃ : Fin 7 → ℝ := ![
    2187 / 10 ^ 5, 1581 / 250000, 441 / (2 * 10 ^ 5), 339 / (4 * 10 ^ 5), 3427 / 10 ^ 7,
    71 / (5 * 10 ^ 5), 2977 / (5 * 10 ^ 7)]

private def wf_ls_s1_dsym_u₄ : Fin 7 → ℝ := ![
    1583 / 50000, 539 / 50000, 2057 / (5 * 10 ^ 5), 831 / (5 * 10 ^ 5), 6899 / 10 ^ 7,
    363 / 1250000, 1231 / 10 ^ 7]

private def wf_ls_s1_dsym_v₅ : Fin 7 → ℝ := ![
    1 / 120000, 683 / (25 * 10 ^ 20), 531 / (5 * 10 ^ 28), 243 / 10 ^ 33, 211 / (2 * 10 ^ 36),
    489 / (2 * 10 ^ 39), 1669 / 10 ^ 42]

private theorem wf_ls_s1_dsym_hu₁ : ∀ k : Fin 7,
    min epLapHost.load (epLapHost.longer expNegQuad ((k.val : ℝ) * (86467 / 979200)))
      ≤ wf_ls_s1_dsym_u₁ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ml0 epLapHost wf_ls_s1_dsym_u₁
  · ml1 epLapHost_valid epLapHost wf_ls_s1_dsym_u₁, 16581 / 50000, 18929 / 50000
  · ml1 epLapHost_valid epLapHost wf_ls_s1_dsym_u₁, 11019 / 10 ^ 5, 7173 / 50000
  · ml1 epLapHost_valid epLapHost wf_ls_s1_dsym_u₁, 7443 / (2 * 10 ^ 5), 27407 / (5 * 10 ^ 5)
  · ml1 epLapHost_valid epLapHost wf_ls_s1_dsym_u₁, 13141 / 10 ^ 6, 43 / 2000
  · ml1 epLapHost_valid epLapHost wf_ls_s1_dsym_u₁, 49681 / 10 ^ 7, 88249 / 10 ^ 7
  · ml1 epLapHost_valid epLapHost wf_ls_s1_dsym_u₁, 2031 / 10 ^ 6, 38367 / 10 ^ 7

private theorem wf_ls_s1_dsym_hv₂ : ∀ k : Fin 7,
    scaledLonger 1 epWifiLink expNegQuad ((k.val : ℝ) * (86467 / 979200))
      ≤ wf_ls_s1_dsym_v₂ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epWifiLink wf_ls_s1_dsym_v₂
  · sl1 epWifiLink_valid epWifiLink wf_ls_s1_dsym_v₂, 32153 / 50000, 70243 / 10 ^ 5
  · sl1 epWifiLink_valid epWifiLink wf_ls_s1_dsym_v₂, 41353 / 10 ^ 5, 49341 / 10 ^ 5
  · sl1 epWifiLink_valid epWifiLink wf_ls_s1_dsym_v₂, 5319 / 20000, 34659 / 10 ^ 5
  · sl1 epWifiLink_valid epWifiLink wf_ls_s1_dsym_v₂, 17109 / 10 ^ 5, 6087 / 25000
  · sl1 epWifiLink_valid epWifiLink wf_ls_s1_dsym_v₂, 11019 / 10 ^ 5, 17109 / 10 ^ 5
  · sl1 epWifiLink_valid epWifiLink wf_ls_s1_dsym_v₂, 71137 / 10 ^ 6, 12031 / 10 ^ 5

private theorem wf_ls_s1_dsym_hv₃ : ∀ k : Fin 7,
    scaledLonger 1 epWifiStorm expNegQuad ((k.val : ℝ) * (86467 / 979200))
      ≤ wf_ls_s1_dsym_v₃ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epWifiStorm wf_ls_s1_dsym_v₃
  · sl1 epWifiStorm_valid epWifiStorm wf_ls_s1_dsym_v₃, 80191 / 10 ^ 5, 83811 / 10 ^ 5
  · sl1 epWifiStorm_valid epWifiStorm wf_ls_s1_dsym_v₃, 32153 / 50000, 70243 / 10 ^ 5
  · sl1 epWifiStorm_valid epWifiStorm wf_ls_s1_dsym_v₃, 3223 / 6250, 58871 / 10 ^ 5
  · sl1 epWifiStorm_valid epWifiStorm wf_ls_s1_dsym_v₃, 41353 / 10 ^ 5, 49341 / 10 ^ 5
  · sl1 epWifiStorm_valid epWifiStorm wf_ls_s1_dsym_v₃, 16581 / 50000, 41353 / 10 ^ 5
  · sl1 epWifiStorm_valid epWifiStorm wf_ls_s1_dsym_v₃, 5319 / 20000, 34659 / 10 ^ 5

private theorem wf_ls_s1_dsym_hv₅ : ∀ k : Fin 7,
    scaledLonger 1 epRtHost expNegQuad ((k.val : ℝ) * (86467 / 979200))
      ≤ wf_ls_s1_dsym_v₅ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epRtHost wf_ls_s1_dsym_v₅
  · sl1 epRtHost_valid epRtHost wf_ls_s1_dsym_v₅, 42491 / 10 ^ 8, 2903 / (2 * 10 ^ 6)
  · sl1 epRtHost_valid epRtHost wf_ls_s1_dsym_v₅, 59549 / 10 ^ 10, 993 / (4 * 10 ^ 7)
  · sl1 epRtHost_valid epRtHost wf_ls_s1_dsym_v₅, 41163 / 10 ^ 11, 9047 / (5 * 10 ^ 9)
  · sl1 epRtHost_valid epRtHost wf_ls_s1_dsym_v₅, 59391 / 10 ^ 12, 6681 / (25 * 10 ^ 9)
  · sl1 epRtHost_valid epRtHost wf_ls_s1_dsym_v₅, 13029 / 10 ^ 12, 59391 / 10 ^ 12
  · sl1 epRtHost_valid epRtHost wf_ls_s1_dsym_v₅, 18721 / (5 * 10 ^ 12), 1721 / 10 ^ 11

private theorem wf_ls_s1_dsym {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {r : RegimeLayout} {s : Fin 2} {D : Ω → Draw (Fin 3) 2}
    (hD : Prior r.told (mkRegimeMember r) P D)
    (ep : DelayEpisodeSpecs r.told (mkRegimeMember r) 0 (r.told.host s))
    (jr : JitterExpRates r.told (mkRegimeMember r) 0 (r.told.host s))
    (hht : ep.hostTx = epLapHost) (hlp : ep.linkPause = epWifiLink)
    (hms : ep.mediumStorm = epWifiStorm) (hcs : ep.channelStorm = epWifiStorm)
    (hhr : ep.hostRx = epRtHost)
    (htx : jr.txRate = 1000) (hown : jr.ownRate = 500) (hpkt : jr.pktRate = 500)
    (hrx : 1000 ≤ jr.rxRate)
    (hrtt : (mkRegimeMember r).roundTrip 0 (r.told.host s) = 1 / 125)
    (hsc : (mkRegimeMember r).stormCoupling 0 (r.told.host s) = 1)
    (hcc : (mkRegimeMember r).channelCoupling 0 (r.told.host s) = 1)
    (hsf : (mkRegimeMember r).stormJitterFactor 0 (r.told.host s) = 1)
    (hcf : (mkRegimeMember r).channelJitterFactor 0 (r.told.host s) = 1)
    (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember r) (D ω) 0 (r.told.host s)
        t q (1207 / 1920 - 4 / 125)} ≤ ENNReal.ofReal (1247 / 10 ^ 7) := by
  have hne : (0 : Fin 3) ≠ r.told.host s := by
    exact regime_host_ne_zero r s
  have hu₁ : ∀ k : Fin 7, min (ep).hostTx.load ((ep).hostTx.longer expNegQuad ((k.val :
    ℝ) * (86467 / 979200))) ≤ wf_ls_s1_dsym_u₁ k := by
    rw [hht]; exact wf_ls_s1_dsym_hu₁
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (ep).linkPause expNegQuad ((k.val :
    ℝ) * (86467 / 979200)) ≤ wf_ls_s1_dsym_v₂ k := by
    rw [hlp]; exact wf_ls_s1_dsym_hv₂
  have hv₃ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember r).stormCoupling 0 (r.told.host s)) (ep).mediumStorm expNegQuad
    ((k.val : ℝ) * (86467 / 979200)) ≤ wf_ls_s1_dsym_v₃ k := by
    rw [hsc, hms]; exact wf_ls_s1_dsym_hv₃
  have hv₄ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember r).channelCoupling 0 (r.told.host s)) ep.channelStorm expNegQuad
    ((k.val : ℝ) * (86467 / 979200)) ≤ wf_ls_s1_dsym_v₃ k := fun k => by rw [hcc, hcs, ← hsc, ← hms]; exact hv₃ k
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (ep).hostRx expNegQuad ((k.val :
    ℝ) * (86467 / 979200)) ≤ wf_ls_s1_dsym_v₅ k := by
    rw [hhr]; exact wf_ls_s1_dsym_hv₅
  have hstep2 : ∀ k : Fin 7, abelConvAt wf_ls_s1_dsym_u₁ wf_ls_s1_dsym_v₂ k ≤ wf_ls_s1_dsym_u₂ k := by abel7 wf_ls_s1_dsym_u₁ wf_ls_s1_dsym_v₂ wf_ls_s1_dsym_u₂
  have hstep3 : ∀ k : Fin 7, abelConvAt wf_ls_s1_dsym_u₂ wf_ls_s1_dsym_v₃ k ≤ wf_ls_s1_dsym_u₃ k := by abel7 wf_ls_s1_dsym_u₂ wf_ls_s1_dsym_v₃ wf_ls_s1_dsym_u₃
  have hstep4 : ∀ k : Fin 7, abelConvAt wf_ls_s1_dsym_u₃ wf_ls_s1_dsym_v₃ k ≤ wf_ls_s1_dsym_u₄ k := by abel7 wf_ls_s1_dsym_u₃ wf_ls_s1_dsym_v₃ wf_ls_s1_dsym_u₄
  have hstep5 : abelConvAt wf_ls_s1_dsym_u₄ wf_ls_s1_dsym_v₅ (Fin.last 6) ≤ 77 / 625000 :=
    abelConvAt_last_fin7 (by norm_num [wf_ls_s1_dsym_u₄, wf_ls_s1_dsym_v₅])
  mkj_rx hj00 jr htx hown hpkt hrx, 1, 450, 1 / 17, 20391 / 10 ^ 7, 1429 / (25 * 10 ^ 10)
  mkj_rx hj10 jr htx hown hpkt hrx, 2, 225, 1 / 17, 9327 / 250000, 1173 / (2 * 10 ^ 7)
  mkj_rx hj01 jr htx hown hpkt hrx, 2, 225, 1 / 17, 9327 / 250000, 1173 / (2 * 10 ^ 7)
  mkj_rx hj11 jr htx hown hpkt hrx, 3, 150, 1 / 17, 5519 / 50000, 367 / 125000
  exact obsDelay6_fullStorm_le hD hne (ep) (jr)
    (h := 86467 / 979200) (B_jit := 1 / 17) (q_ep := 77 / 625000) (q_jit := 1473 / 10 ^ 9)
    (θ₀₀ := 450) (θ₁₀ := 225) (θ₀₁ := 225) (θ₁₁ := 150)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p wf_ls_s1_dsym_u₁) (by fin7_p wf_ls_s1_dsym_v₂) (by fin7_p wf_ls_s1_dsym_v₂) (by fin7_a wf_ls_s1_dsym_v₂) (by fin7_p wf_ls_s1_dsym_u₂)
    (by fin7_p wf_ls_s1_dsym_v₃) (by fin7_p wf_ls_s1_dsym_v₃) (by fin7_a wf_ls_s1_dsym_v₃) (by fin7_p wf_ls_s1_dsym_u₃)
    (by fin7_p wf_ls_s1_dsym_v₃) (by fin7_p wf_ls_s1_dsym_v₃) (by fin7_a wf_ls_s1_dsym_v₃) (by fin7_p wf_ls_s1_dsym_u₄)
    (by fin7_p wf_ls_s1_dsym_v₅) (by fin7_p wf_ls_s1_dsym_v₅) (by fin7_a wf_ls_s1_dsym_v₅)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₃ hstep3 hv₄ hstep4 hv₅ hstep5
    (by rw [htx, hown, hpkt]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith⟩)
    (by rw [htx, hown, hpkt, hsf]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith⟩)
    (by rw [htx, hown, hpkt, hcf]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith⟩)
    (by rw [htx, hown, hpkt, hsf, hcf]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith⟩)
    (by
      rw [hsf, hcf]; norm_num only
      have hlm : ep.mediumStorm.load = 1 / 100 := by
        rw [hms]; norm_num [epWifiStorm, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      have hlc : ep.channelStorm.load = 1 / 100 := by
        rw [hcs]; norm_num [epWifiStorm, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      rw [hlm, hlc]; linarith [hj00, hj10, hj01, hj11])
    (by norm_num) t q

private def wf_ls_s1_d0_u₁ : Fin 7 → ℝ := ![
    1 / 500, 49 / (25 * 10 ^ 5), 963 / (5 * 10 ^ 9), 2083 / 10 ^ 12, 2827 / 10 ^ 14,
    2643 / (5 * 10 ^ 15), 699 / (5 * 10 ^ 16)]

private def wf_ls_s1_d0_v₂ : Fin 7 → ℝ := ![
    1 / 100, 1673 / 10 ^ 6, 1341 / (5 * 10 ^ 6), 4357 / 10 ^ 8, 7207 / 10 ^ 9,
    153 / (125 * 10 ^ 6), 2151 / 10 ^ 10]

private def wf_ls_s1_d0_u₂ : Fin 7 → ℝ := ![
    599 / 50000, 171 / 10 ^ 5, 1357 / (5 * 10 ^ 6), 2203 / (5 * 10 ^ 7), 1457 / (2 * 10 ^ 8),
    1237 / 10 ^ 9, 2173 / 10 ^ 10]

private def wf_ls_s1_d0_v₃ : Fin 7 → ℝ := ![
    1 / 100, 131 / 31250, 1673 / 10 ^ 6, 209 / 312500, 1341 / (5 * 10 ^ 6), 1079 / 10 ^ 7,
    4357 / 10 ^ 8]

private def wf_ls_s1_d0_u₃ : Fin 7 → ℝ := ![
    2187 / 10 ^ 5, 1191 / (2 * 10 ^ 5), 991 / (5 * 10 ^ 5), 913 / 1250000, 2829 / 10 ^ 7,
    561 / (5 * 10 ^ 6), 4501 / 10 ^ 8]

private def wf_ls_s1_d0_u₄ : Fin 7 → ℝ := ![
    1583 / 50000, 511 / 50000, 149 / 40000, 1441 / 10 ^ 6, 5723 / 10 ^ 7, 18 / 78125, 9339 / 10 ^ 8]

private def wf_ls_s1_d0_v₅ : Fin 7 → ℝ := ![
    1 / 120000, 8093 / 10 ^ 23, 2689 / 10 ^ 30, 1477 / (25 * 10 ^ 33), 2517 / 10 ^ 38,
    5773 / 10 ^ 41, 1957 / (5 * 10 ^ 42)]

private theorem wf_ls_s1_d0_hu₁ : ∀ k : Fin 7,
    min epLapHost.load (epLapHost.longer expNegQuad ((k.val : ℝ) * (777539 / 8352000)))
      ≤ wf_ls_s1_d0_u₁ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ml0 epLapHost wf_ls_s1_d0_u₁
  · ml1 epLapHost_valid epLapHost wf_ls_s1_d0_u₁, 15617 / 50000, 17957 / 50000
  · ml1 epLapHost_valid epLapHost wf_ls_s1_d0_u₁, 97821 / 10 ^ 6, 2583 / 20000
  · ml1 epLapHost_valid epLapHost wf_ls_s1_d0_u₁, 15647 / (5 * 10 ^ 5), 46957 / 10 ^ 6
  · ml1 epLapHost_valid epLapHost wf_ls_s1_d0_u₁, 2643 / 250000, 17643 / 10 ^ 6
  · ml1 epLapHost_valid epLapHost wf_ls_s1_d0_u₁, 3867 / 10 ^ 6, 8747 / 1250000
  · ml1 epLapHost_valid epLapHost wf_ls_s1_d0_u₁, 3859 / (25 * 10 ^ 5), 29641 / 10 ^ 7

private theorem wf_ls_s1_d0_hv₂ : ∀ k : Fin 7,
    scaledLonger 1 epWifiLink expNegQuad ((k.val : ℝ) * (777539 / 8352000))
      ≤ wf_ls_s1_d0_v₂ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epWifiLink wf_ls_s1_d0_v₂
  · sl1 epWifiLink_valid epWifiLink wf_ls_s1_d0_v₂, 1962 / 3125, 68909 / 10 ^ 5
  · sl1 epWifiLink_valid epWifiLink wf_ls_s1_d0_v₂, 19709 / 50000, 9497 / 20000
  · sl1 epWifiLink_valid epWifiLink wf_ls_s1_d0_v₂, 24751 / 10 ^ 5, 16361 / 50000
  · sl1 epWifiLink_valid epWifiLink wf_ls_s1_d0_v₂, 15549 / 10 ^ 5, 2819 / 12500
  · sl1 epWifiLink_valid epWifiLink wf_ls_s1_d0_v₂, 97821 / 10 ^ 6, 15549 / 10 ^ 5
  · sl1 epWifiLink_valid epWifiLink wf_ls_s1_d0_v₂, 3087 / 50000, 1073 / 10000

private theorem wf_ls_s1_d0_hv₃ : ∀ k : Fin 7,
    scaledLonger 1 epWifiStorm expNegQuad ((k.val : ℝ) * (777539 / 8352000))
      ≤ wf_ls_s1_d0_v₃ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epWifiStorm wf_ls_s1_d0_v₃
  · sl1 epWifiStorm_valid epWifiStorm wf_ls_s1_d0_v₃, 19809 / 25000, 20753 / 25000
  · sl1 epWifiStorm_valid epWifiStorm wf_ls_s1_d0_v₃, 1962 / 3125, 68909 / 10 ^ 5
  · sl1 epWifiStorm_valid epWifiStorm wf_ls_s1_d0_v₃, 49747 / 10 ^ 5, 57203 / 10 ^ 5
  · sl1 epWifiStorm_valid epWifiStorm wf_ls_s1_d0_v₃, 19709 / 50000, 9497 / 20000
  · sl1 epWifiStorm_valid epWifiStorm wf_ls_s1_d0_v₃, 15617 / 50000, 19709 / 50000
  · sl1 epWifiStorm_valid epWifiStorm wf_ls_s1_d0_v₃, 24751 / 10 ^ 5, 16361 / 50000

private theorem wf_ls_s1_d0_hv₅ : ∀ k : Fin 7,
    scaledLonger 1 epRtHost expNegQuad ((k.val : ℝ) * (777539 / 8352000))
      ≤ wf_ls_s1_d0_v₅ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epRtHost wf_ls_s1_d0_v₅
  · sl1 epRtHost_valid epRtHost wf_ls_s1_d0_v₅, 31343 / 10 ^ 8, 10949 / 10 ^ 7
  · sl1 epRtHost_valid epRtHost wf_ls_s1_d0_v₅, 21123 / (5 * 10 ^ 9), 8883 / (5 * 10 ^ 8)
  · sl1 epRtHost_valid epRtHost wf_ls_s1_d0_v₅, 14451 / (5 * 10 ^ 10), 399 / (3125 * 10 ^ 5)
  · sl1 epRtHost_valid epRtHost wf_ls_s1_d0_v₅, 10377 / (25 * 10 ^ 10), 18741 / 10 ^ 11
  · sl1 epRtHost_valid epRtHost wf_ls_s1_d0_v₅, 90819 / 10 ^ 13, 10377 / (25 * 10 ^ 10)
  · sl1 epRtHost_valid epRtHost wf_ls_s1_d0_v₅, 26057 / 10 ^ 13, 6001 / (5 * 10 ^ 11)

private theorem wf_ls_s1_d0 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {r : RegimeLayout} {s : Fin 2} {D : Ω → Draw (Fin 3) 2}
    (hD : Prior r.told (mkRegimeMember r) P D)
    (ep : DelayEpisodeSpecs r.told (mkRegimeMember r) 0 (r.told.host s))
    (jr : JitterExpRates r.told (mkRegimeMember r) 0 (r.told.host s))
    (hht : ep.hostTx = epLapHost) (hlp : ep.linkPause = epWifiLink)
    (hms : ep.mediumStorm = epWifiStorm) (hcs : ep.channelStorm = epWifiStorm)
    (hhr : ep.hostRx = epRtHost)
    (htx : jr.txRate = 1000) (hown : jr.ownRate = 500) (hpkt : jr.pktRate = 500)
    (hrx : 1000 ≤ jr.rxRate)
    (hrtt : (mkRegimeMember r).roundTrip 0 (r.told.host s) = 1 / 125)
    (hsc : (mkRegimeMember r).stormCoupling 0 (r.told.host s) = 1)
    (hcc : (mkRegimeMember r).channelCoupling 0 (r.told.host s) = 1)
    (hsf : (mkRegimeMember r).stormJitterFactor 0 (r.told.host s) = 1)
    (hcf : (mkRegimeMember r).channelJitterFactor 0 (r.told.host s) = 1)
    (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember r) (D ω) 0 (r.told.host s)
        t q (1207 / 1920)} ≤ ENNReal.ofReal (9417 / 10 ^ 8) := by
  have hne : (0 : Fin 3) ≠ r.told.host s := by
    exact regime_host_ne_zero r s
  have hu₁ : ∀ k : Fin 7, min (ep).hostTx.load ((ep).hostTx.longer expNegQuad ((k.val :
    ℝ) * (777539 / 8352000))) ≤ wf_ls_s1_d0_u₁ k := by
    rw [hht]; exact wf_ls_s1_d0_hu₁
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (ep).linkPause expNegQuad ((k.val :
    ℝ) * (777539 / 8352000)) ≤ wf_ls_s1_d0_v₂ k := by
    rw [hlp]; exact wf_ls_s1_d0_hv₂
  have hv₃ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember r).stormCoupling 0 (r.told.host s)) (ep).mediumStorm expNegQuad
    ((k.val : ℝ) * (777539 / 8352000)) ≤ wf_ls_s1_d0_v₃ k := by
    rw [hsc, hms]; exact wf_ls_s1_d0_hv₃
  have hv₄ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember r).channelCoupling 0 (r.told.host s)) ep.channelStorm expNegQuad
    ((k.val : ℝ) * (777539 / 8352000)) ≤ wf_ls_s1_d0_v₃ k :=
    fun k => by rw [hcc, hcs, ← hsc, ← hms]; exact hv₃ k
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (ep).hostRx expNegQuad ((k.val :
    ℝ) * (777539 / 8352000)) ≤ wf_ls_s1_d0_v₅ k := by
    rw [hhr]; exact wf_ls_s1_d0_hv₅
  have hstep2 : ∀ k : Fin 7, abelConvAt wf_ls_s1_d0_u₁ wf_ls_s1_d0_v₂ k ≤ wf_ls_s1_d0_u₂ k := by abel7 wf_ls_s1_d0_u₁ wf_ls_s1_d0_v₂ wf_ls_s1_d0_u₂
  have hstep3 : ∀ k : Fin 7, abelConvAt wf_ls_s1_d0_u₂ wf_ls_s1_d0_v₃ k ≤ wf_ls_s1_d0_u₃ k := by abel7 wf_ls_s1_d0_u₂ wf_ls_s1_d0_v₃ wf_ls_s1_d0_u₃
  have hstep4 : ∀ k : Fin 7, abelConvAt wf_ls_s1_d0_u₃ wf_ls_s1_d0_v₃ k ≤ wf_ls_s1_d0_u₄ k := by abel7 wf_ls_s1_d0_u₃ wf_ls_s1_d0_v₃ wf_ls_s1_d0_u₄
  have hstep5 : abelConvAt wf_ls_s1_d0_u₄ wf_ls_s1_d0_v₅ (Fin.last 6) ≤ 467 / (5 * 10 ^ 6) :=
    abelConvAt_last_fin7 (by norm_num [wf_ls_s1_d0_u₄, wf_ls_s1_d0_v₅])
  mkj_rx hj00 jr htx hown hpkt hrx, 1, 450, 9 / 145, 1543 / 10 ^ 6, 937 / (5 * 10 ^ 11)
  mkj_rx hj10 jr htx hown hpkt hrx, 2, 225, 9 / 145, 15643 / (5 * 10 ^ 5), 2901 / 10 ^ 8
  mkj_rx hj01 jr htx hown hpkt hrx, 2, 225, 9 / 145, 15643 / (5 * 10 ^ 5), 2901 / 10 ^ 8
  mkj_rx hj11 jr htx hown hpkt hrx, 3, 150, 9 / 145, 97803 / 10 ^ 6, 181 / 10 ^ 5
  exact obsDelay6_fullStorm_le hD hne (ep) (jr)
    (h := 777539 / 8352000) (B_jit := 9 / 145) (q_ep := 467 / (5 * 10 ^ 6)) (q_jit :=
      7631 / 10 ^ 10)
    (θ₀₀ := 450) (θ₁₀ := 225) (θ₀₁ := 225) (θ₁₁ := 150)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p wf_ls_s1_d0_u₁) (by fin7_p wf_ls_s1_d0_v₂) (by fin7_p wf_ls_s1_d0_v₂) (by fin7_a wf_ls_s1_d0_v₂) (by fin7_p wf_ls_s1_d0_u₂)
    (by fin7_p wf_ls_s1_d0_v₃) (by fin7_p wf_ls_s1_d0_v₃) (by fin7_a wf_ls_s1_d0_v₃) (by fin7_p wf_ls_s1_d0_u₃)
    (by fin7_p wf_ls_s1_d0_v₃) (by fin7_p wf_ls_s1_d0_v₃) (by fin7_a wf_ls_s1_d0_v₃) (by fin7_p wf_ls_s1_d0_u₄)
    (by fin7_p wf_ls_s1_d0_v₅) (by fin7_p wf_ls_s1_d0_v₅) (by fin7_a wf_ls_s1_d0_v₅)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₃ hstep3 hv₄ hstep4 hv₅ hstep5
    (by rw [htx, hown, hpkt]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith⟩)
    (by rw [htx, hown, hpkt, hsf]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith⟩)
    (by rw [htx, hown, hpkt, hcf]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith⟩)
    (by rw [htx, hown, hpkt, hsf, hcf]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith⟩)
    (by
      rw [hsf, hcf]; norm_num only
      have hlm : ep.mediumStorm.load = 1 / 100 := by
        rw [hms]; norm_num [epWifiStorm, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      have hlc : ep.channelStorm.load = 1 / 100 := by
        rw [hcs]; norm_num [epWifiStorm, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      rw [hlm, hlc]; linarith [hj00, hj10, hj01, hj11])
    (by norm_num) t q

private def wf_ls_s1_d1_u₁ : Fin 7 → ℝ := ![
    1 / 500, 1707 / 10 ^ 7, 287 / (2 * 10 ^ 7), 303 / (25 * 10 ^ 7), 1039 / 10 ^ 10,
    367 / (4 * 10 ^ 10), 4273 / (5 * 10 ^ 12)]

private def wf_ls_s1_d1_v₂ : Fin 7 → ℝ := ![
    1 / 100, 197 / 50000, 1479 / 10 ^ 6, 139 / 250000, 1049 / (5 * 10 ^ 6), 7947 / 10 ^ 8,
    189 / 6250000]

private def wf_ls_s1_d1_u₂ : Fin 7 → ℝ := ![
    599 / 50000, 2061 / (5 * 10 ^ 5), 3 / 2000, 1399 / (25 * 10 ^ 5), 527 / (25 * 10 ^ 5),
    3991 / (5 * 10 ^ 7), 3037 / 10 ^ 8]

private def wf_ls_s1_d1_v₃ : Fin 7 → ℝ := ![
    1 / 100, 6439 / 10 ^ 6, 197 / 50000, 2413 / 10 ^ 6, 1479 / 10 ^ 6, 4531 / (5 * 10 ^ 6),
    139 / 250000]

private def wf_ls_s1_d1_u₃ : Fin 7 → ℝ := ![
    2187 / 10 ^ 5, 1057 / 10 ^ 5, 547 / 10 ^ 5, 3001 / 10 ^ 6, 1711 / 10 ^ 6, 1001 / 10 ^ 6,
    5957 / 10 ^ 7]

private def wf_ls_s1_d1_u₄ : Fin 7 → ℝ := ![
    1583 / 50000, 1699 / 10 ^ 5, 1181 / 125000, 683 / 125000, 1617 / (5 * 10 ^ 5),
    971 / (5 * 10 ^ 5), 1177 / 10 ^ 6]

private def wf_ls_s1_d1_v₅ : Fin 7 → ℝ := ![
    1 / 120000, 853 / (25 * 10 ^ 15), 1763 / 10 ^ 23, 8263 / 10 ^ 28, 613 / (125 * 10 ^ 28),
    1351 / 10 ^ 33, 257 / (25 * 10 ^ 33)]

private theorem wf_ls_s1_d1_hu₁ : ∀ k : Fin 7,
    min epLapHost.load (epLapHost.longer expNegQuad ((k.val : ℝ) * (672497 / 13536000)))
      ≤ wf_ls_s1_d1_u₁ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ml0 epLapHost wf_ls_s1_d1_u₁
  · ml1 epLapHost_valid epLapHost wf_ls_s1_d1_u₁, 2687 / 5000, 28949 / 50000
  · ml1 epLapHost_valid epLapHost wf_ls_s1_d1_u₁, 28881 / 10 ^ 5, 16761 / 50000
  · ml1 epLapHost_valid epLapHost wf_ls_s1_d1_u₁, 15531 / 10 ^ 5, 9707 / 50000
  · ml1 epLapHost_valid epLapHost wf_ls_s1_d1_u₁, 83743 / 10 ^ 6, 5629 / 50000
  · ml1 epLapHost_valid epLapHost wf_ls_s1_d1_u₁, 45471 / 10 ^ 6, 819 / 12500
  · ml1 epLapHost_valid epLapHost wf_ls_s1_d1_u₁, 24997 / 10 ^ 6, 24 / 625

private theorem wf_ls_s1_d1_hv₂ : ∀ k : Fin 7,
    scaledLonger 1 epWifiLink expNegQuad ((k.val : ℝ) * (672497 / 13536000))
      ≤ wf_ls_s1_d1_v₂ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epWifiLink wf_ls_s1_d1_v₂
  · sl1 epWifiLink_valid epWifiLink wf_ls_s1_d1_v₂, 19501 / 25000, 40989 / 50000
  · sl1 epWifiLink_valid epWifiLink wf_ls_s1_d1_v₂, 60847 / 10 ^ 5, 67203 / 10 ^ 5
  · sl1 epWifiLink_valid epWifiLink wf_ls_s1_d1_v₂, 47463 / 10 ^ 5, 55091 / 10 ^ 5
  · sl1 epWifiLink_valid epWifiLink wf_ls_s1_d1_v₂, 37023 / 10 ^ 5, 45163 / 10 ^ 5
  · sl1 epWifiLink_valid epWifiLink wf_ls_s1_d1_v₂, 28881 / 10 ^ 5, 37023 / 10 ^ 5
  · sl1 epWifiLink_valid epWifiLink wf_ls_s1_d1_v₂, 22531 / 10 ^ 5, 1897 / 6250

private theorem wf_ls_s1_d1_hv₃ : ∀ k : Fin 7,
    scaledLonger 1 epWifiStorm expNegQuad ((k.val : ℝ) * (672497 / 13536000))
      ≤ wf_ls_s1_d1_v₃ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epWifiStorm wf_ls_s1_d1_v₃
  · sl1 epWifiStorm_valid epWifiStorm wf_ls_s1_d1_v₃, 552 / 625, 45271 / 50000
  · sl1 epWifiStorm_valid epWifiStorm wf_ls_s1_d1_v₃, 19501 / 25000, 40989 / 50000
  · sl1 epWifiStorm_valid epWifiStorm wf_ls_s1_d1_v₃, 68893 / 10 ^ 5, 4639 / 6250
  · sl1 epWifiStorm_valid epWifiStorm wf_ls_s1_d1_v₃, 60847 / 10 ^ 5, 67203 / 10 ^ 5
  · sl1 epWifiStorm_valid epWifiStorm wf_ls_s1_d1_v₃, 2687 / 5000, 60847 / 10 ^ 5
  · sl1 epWifiStorm_valid epWifiStorm wf_ls_s1_d1_v₃, 47463 / 10 ^ 5, 55091 / 10 ^ 5

private theorem wf_ls_s1_d1_hv₅ : ∀ k : Fin 7,
    scaledLonger 1 epRtHost expNegQuad ((k.val : ℝ) * (672497 / 13536000))
      ≤ wf_ls_s1_d1_v₅ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epRtHost wf_ls_s1_d1_v₅
  · sl1 epRtHost_valid epRtHost wf_ls_s1_d1_v₅, 19989 / (25 * 10 ^ 5), 19769 / 10 ^ 6
  · sl1 epRtHost_valid epRtHost wf_ls_s1_d1_v₅, 21407 / 10 ^ 8, 76719 / 10 ^ 8
  · sl1 epRtHost_valid epRtHost wf_ls_s1_d1_v₅, 553 / 31250000, 71389 / 10 ^ 9
  · sl1 epRtHost_valid epRtHost wf_ls_s1_d1_v₅, 27603 / 10 ^ 10, 2931 / (25 * 10 ^ 7)
  · sl1 epRtHost_valid epRtHost wf_ls_s1_d1_v₅, 63209 / 10 ^ 11, 27603 / 10 ^ 10
  · sl1 epRtHost_valid epRtHost wf_ls_s1_d1_v₅, 18663 / 10 ^ 11, 20729 / (25 * 10 ^ 9)

private theorem wf_ls_s1_d1 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {r : RegimeLayout} {s : Fin 2} {D : Ω → Draw (Fin 3) 2}
    (hD : Prior r.told (mkRegimeMember r) P D)
    (ep : DelayEpisodeSpecs r.told (mkRegimeMember r) 0 (r.told.host s))
    (jr : JitterExpRates r.told (mkRegimeMember r) 0 (r.told.host s))
    (hht : ep.hostTx = epLapHost) (hlp : ep.linkPause = epWifiLink)
    (hms : ep.mediumStorm = epWifiStorm) (hcs : ep.channelStorm = epWifiStorm)
    (hhr : ep.hostRx = epRtHost)
    (htx : jr.txRate = 1000) (hown : jr.ownRate = 500) (hpkt : jr.pktRate = 500)
    (hrx : 1000 ≤ jr.rxRate)
    (hrtt : (mkRegimeMember r).roundTrip 0 (r.told.host s) = 1 / 125)
    (hsc : (mkRegimeMember r).stormCoupling 0 (r.told.host s) = 1)
    (hcc : (mkRegimeMember r).channelCoupling 0 (r.told.host s) = 1)
    (hsf : (mkRegimeMember r).stormJitterFactor 0 (r.told.host s) = 1)
    (hcf : (mkRegimeMember r).channelJitterFactor 0 (r.told.host s) = 1)
    (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember r) (D ω) 0 (r.told.host s)
        t q (1207 / 1920 - 7 / 25)} ≤ ENNReal.ofReal (1227 / 10 ^ 6) := by
  have hne : (0 : Fin 3) ≠ r.told.host s := by
    exact regime_host_ne_zero r s
  have hu₁ : ∀ k : Fin 7, min (ep).hostTx.load ((ep).hostTx.longer expNegQuad ((k.val :
    ℝ) * (672497 / 13536000))) ≤ wf_ls_s1_d1_u₁ k := by
    rw [hht]; exact wf_ls_s1_d1_hu₁
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (ep).linkPause expNegQuad ((k.val :
    ℝ) * (672497 / 13536000)) ≤ wf_ls_s1_d1_v₂ k := by
    rw [hlp]; exact wf_ls_s1_d1_hv₂
  have hv₃ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember r).stormCoupling 0 (r.told.host s)) (ep).mediumStorm expNegQuad
    ((k.val : ℝ) * (672497 / 13536000)) ≤ wf_ls_s1_d1_v₃ k := by
    rw [hsc, hms]; exact wf_ls_s1_d1_hv₃
  have hv₄ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember r).channelCoupling 0 (r.told.host s)) ep.channelStorm expNegQuad
    ((k.val : ℝ) * (672497 / 13536000)) ≤ wf_ls_s1_d1_v₃ k :=
    fun k => by rw [hcc, hcs, ← hsc, ← hms]; exact hv₃ k
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (ep).hostRx expNegQuad ((k.val :
    ℝ) * (672497 / 13536000)) ≤ wf_ls_s1_d1_v₅ k := by
    rw [hhr]; exact wf_ls_s1_d1_hv₅
  have hstep2 : ∀ k : Fin 7, abelConvAt wf_ls_s1_d1_u₁ wf_ls_s1_d1_v₂ k ≤ wf_ls_s1_d1_u₂ k := by abel7 wf_ls_s1_d1_u₁ wf_ls_s1_d1_v₂ wf_ls_s1_d1_u₂
  have hstep3 : ∀ k : Fin 7, abelConvAt wf_ls_s1_d1_u₂ wf_ls_s1_d1_v₃ k ≤ wf_ls_s1_d1_u₃ k := by abel7 wf_ls_s1_d1_u₂ wf_ls_s1_d1_v₃ wf_ls_s1_d1_u₃
  have hstep4 : ∀ k : Fin 7, abelConvAt wf_ls_s1_d1_u₃ wf_ls_s1_d1_v₃ k ≤ wf_ls_s1_d1_u₄ k := by abel7 wf_ls_s1_d1_u₃ wf_ls_s1_d1_v₃ wf_ls_s1_d1_u₄
  have hstep5 : abelConvAt wf_ls_s1_d1_u₄ wf_ls_s1_d1_v₅ (Fin.last 6) ≤ 589 / (5 * 10 ^ 5) :=
    abelConvAt_last_fin7 (by norm_num [wf_ls_s1_d1_u₄, wf_ls_s1_d1_v₅])
  mkj_rx hj00 jr htx hown hpkt hrx, 1, 450, 2 / 47, 93881 / 10 ^ 7, 321 / (125 * 10 ^ 6)
  mkj_rx hj10 jr htx hown hpkt hrx, 2, 225, 2 / 47, 229 / 2500, 533 / 250000
  mkj_rx hj01 jr htx hown hpkt hrx, 2, 225, 2 / 47, 229 / 2500, 533 / 250000
  mkj_rx hj11 jr htx hown hpkt hrx, 3, 425 / 3, 2 / 47, 277 / 1250, 609 / 20000
  exact obsDelay6_fullStorm_le hD hne (ep) (jr)
    (h := 672497 / 13536000) (B_jit := 2 / 47) (q_ep := 589 / (5 * 10 ^ 5)) (q_jit :=
      2413 / (5 * 10 ^ 7))
    (θ₀₀ := 450) (θ₁₀ := 225) (θ₀₁ := 225) (θ₁₁ := 425 / 3)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p wf_ls_s1_d1_u₁) (by fin7_p wf_ls_s1_d1_v₂) (by fin7_p wf_ls_s1_d1_v₂) (by fin7_a wf_ls_s1_d1_v₂) (by fin7_p wf_ls_s1_d1_u₂)
    (by fin7_p wf_ls_s1_d1_v₃) (by fin7_p wf_ls_s1_d1_v₃) (by fin7_a wf_ls_s1_d1_v₃) (by fin7_p wf_ls_s1_d1_u₃)
    (by fin7_p wf_ls_s1_d1_v₃) (by fin7_p wf_ls_s1_d1_v₃) (by fin7_a wf_ls_s1_d1_v₃) (by fin7_p wf_ls_s1_d1_u₄)
    (by fin7_p wf_ls_s1_d1_v₅) (by fin7_p wf_ls_s1_d1_v₅) (by fin7_a wf_ls_s1_d1_v₅)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₃ hstep3 hv₄ hstep4 hv₅ hstep5
    (by rw [htx, hown, hpkt]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith⟩)
    (by rw [htx, hown, hpkt, hsf]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith⟩)
    (by rw [htx, hown, hpkt, hcf]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith⟩)
    (by rw [htx, hown, hpkt, hsf, hcf]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith⟩)
    (by
      rw [hsf, hcf]; norm_num only
      have hlm : ep.mediumStorm.load = 1 / 100 := by
        rw [hms]; norm_num [epWifiStorm, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      have hlc : ep.channelStorm.load = 1 / 100 := by
        rw [hcs]; norm_num [epWifiStorm, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      rw [hlm, hlc]; linarith [hj00, hj10, hj01, hj11])
    (by norm_num) t q

private def wf_ls_s1_d2_u₁ : Fin 7 → ℝ := ![
    1 / 500, 761 / (5 * 10 ^ 5), 1139 / 10 ^ 6, 4261 / (5 * 10 ^ 6), 6377 / 10 ^ 7,
    1193 / (25 * 10 ^ 5), 3571 / 10 ^ 7]

private def wf_ls_s1_d2_v₂ : Fin 7 → ℝ := ![
    1 / 100, 9383 / 10 ^ 6, 8363 / 10 ^ 6, 1491 / (2 * 10 ^ 5), 1329 / (2 * 10 ^ 5), 1481 / 250000,
    33 / 6250]

private def wf_ls_s1_d2_u₂ : Fin 7 → ℝ := ![
    599 / 50000, 109 / 10000, 4747 / (5 * 10 ^ 5), 8303 / 10 ^ 6, 3641 / (5 * 10 ^ 5),
    3201 / (5 * 10 ^ 5), 5639 / 10 ^ 6]

private def wf_ls_s1_d2_v₃ : Fin 7 → ℝ := ![
    1 / 100, 4969 / (5 * 10 ^ 5), 9383 / 10 ^ 6, 4429 / (5 * 10 ^ 5), 8363 / 10 ^ 6, 987 / 125000,
    1491 / (2 * 10 ^ 5)]

private def wf_ls_s1_d2_u₃ : Fin 7 → ℝ := ![
    2187 / 10 ^ 5, 2073 / 10 ^ 5, 1879 / 10 ^ 5, 171 / 10000, 1559 / 10 ^ 5, 713 / 50000,
    1307 / 10 ^ 5]

private def wf_ls_s1_d2_u₄ : Fin 7 → ℝ := ![
    1583 / 50000, 3047 / 10 ^ 5, 7 / 250, 1291 / 50000, 149 / 6250, 1103 / 50000, 409 / 20000]

private def wf_ls_s1_d2_v₅ : Fin 7 → ℝ := ![
    1 / 120000, 8151 / 10 ^ 10, 7973 / 10 ^ 11, 1953 / (25 * 10 ^ 10), 7711 / 10 ^ 13,
    1553 / (2 * 10 ^ 13), 2029 / (25 * 10 ^ 13)]

private theorem wf_ls_s1_d2_hu₁ : ∀ k : Fin 7,
    min epLapHost.load (epLapHost.longer expNegQuad ((k.val : ℝ) * (162367 / 27936000)))
      ≤ wf_ls_s1_d2_u₁ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ml0 epLapHost wf_ls_s1_d2_u₁
  · ml1 epLapHost_valid epLapHost wf_ls_s1_d2_u₁, 92993 / 10 ^ 5, 93807 / 10 ^ 5
  · ml1 epLapHost_valid epLapHost wf_ls_s1_d2_u₁, 86477 / 10 ^ 5, 43999 / 50000
  · ml1 epLapHost_valid epLapHost wf_ls_s1_d2_u₁, 80417 / 10 ^ 5, 20637 / 25000
  · ml1 epLapHost_valid epLapHost wf_ls_s1_d2_u₁, 37391 / 50000, 15487 / 20000
  · ml1 epLapHost_valid epLapHost wf_ls_s1_d2_u₁, 69541 / 10 ^ 5, 454 / 625
  · ml1 epLapHost_valid epLapHost wf_ls_s1_d2_u₁, 16167 / 25000, 68141 / 10 ^ 5

private theorem wf_ls_s1_d2_hv₂ : ∀ k : Fin 7,
    scaledLonger 1 epWifiLink expNegQuad ((k.val : ℝ) * (162367 / 27936000))
      ≤ wf_ls_s1_d2_v₂ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epWifiLink wf_ls_s1_d2_v₂
  · sl1 epWifiLink_valid epWifiLink wf_ls_s1_d2_v₂, 6071 / 6250, 48851 / 50000
  · sl1 epWifiLink_valid epWifiLink wf_ls_s1_d2_v₂, 47177 / 50000, 95457 / 10 ^ 5
  · sl1 epWifiLink_valid epWifiLink wf_ls_s1_d2_v₂, 22913 / 25000, 5829 / 6250
  · sl1 epWifiLink_valid epWifiLink wf_ls_s1_d2_v₂, 44513 / 50000, 1139 / 1250
  · sl1 epWifiLink_valid epWifiLink wf_ls_s1_d2_v₂, 86477 / 10 ^ 5, 44513 / 50000
  · sl1 epWifiLink_valid epWifiLink wf_ls_s1_d2_v₂, 21 / 25, 86981 / 10 ^ 5

private theorem wf_ls_s1_d2_hv₃ : ∀ k : Fin 7,
    scaledLonger 1 epWifiStorm expNegQuad ((k.val : ℝ) * (162367 / 27936000))
      ≤ wf_ls_s1_d2_v₃ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epWifiStorm wf_ls_s1_d2_v₃
  · sl1 epWifiStorm_valid epWifiStorm wf_ls_s1_d2_v₃, 49279 / 50000, 19769 / 20000
  · sl1 epWifiStorm_valid epWifiStorm wf_ls_s1_d2_v₃, 6071 / 6250, 48851 / 50000
  · sl1 epWifiStorm_valid epWifiStorm wf_ls_s1_d2_v₃, 19147 / 20000, 96573 / 10 ^ 5
  · sl1 epWifiStorm_valid epWifiStorm wf_ls_s1_d2_v₃, 47177 / 50000, 95457 / 10 ^ 5
  · sl1 epWifiStorm_valid epWifiStorm wf_ls_s1_d2_v₃, 92993 / 10 ^ 5, 47177 / 50000
  · sl1 epWifiStorm_valid epWifiStorm wf_ls_s1_d2_v₃, 22913 / 25000, 5829 / 6250

private theorem wf_ls_s1_d2_hv₅ : ∀ k : Fin 7,
    scaledLonger 1 epRtHost expNegQuad ((k.val : ℝ) * (162367 / 27936000))
      ≤ wf_ls_s1_d2_v₅ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epRtHost wf_ls_s1_d2_v₅
  · sl1 epRtHost_valid epRtHost wf_ls_s1_d2_v₅, 55923 / 10 ^ 5, 1963 / 3125
  · sl1 epRtHost_valid epRtHost wf_ls_s1_d2_v₅, 15637 / 50000, 39459 / 10 ^ 5
  · sl1 epRtHost_valid epRtHost wf_ls_s1_d2_v₅, 17497 / 10 ^ 5, 24789 / 10 ^ 5
  · sl1 epRtHost_valid epRtHost wf_ls_s1_d2_v₅, 9807 / 10 ^ 5, 15581 / 10 ^ 5
  · sl1 epRtHost_valid epRtHost wf_ls_s1_d2_v₅, 13811 / 250000, 9807 / 10 ^ 5
  · sl1 epRtHost_valid epRtHost wf_ls_s1_d2_v₅, 31409 / 10 ^ 6, 61927 / 10 ^ 6

private theorem wf_ls_s1_d2 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {r : RegimeLayout} {s : Fin 2} {D : Ω → Draw (Fin 3) 2}
    (hD : Prior r.told (mkRegimeMember r) P D)
    (ep : DelayEpisodeSpecs r.told (mkRegimeMember r) 0 (r.told.host s))
    (jr : JitterExpRates r.told (mkRegimeMember r) 0 (r.told.host s))
    (hht : ep.hostTx = epLapHost) (hlp : ep.linkPause = epWifiLink)
    (hms : ep.mediumStorm = epWifiStorm) (hcs : ep.channelStorm = epWifiStorm)
    (hhr : ep.hostRx = epRtHost)
    (htx : jr.txRate = 1000) (hown : jr.ownRate = 500) (hpkt : jr.pktRate = 500)
    (hrx : 1000 ≤ jr.rxRate)
    (hrtt : (mkRegimeMember r).roundTrip 0 (r.told.host s) = 1 / 125)
    (hsc : (mkRegimeMember r).stormCoupling 0 (r.told.host s) = 1)
    (hcc : (mkRegimeMember r).channelCoupling 0 (r.told.host s) = 1)
    (hsf : (mkRegimeMember r).stormJitterFactor 0 (r.told.host s) = 1)
    (hcf : (mkRegimeMember r).channelJitterFactor 0 (r.told.host s) = 1)
    (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember r) (D ω) 0 (r.told.host s)
        t q (1207 / 1920 - 2 * (7 / 25))} ≤ ENNReal.ofReal (609 / 25000) := by
  have hne : (0 : Fin 3) ≠ r.told.host s := by
    exact regime_host_ne_zero r s
  have hu₁ : ∀ k : Fin 7, min (ep).hostTx.load ((ep).hostTx.longer expNegQuad ((k.val :
    ℝ) * (162367 / 27936000))) ≤ wf_ls_s1_d2_u₁ k := by
    rw [hht]; exact wf_ls_s1_d2_hu₁
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (ep).linkPause expNegQuad ((k.val :
    ℝ) * (162367 / 27936000)) ≤ wf_ls_s1_d2_v₂ k := by
    rw [hlp]; exact wf_ls_s1_d2_hv₂
  have hv₃ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember r).stormCoupling 0 (r.told.host s)) (ep).mediumStorm expNegQuad
    ((k.val : ℝ) * (162367 / 27936000)) ≤ wf_ls_s1_d2_v₃ k := by
    rw [hsc, hms]; exact wf_ls_s1_d2_hv₃
  have hv₄ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember r).channelCoupling 0 (r.told.host s)) ep.channelStorm expNegQuad
    ((k.val : ℝ) * (162367 / 27936000)) ≤ wf_ls_s1_d2_v₃ k :=
    fun k => by rw [hcc, hcs, ← hsc, ← hms]; exact hv₃ k
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (ep).hostRx expNegQuad ((k.val :
    ℝ) * (162367 / 27936000)) ≤ wf_ls_s1_d2_v₅ k := by
    rw [hhr]; exact wf_ls_s1_d2_hv₅
  have hstep2 : ∀ k : Fin 7, abelConvAt wf_ls_s1_d2_u₁ wf_ls_s1_d2_v₂ k ≤ wf_ls_s1_d2_u₂ k := by abel7 wf_ls_s1_d2_u₁ wf_ls_s1_d2_v₂ wf_ls_s1_d2_u₂
  have hstep3 : ∀ k : Fin 7, abelConvAt wf_ls_s1_d2_u₂ wf_ls_s1_d2_v₃ k ≤ wf_ls_s1_d2_u₃ k := by abel7 wf_ls_s1_d2_u₂ wf_ls_s1_d2_v₃ wf_ls_s1_d2_u₃
  have hstep4 : ∀ k : Fin 7, abelConvAt wf_ls_s1_d2_u₃ wf_ls_s1_d2_v₃ k ≤ wf_ls_s1_d2_u₄ k := by abel7 wf_ls_s1_d2_u₃ wf_ls_s1_d2_v₃ wf_ls_s1_d2_u₄
  have hstep5 : abelConvAt wf_ls_s1_d2_u₄ wf_ls_s1_d2_v₅ (Fin.last 6) ≤ 1023 / 50000 :=
    abelConvAt_last_fin7 (by norm_num [wf_ls_s1_d2_u₄, wf_ls_s1_d2_v₅])
  mkj_rx hj00 jr htx hown hpkt hrx, 1, 400, 5 / 194, 15273 / (2 * 10 ^ 5), 1181 / (5 * 10 ^ 5)
  mkj_rx hj10 jr htx hown hpkt hrx, 2, 200, 5 / 194, 13783 / 50000, 7519 / 10 ^ 5
  mkj_rx hj01 jr htx hown hpkt hrx, 2, 200, 5 / 194, 13783 / 50000, 7519 / 10 ^ 5
  mkj_rx hj11 jr htx hown hpkt hrx, 3, 350 / 3, 5 / 194, 11789 / 25000, 689 / 2500
  exact obsDelay6_fullStorm_le hD hne (ep) (jr)
    (h := 162367 / 27936000) (B_jit := 5 / 194) (q_ep := 1023 / 50000) (q_jit :=
      1947 / (5 * 10 ^ 5))
    (θ₀₀ := 400) (θ₁₀ := 200) (θ₀₁ := 200) (θ₁₁ := 350 / 3)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p wf_ls_s1_d2_u₁) (by fin7_p wf_ls_s1_d2_v₂) (by fin7_p wf_ls_s1_d2_v₂) (by fin7_a wf_ls_s1_d2_v₂) (by fin7_p wf_ls_s1_d2_u₂)
    (by fin7_p wf_ls_s1_d2_v₃) (by fin7_p wf_ls_s1_d2_v₃) (by fin7_a wf_ls_s1_d2_v₃) (by fin7_p wf_ls_s1_d2_u₃)
    (by fin7_p wf_ls_s1_d2_v₃) (by fin7_p wf_ls_s1_d2_v₃) (by fin7_a wf_ls_s1_d2_v₃) (by fin7_p wf_ls_s1_d2_u₄)
    (by fin7_p wf_ls_s1_d2_v₅) (by fin7_p wf_ls_s1_d2_v₅) (by fin7_a wf_ls_s1_d2_v₅)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₃ hstep3 hv₄ hstep4 hv₅ hstep5
    (by rw [htx, hown, hpkt]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith⟩)
    (by rw [htx, hown, hpkt, hsf]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith⟩)
    (by rw [htx, hown, hpkt, hcf]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith⟩)
    (by rw [htx, hown, hpkt, hsf, hcf]; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith⟩)
    (by
      rw [hsf, hcf]; norm_num only
      have hlm : ep.mediumStorm.load = 1 / 100 := by
        rw [hms]; norm_num [epWifiStorm, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      have hlc : ep.channelStorm.load = 1 / 100 := by
        rw [hcs]; norm_num [epWifiStorm, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      rw [hlm, hlc]; linarith [hj00, hj10, hj01, hj11])
    (by norm_num) t q

private theorem wf_ls_spk_miss_le_ho_cramer :
    epBusyCramer epWifiOut expNegQuad (0) ≤ 3 / 400 ∧
    epTwiceCramer epWifiOut expNegQuad (0) ≤ 3 / 400 ∧
    epBusyCramer epWifiOut expNegQuad (7 / 100) ≤ 49573 / 10 ^ 7 ∧
    epTwiceCramer epWifiOut expNegQuad (7 / 100) ≤ 6267 / 1250000 ∧
    epBusyCramer epWifiOut expNegQuad (7 / 50) ≤ 15891 / (5 * 10 ^ 6) ∧
    epTwiceCramer epWifiOut expNegQuad (7 / 50) ≤ 6469 / (2 * 10 ^ 6) ∧
    epBusyCramer epWifiOut expNegQuad (21 / 100) ≤ 20473 / 10 ^ 7 ∧
    epTwiceCramer epWifiOut expNegQuad (21 / 100) ≤ 5259 / (25 * 10 ^ 5) ∧
    epBusyCramer epWifiOut expNegQuad (7 / 25) ≤ 6629 / (5 * 10 ^ 6) ∧
    epTwiceCramer epWifiOut expNegQuad (7 / 25) ≤ 13821 / 10 ^ 7 ∧
    epBusyCramer epWifiOut expNegQuad (7 / 20) ≤ 17267 / (2 * 10 ^ 7) ∧
    epTwiceCramer epWifiOut expNegQuad (7 / 20) ≤ 2299 / (25 * 10 ^ 5) ∧
    epBusyCramer epWifiOut expNegQuad (21 / 50) ≤ 14143 / (25 * 10 ^ 6) ∧
    epTwiceCramer epWifiOut expNegQuad (21 / 50) ≤ 62197 / 10 ^ 8 ∧
    epBusyCramer epWifiOut expNegQuad (49 / 100) ≤ 583 / 1562500 ∧
    epTwiceCramer epWifiOut expNegQuad (49 / 100) ≤ 42937 / 10 ^ 8 ∧
    epBusyCramer epWifiOut expNegQuad (14 / 25) ≤ 991 / (4 * 10 ^ 6) ∧
    epTwiceCramer epWifiOut expNegQuad (14 / 25) ≤ 19 / 62500 := by
  mkB0 hoB_0 ho2_0 epWifiOut, 0, 3 / 400, 3 / 400
  mkB1 hoB_1 ho2_1 epWifiOut_valid epWifiOut, 7 / 100, 49573 / 10 ^ 7, 6267 / 1250000,
    48873 / 10 ^ 7, 99913 / 10 ^ 5, 45793 / 50000, 88989 / 10 ^ 5, 45651 / 50000
  mkB1 hoB_2 ho2_2 epWifiOut_valid epWifiOut, 7 / 50, 15891 / (5 * 10 ^ 6), 6469 / (2 * 10 ^ 6),
    7693 / (25 * 10 ^ 5), 49913 / 50000, 83879 / 10 ^ 5, 79189 / 10 ^ 5, 83361 / 10 ^ 5
  mkB1 hoB_3 ho2_3 epWifiOut_valid epWifiOut, 21 / 100, 20473 / 10 ^ 7, 5259 / (25 * 10 ^ 5),
    2423 / 1250000, 49869 / 50000, 76821 / 10 ^ 5, 70469 / 10 ^ 5, 7611 / 10000
  mkB1 hoB_4 ho2_4 epWifiOut_valid epWifiOut, 7 / 25, 6629 / (5 * 10 ^ 6), 13821 / 10 ^ 7,
    1527 / 1250000, 99651 / 10 ^ 5, 70357 / 10 ^ 5, 62709 / 10 ^ 5, 6949 / 10000
  mkB1 hoB_5 ho2_5 epWifiOut_valid epWifiOut, 7 / 20, 17267 / (2 * 10 ^ 7), 2299 / (25 * 10 ^ 5),
    77021 / 10 ^ 8, 24891 / 25000, 64437 / 10 ^ 5, 13951 / 25000, 12689 / 20000
  mkB1 hoB_6 ho2_6 epWifiOut_valid epWifiOut, 21 / 50, 14143 / (25 * 10 ^ 6), 62197 / 10 ^ 8,
    4859 / 10 ^ 7, 99477 / 10 ^ 5, 11803 / 20000, 49659 / 10 ^ 5, 57927 / 10 ^ 5
  mkB1 hoB_7 ho2_7 epWifiOut_valid epWifiOut, 49 / 100, 583 / 1562500, 42937 / 10 ^ 8,
    15337 / (5 * 10 ^ 7), 9939 / 10000, 54049 / 10 ^ 5, 44191 / 10 ^ 5, 6611 / 12500
  mkB1 hoB_8 ho2_8 epWifiOut_valid epWifiOut, 14 / 25, 991 / (4 * 10 ^ 6), 19 / 62500,
    1211 / 6250000, 99303 / 10 ^ 5, 49501 / 10 ^ 5, 1573 / 4000, 1509 / 3125
  exact ⟨hoB_0, ho2_0, hoB_1, ho2_1, hoB_2, ho2_2, hoB_3, ho2_3, hoB_4, ho2_4, hoB_5, ho2_5, hoB_6, ho2_6, hoB_7, ho2_7, hoB_8, ho2_8⟩

private theorem wf_ls_spk_miss_le_hm_cramer :
    epBusyCramer epWifiStorm expNegQuad (0) ≤ 1 / 100 ∧
    epTwiceCramer epWifiStorm expNegQuad (0) ≤ 1 / 100 ∧
    epBusyCramer epWifiStorm expNegQuad (7 / 100) ≤ 10893 / (2 * 10 ^ 6) ∧
    epTwiceCramer epWifiStorm expNegQuad (7 / 100) ≤ 11093 / (2 * 10 ^ 6) ∧
    epBusyCramer epWifiStorm expNegQuad (7 / 50) ≤ 5711 / (2 * 10 ^ 6) ∧
    epTwiceCramer epWifiStorm expNegQuad (7 / 50) ≤ 5911 / (2 * 10 ^ 6) ∧
    epBusyCramer epWifiStorm expNegQuad (21 / 100) ≤ 7597 / (5 * 10 ^ 6) ∧
    epTwiceCramer epWifiStorm expNegQuad (21 / 100) ≤ 8097 / (5 * 10 ^ 6) ∧
    epBusyCramer epWifiStorm expNegQuad (7 / 25) ≤ 20533 / (25 * 10 ^ 6) ∧
    epTwiceCramer epWifiStorm expNegQuad (7 / 25) ≤ 23033 / (25 * 10 ^ 6) ∧
    epBusyCramer epWifiStorm expNegQuad (7 / 20) ≤ 45139 / 10 ^ 8 ∧
    epTwiceCramer epWifiStorm expNegQuad (7 / 20) ≤ 55139 / 10 ^ 8 ∧
    epBusyCramer epWifiStorm expNegQuad (21 / 50) ≤ 25219 / 10 ^ 8 ∧
    epTwiceCramer epWifiStorm expNegQuad (21 / 50) ≤ 35219 / 10 ^ 8 ∧
    epBusyCramer epWifiStorm expNegQuad (49 / 100) ≤ 14313 / 10 ^ 8 ∧
    epTwiceCramer epWifiStorm expNegQuad (49 / 100) ≤ 24313 / 10 ^ 8 ∧
    epBusyCramer epWifiStorm expNegQuad (14 / 25) ≤ 4121 / (5 * 10 ^ 7) ∧
    epTwiceCramer epWifiStorm expNegQuad (14 / 25) ≤ 9121 / (5 * 10 ^ 7) := by
  mkB0 hmB_0 hm2_0 epWifiStorm, 0, 1 / 100, 1 / 100
  mkB1 hmB_1 hm2_1 epWifiStorm_valid epWifiStorm, 7 / 100, 10893 / (2 * 10 ^ 6),
    11093 / (2 * 10 ^ 6), 26333 / (5 * 10 ^ 6), 49913 / 50000, 87547 / 10 ^ 5, 41973 / 50000,
    10867 / 12500
  mkB1 hmB_2 hm2_2 epWifiStorm_valid epWifiStorm, 7 / 50, 5711 / (2 * 10 ^ 6), 5911 / (2 * 10 ^ 6),
    13189 / (5 * 10 ^ 6), 99651 / 10 ^ 5, 19161 / 25000, 70469 / 10 ^ 5, 75579 / 10 ^ 5
  mkB1 hmB_3 hm2_3 epWifiStorm_valid epWifiStorm, 21 / 100, 7597 / (5 * 10 ^ 6),
    8097 / (5 * 10 ^ 6), 13227 / 10 ^ 7, 99477 / 10 ^ 5, 671 / 1000, 14789 / 25000, 13141 / 20000
  mkB1 hmB_4 hm2_4 epWifiStorm_valid epWifiStorm, 7 / 25, 20533 / (25 * 10 ^ 6),
    23033 / (25 * 10 ^ 6), 4151 / 6250000, 99303 / 10 ^ 5, 58743 / 10 ^ 5, 49659 / 10 ^ 5,
    57121 / 10 ^ 5
  mkB1 hmB_5 hm2_5 epWifiStorm_valid epWifiStorm, 7 / 20, 45139 / 10 ^ 8, 55139 / 10 ^ 8,
    33401 / 10 ^ 8, 99129 / 10 ^ 5, 12857 / 25000, 41687 / 10 ^ 5, 49659 / 10 ^ 5
  mkB1 hmB_6 hm2_6 epWifiStorm_valid epWifiStorm, 21 / 50, 25219 / 10 ^ 8, 35219 / 10 ^ 8,
    16827 / 10 ^ 8, 24739 / 25000, 45023 / 10 ^ 5, 6999 / 20000, 10793 / 25000
  mkB1 hmB_7 hm2_7 epWifiStorm_valid epWifiStorm, 49 / 100, 14313 / 10 ^ 8, 24313 / 10 ^ 8,
    84933 / 10 ^ 9, 98783 / 10 ^ 5, 39417 / 10 ^ 5, 14689 / 50000, 9383 / 25000
  mkB1 hmB_8 hm2_8 epWifiStorm_valid epWifiStorm, 14 / 25, 4121 / (5 * 10 ^ 7),
    9121 / (5 * 10 ^ 7), 8593 / (2 * 10 ^ 8), 9861 / 10000, 8627 / 25000, 24663 / 10 ^ 5,
    32629 / 10 ^ 5
  exact ⟨hmB_0, hm2_0, hmB_1, hm2_1, hmB_2, hm2_2, hmB_3, hm2_3, hmB_4, hm2_4, hmB_5, hm2_5, hmB_6, hm2_6, hmB_7, hm2_7, hmB_8, hm2_8⟩

private theorem wf_ls_spk_miss_le_hl_cramer :
    epBusyCramer epWifiBurst expNegQuad (0) ≤ 1 / 50 ∧
    epTwiceCramer epWifiBurst expNegQuad (0) ≤ 1 / 50 ∧
    epBusyCramer epWifiBurst expNegQuad (7 / 100) ≤ 12471 / (25 * 10 ^ 5) ∧
    epTwiceCramer epWifiBurst expNegQuad (7 / 100) ≤ 13471 / (25 * 10 ^ 5) ∧
    epBusyCramer epWifiBurst expNegQuad (7 / 50) ≤ 13151 / 10 ^ 7 ∧
    epTwiceCramer epWifiBurst expNegQuad (7 / 50) ≤ 17151 / 10 ^ 7 ∧
    epBusyCramer epWifiBurst expNegQuad (21 / 100) ≤ 9771 / (25 * 10 ^ 6) ∧
    epTwiceCramer epWifiBurst expNegQuad (21 / 100) ≤ 19771 / (25 * 10 ^ 6) ∧
    epBusyCramer epWifiBurst expNegQuad (7 / 25) ≤ 12377 / 10 ^ 8 ∧
    epTwiceCramer epWifiBurst expNegQuad (7 / 25) ≤ 52377 / 10 ^ 8 ∧
    epBusyCramer epWifiBurst expNegQuad (7 / 20) ≤ 40129 / 10 ^ 9 ∧
    epTwiceCramer epWifiBurst expNegQuad (7 / 20) ≤ 44013 / 10 ^ 8 ∧
    epBusyCramer epWifiBurst expNegQuad (21 / 50) ≤ 3119 / (25 * 10 ^ 7) ∧
    epTwiceCramer epWifiBurst expNegQuad (21 / 50) ≤ 1289 / 3125000 ∧
    epBusyCramer epWifiBurst expNegQuad (49 / 100) ≤ 34877 / 10 ^ 10 ∧
    epTwiceCramer epWifiBurst expNegQuad (49 / 100) ≤ 40349 / 10 ^ 8 ∧
    epBusyCramer epWifiBurst expNegQuad (14 / 25) ≤ 49293 / (5 * 10 ^ 10) ∧
    epTwiceCramer epWifiBurst expNegQuad (14 / 25) ≤ 40099 / 10 ^ 8 := by
  mkB0 hlB_0 hl2_0 epWifiBurst, 0, 1 / 50, 1 / 50
  mkB1 hlB_1 hl2_1 epWifiBurst_valid epWifiBurst, 7 / 100, 12471 / (25 * 10 ^ 5),
    13471 / (25 * 10 ^ 5), 10059 / (25 * 10 ^ 5), 99129 / 10 ^ 5, 72979 / 10 ^ 5, 12913 / 20000,
    70469 / 10 ^ 5
  mkB1 hlB_2 hl2_2 epWifiBurst_valid epWifiBurst, 7 / 50, 13151 / 10 ^ 7, 17151 / 10 ^ 7,
    36957 / (5 * 10 ^ 7), 49133 / 50000, 2663 / 5000, 41687 / 10 ^ 5, 49659 / 10 ^ 5
  mkB1 hlB_3 hl2_3 epWifiBurst_valid epWifiBurst, 21 / 100, 9771 / (25 * 10 ^ 6),
    19771 / (25 * 10 ^ 6), 1729 / (125 * 10 ^ 5), 9741 / 10000, 38869 / 10 ^ 5, 26917 / 10 ^ 5,
    6999 / 20000
  mkB1 hlB_4 hl2_4 epWifiBurst_valid epWifiBurst, 7 / 25, 12377 / 10 ^ 8, 52377 / 10 ^ 8,
    207 / 7812500, 96561 / 10 ^ 5, 28367 / 10 ^ 5, 8693 / 50000, 24663 / 10 ^ 5
  mkB1 hlB_5 hl2_5 epWifiBurst_valid epWifiBurst, 7 / 20, 40129 / 10 ^ 9, 44013 / 10 ^ 8,
    209 / (4 * 10 ^ 7), 2393 / 2500, 10353 / 50000, 5621 / 50000, 8693 / 50000
  mkB1 hlB_6 hl2_6 epWifiBurst_valid epWifiBurst, 21 / 50, 3119 / (25 * 10 ^ 7), 1289 / 3125000,
    10661 / 10 ^ 10, 47443 / 50000, 15119 / 10 ^ 5, 72851 / 10 ^ 6, 1533 / 12500
  mkB1 hlB_7 hl2_7 epWifiBurst_valid epWifiBurst, 49 / 100, 34877 / 10 ^ 10, 40349 / 10 ^ 8,
    22609 / 10 ^ 11, 94059 / 10 ^ 5, 1381 / 12500, 23701 / (5 * 10 ^ 5), 86621 / 10 ^ 6
  mkB1 hlB_8 hl2_8 epWifiBurst_valid epWifiBurst, 14 / 25, 49293 / (5 * 10 ^ 10), 40099 / 10 ^ 8,
    24967 / (5 * 10 ^ 11), 2331 / 2500, 4041 / 50000, 7757 / 250000, 61309 / 10 ^ 6
  exact ⟨hlB_0, hl2_0, hlB_1, hl2_1, hlB_2, hl2_2, hlB_3, hl2_3, hlB_4, hl2_4, hlB_5, hl2_5, hlB_6, hl2_6, hlB_7, hl2_7, hlB_8, hl2_8⟩

private abbrev wf_ls_spk_miss_le_uR : Fin 5 → ℝ := ![
    1 / 500, 1549 / (25 * 10 ^ 6), 19 / 10 ^ 7, 5967 / 10 ^ 11, 1007 / (5 * 10 ^ 11)]
private abbrev wf_ls_spk_miss_le_vR : Fin 5 → ℝ := ![
    1 / 100, 1319 / (5 * 10 ^ 5), 3321 / (5 * 10 ^ 6), 1683 / 10 ^ 7, 4297 / 10 ^ 8]
private abbrev wf_ls_spk_miss_le_rR : Fin 5 → ℝ := ![
    599 / 50000, 543 / (2 * 10 ^ 5), 1341 / (2 * 10 ^ 6), 339 / (2 * 10 ^ 6), 2163 / (5 * 10 ^ 7)]
private abbrev wf_ls_spk_miss_le_fL01 : Fin 5 → ℝ := ![139 / 10 ^ 5, 2113 / 10 ^ 6, 3251 / 10 ^ 6, 5081 / 10 ^ 6, 79 / 10000]
private abbrev wf_ls_spk_miss_le_fL02 : Fin 5 → ℝ := ![
    3103 / 10 ^ 7, 4357 / 10 ^ 7, 1571 / (25 * 10 ^ 5), 4631 / (5 * 10 ^ 6), 139 / 10 ^ 5]
private abbrev wf_ls_spk_miss_le_fL012 : Fin 5 → ℝ := ![
    1347 / (5 * 10 ^ 6), 2031 / (5 * 10 ^ 6), 6169 / 10 ^ 7, 9253 / 10 ^ 7, 139 / 10 ^ 5]
private abbrev wf_ls_spk_miss_le_fS01 : Fin 5 → ℝ := ![2043 / 10 ^ 6, 3439 / 10 ^ 6, 6111 / 10 ^ 6, 113 / 10000, 1 / 50]
private abbrev wf_ls_spk_miss_le_fS02 : Fin 5 → ℝ := ![
    5649 / 10 ^ 7, 6863 / 10 ^ 7, 2261 / (25 * 10 ^ 5), 1303 / 10 ^ 6, 2043 / 10 ^ 6]
private abbrev wf_ls_spk_miss_le_fo1 : Fin 5 → ℝ := ![
    1383 / 10 ^ 6, 263 / 125000, 647 / (2 * 10 ^ 5), 2507 / (5 * 10 ^ 5), 3 / 400]
private abbrev wf_ls_spk_miss_le_fo2 : Fin 5 → ℝ := ![
    19 / 62500, 2147 / (5 * 10 ^ 6), 311 / (5 * 10 ^ 5), 2299 / (25 * 10 ^ 5), 1383 / 10 ^ 6]
private abbrev wf_ls_spk_miss_le_fl1 : Fin 5 → ℝ := ![2619 / (5 * 10 ^ 6), 7909 / 10 ^ 7, 429 / 250000, 5389 / 10 ^ 6, 1 / 50]
private abbrev wf_ls_spk_miss_le_fl2 : Fin 5 → ℝ := ![
    401 / 10 ^ 6, 807 / (2 * 10 ^ 6), 33 / 80000, 2201 / (5 * 10 ^ 6), 2619 / (5 * 10 ^ 6)]

private theorem wf_ls_spk_miss_le_prep :
    (∀ k : Fin 5, min epLapHost.load (epLapHost.longer expNegQuad ((k.val :
    ℝ) * ((7 / 25) / 4))) ≤ wf_ls_spk_miss_le_uR k) ∧ (∀ k : Fin 5, scaledLonger 1 epWifiLink expNegQuad ((k.val :
    ℝ) * ((7 / 25) / 4)) ≤ wf_ls_spk_miss_le_vR k) ∧ (∀ k : Fin 5, abelConvAt wf_ls_spk_miss_le_uR wf_ls_spk_miss_le_vR k ≤ wf_ls_spk_miss_le_rR k) ∧ (∀ k :
    Fin 5,
    lossTwiceCramer expNegQuad epWifiOut epWifiStorm epWifiStorm epWifiBurst (max 0 (7 / 25 -
    (k.val : ℝ) * ((7 / 25) / 4))) ≤ wf_ls_spk_miss_le_fL01 k) ∧ (∀ k :
    Fin 5,
    lossTwiceCramer expNegQuad epWifiOut epWifiStorm epWifiStorm epWifiBurst (max 0 (2 *
    (7 / 25) - (k.val : ℝ) * ((7 / 25) / 4))) ≤ wf_ls_spk_miss_le_fL02 k) ∧ (∀ k :
    Fin 5, stormTwiceCramer expNegQuad epWifiStorm epWifiStorm (max 0 (7 / 25 - (k.val :
    ℝ) * ((7 / 25) / 4))) ≤ wf_ls_spk_miss_le_fS01 k) ∧ (∀ k :
    Fin 5, stormTwiceCramer expNegQuad epWifiStorm epWifiStorm (max 0 (2 * (7 / 25) - (k.val :
    ℝ) * ((7 / 25) / 4))) ≤ wf_ls_spk_miss_le_fS02 k) ∧ (∀ k : Fin 5, epTwiceCramer epWifiOut expNegQuad (max 0 (7 / 25 - (k.val :
    ℝ) * ((7 / 25) / 4))) ≤ wf_ls_spk_miss_le_fo1 k) ∧ (∀ k : Fin 5, epTwiceCramer epWifiOut expNegQuad (max 0 (2 * (7 / 25) - (k.val :
    ℝ) * ((7 / 25) / 4))) ≤ wf_ls_spk_miss_le_fo2 k) ∧ (∀ k : Fin 5, epTwiceCramer epWifiBurst expNegQuad (max 0 (7 / 25 - (k.val :
    ℝ) * ((7 / 25) / 4))) ≤ wf_ls_spk_miss_le_fl1 k) ∧ (∀ k : Fin 5, epTwiceCramer epWifiBurst expNegQuad (max 0 (2 * (7 / 25) - (k.val :
    ℝ) * ((7 / 25) / 4))) ≤ wf_ls_spk_miss_le_fl2 k) ∧ (∀ k :
    Fin 5,
    lossThreeCramer expNegQuad epWifiOut epWifiStorm epWifiStorm epWifiBurst (max 0 (7 / 25 -
    (k.val : ℝ) * ((7 / 25) / 4))) (max 0 (7 / 25 - (k.val :
    ℝ) * ((7 / 25) / 4))) (max 0 (2 * (7 / 25) - (k.val : ℝ) * ((7 / 25) / 4))) ≤ wf_ls_spk_miss_le_fL012 k) := by
  let uR : Fin 5 → ℝ := wf_ls_spk_miss_le_uR
  let vR : Fin 5 → ℝ := wf_ls_spk_miss_le_vR
  let rR : Fin 5 → ℝ := wf_ls_spk_miss_le_rR
  have huR : ∀ k : Fin 5, min epLapHost.load (epLapHost.longer expNegQuad ((k.val :
    ℝ) * ((7 / 25) / 4))) ≤ uR k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · ml0 epLapHost uR
    · ml1 epLapHost_valid epLapHost uR, 41687 / 10 ^ 5, 23151 / 50000
    · ml1 epLapHost_valid epLapHost uR, 8693 / 50000, 21443 / 10 ^ 5
    · ml1 epLapHost_valid epLapHost uR, 72851 / 10 ^ 6, 49763 / (5 * 10 ^ 5)
    · ml1 epLapHost_valid epLapHost uR, 7757 / 250000, 46599 / 10 ^ 6
  have hvR : ∀ k : Fin 5, scaledLonger 1 epWifiLink expNegQuad ((k.val :
    ℝ) * ((7 / 25) / 4)) ≤ vR k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · sl0 epWifiLink vR
    · sl1 epWifiLink_valid epWifiLink vR, 70469 / 10 ^ 5, 75579 / 10 ^ 5
    · sl1 epWifiLink_valid epWifiLink vR, 49659 / 10 ^ 5, 57121 / 10 ^ 5
    · sl1 epWifiLink_valid epWifiLink vR, 6999 / 20000, 10793 / 25000
    · sl1 epWifiLink_valid epWifiLink vR, 24663 / 10 ^ 5, 32629 / 10 ^ 5
  have hstepR : ∀ k : Fin 5, abelConvAt uR vR k ≤ rR k := by abel5 uR vR rR
  obtain ⟨hoB_0, ho2_0, hoB_1, ho2_1, hoB_2, ho2_2, hoB_3, ho2_3, hoB_4, ho2_4, hoB_5, ho2_5, hoB_6, ho2_6, hoB_7, ho2_7, hoB_8, ho2_8⟩ := wf_ls_spk_miss_le_ho_cramer
  obtain ⟨hmB_0, hm2_0, hmB_1, hm2_1, hmB_2, hm2_2, hmB_3, hm2_3, hmB_4, hm2_4, hmB_5, hm2_5, hmB_6, hm2_6, hmB_7, hm2_7, hmB_8, hm2_8⟩ := wf_ls_spk_miss_le_hm_cramer
  obtain ⟨hlB_0, hl2_0, hlB_1, hl2_1, hlB_2, hl2_2, hlB_3, hl2_3, hlB_4, hl2_4, hlB_5, hl2_5, hlB_6, hl2_6, hlB_7, hl2_7, hlB_8, hl2_8⟩ := wf_ls_spk_miss_le_hl_cramer
  mks2 hst2_0 hm2_0 hm2_0 epWifiStorm epWifiStorm, 1 / 50
  mks2 hst2_1 hm2_1 hm2_1 epWifiStorm epWifiStorm, 11293 / 10 ^ 6
  mks2 hst2_2 hm2_2 hm2_2 epWifiStorm epWifiStorm, 6111 / 10 ^ 6
  mks2 hst2_3 hm2_3 hm2_3 epWifiStorm epWifiStorm, 8597 / (25 * 10 ^ 5)
  mks2 hst2_4 hm2_4 hm2_4 epWifiStorm epWifiStorm, 20427 / 10 ^ 7
  mks2 hst2_5 hm2_5 hm2_5 epWifiStorm epWifiStorm, 3257 / (25 * 10 ^ 5)
  mks2 hst2_6 hm2_6 hm2_6 epWifiStorm epWifiStorm, 45219 / (5 * 10 ^ 7)
  mks2 hst2_7 hm2_7 hm2_7 epWifiStorm epWifiStorm, 34313 / (5 * 10 ^ 7)
  mks2 hst2_8 hm2_8 hm2_8 epWifiStorm epWifiStorm, 14121 / (25 * 10 ^ 6)
  mkl2 hlt2_0 epWifiStorm_valid epWifiStorm_valid epWifiBurst_valid ho2_0 hst2_0 hl2_0 epWifiOut
    epWifiStorm epWifiStorm epWifiBurst, 79 / 10000
  mkl2 hlt2_1 epWifiStorm_valid epWifiStorm_valid epWifiBurst_valid ho2_1 hst2_1 hl2_1 epWifiOut
    epWifiStorm epWifiStorm epWifiBurst, 10161 / (2 * 10 ^ 6)
  mkl2 hlt2_2 epWifiStorm_valid epWifiStorm_valid epWifiBurst_valid ho2_2 hst2_2 hl2_2 epWifiOut
    epWifiStorm epWifiStorm epWifiBurst, 3251 / 10 ^ 6
  mkl2 hlt2_3 epWifiStorm_valid epWifiStorm_valid epWifiBurst_valid ho2_3 hst2_3 hl2_3 epWifiOut
    epWifiStorm epWifiStorm epWifiBurst, 5281 / (25 * 10 ^ 5)
  mkl2 hlt2_4 epWifiStorm_valid epWifiStorm_valid epWifiBurst_valid ho2_4 hst2_4 hl2_4 epWifiOut
    epWifiStorm epWifiStorm epWifiBurst, 3473 / (25 * 10 ^ 5)
  mkl2 hlt2_5 epWifiStorm_valid epWifiStorm_valid epWifiBurst_valid ho2_5 hst2_5 hl2_5 epWifiOut
    epWifiStorm epWifiStorm epWifiBurst, 46309 / (5 * 10 ^ 7)
  mkl2 hlt2_6 epWifiStorm_valid epWifiStorm_valid epWifiBurst_valid ho2_6 hst2_6 hl2_6 epWifiOut
    epWifiStorm epWifiStorm epWifiBurst, 12567 / (2 * 10 ^ 7)
  mkl2 hlt2_7 epWifiStorm_valid epWifiStorm_valid epWifiBurst_valid ho2_7 hst2_7 hl2_7 epWifiOut
    epWifiStorm epWifiStorm epWifiBurst, 8713 / (2 * 10 ^ 7)
  mkl2 hlt2_8 epWifiStorm_valid epWifiStorm_valid epWifiBurst_valid ho2_8 hst2_8 hl2_8 epWifiOut
    epWifiStorm epWifiStorm epWifiBurst, 31023 / 10 ^ 8
  let fL01 : Fin 5 → ℝ := wf_ls_spk_miss_le_fL01
  let fL02 : Fin 5 → ℝ := wf_ls_spk_miss_le_fL02
  let fL012 : Fin 5 → ℝ := wf_ls_spk_miss_le_fL012
  let fS01 : Fin 5 → ℝ := wf_ls_spk_miss_le_fS01
  let fS02 : Fin 5 → ℝ := wf_ls_spk_miss_le_fS02
  let fo1 : Fin 5 → ℝ := wf_ls_spk_miss_le_fo1
  let fo2 : Fin 5 → ℝ := wf_ls_spk_miss_le_fo2
  let fl1 : Fin 5 → ℝ := wf_ls_spk_miss_le_fl1
  let fl2 : Fin 5 → ℝ := wf_ls_spk_miss_le_fl2
  have hfL01_ge : ∀ k :
    Fin 5,
    lossTwiceCramer expNegQuad epWifiOut epWifiStorm epWifiStorm epWifiBurst (max 0 (7 / 25 -
    (k.val : ℝ) * ((7 / 25) / 4))) ≤ fL01 k := by
    lk5_all fL01 hlt2_4 hlt2_3 hlt2_2 hlt2_1 hlt2_0
  have hfL02_ge : ∀ k :
    Fin 5,
    lossTwiceCramer expNegQuad epWifiOut epWifiStorm epWifiStorm epWifiBurst (max 0 (2 *
    (7 / 25) - (k.val : ℝ) * ((7 / 25) / 4))) ≤ fL02 k := by
    lk5_all fL02 hlt2_8 hlt2_7 hlt2_6 hlt2_5 hlt2_4
  have hfS01_ge : ∀ k :
    Fin 5, stormTwiceCramer expNegQuad epWifiStorm epWifiStorm (max 0 (7 / 25 - (k.val :
    ℝ) * ((7 / 25) / 4))) ≤ fS01 k := by
    lk5_all fS01 hst2_4 hst2_3 hst2_2 hst2_1 hst2_0
  have hfS02_ge : ∀ k :
    Fin 5, stormTwiceCramer expNegQuad epWifiStorm epWifiStorm (max 0 (2 * (7 / 25) - (k.val :
    ℝ) * ((7 / 25) / 4))) ≤ fS02 k := by
    lk5_all fS02 hst2_8 hst2_7 hst2_6 hst2_5 hst2_4
  have hfo1_ge : ∀ k : Fin 5, epTwiceCramer epWifiOut expNegQuad (max 0 (7 / 25 - (k.val :
    ℝ) * ((7 / 25) / 4))) ≤ fo1 k := by
    lk5_all fo1 ho2_4 ho2_3 ho2_2 ho2_1 ho2_0
  have hfo2_ge : ∀ k : Fin 5, epTwiceCramer epWifiOut expNegQuad (max 0 (2 * (7 / 25) - (k.val :
    ℝ) * ((7 / 25) / 4))) ≤ fo2 k := by
    lk5_all fo2 ho2_8 ho2_7 ho2_6 ho2_5 ho2_4
  have hfl1_ge : ∀ k : Fin 5, epTwiceCramer epWifiBurst expNegQuad (max 0 (7 / 25 - (k.val :
    ℝ) * ((7 / 25) / 4))) ≤ fl1 k := by
    lk5_all fl1 hl2_4 hl2_3 hl2_2 hl2_1 hl2_0
  have hfl2_ge : ∀ k : Fin 5, epTwiceCramer epWifiBurst expNegQuad (max 0 (2 * (7 / 25) - (k.val :
    ℝ) * ((7 / 25) / 4))) ≤ fl2 k := by
    lk5_all fl2 hl2_8 hl2_7 hl2_6 hl2_5 hl2_4
  have hfL012_ge : ∀ k :
    Fin 5,
    lossThreeCramer expNegQuad epWifiOut epWifiStorm epWifiStorm epWifiBurst (max 0 (7 / 25 -
    (k.val : ℝ) * ((7 / 25) / 4))) (max 0 (7 / 25 - (k.val :
    ℝ) * ((7 / 25) / 4))) (max 0 (2 * (7 / 25) - (k.val : ℝ) * ((7 / 25) / 4))) ≤ fL012 k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · have h1e : max 0 (7 / 25 - ((0 : Fin 5).val : ℝ) * ((7 / 25) / 4)) = 7 / 25 := by norm_num
      have h2e : max 0 (2 * (7 / 25) - ((0 : Fin 5).val : ℝ) * ((7 / 25) / 4)) = 14 / 25 := by
        norm_num
      rw [h1e, h2e]
      mk3 ho3 epWifiOut_valid ho2_8 hoB_8 hoB_4 epWifiOut, 13403 / (5 * 10 ^ 7)
      mk3 hm3 epWifiStorm_valid hm2_8 hmB_8 hmB_4 epWifiStorm, 99847 / 10 ^ 9
      mk3 hl3 epWifiBurst_valid hl2_8 hlB_8 hlB_4 epWifiBurst, 13937 / 10 ^ 9
      mks3 hs3 epWifiStorm_valid epWifiStorm_valid hst2_8 hm3 hm3 hm2_4 hm2_8 hm2_4 hm2_8
        epWifiStorm epWifiStorm, 1201 / (5 * 10 ^ 6)
      exact loss_three_le epWifiOut_valid epWifiStorm_valid epWifiStorm_valid epWifiBurst_valid
        (by norm_num) (by norm_num)
        (by norm_num) hlt2_8 ho3 hs3 hl3 ho2_4 ho2_8 ho2_4 hst2_4 hst2_8 hst2_4 hl2_4 hl2_8 hl2_4
        (by norm_num [epWifiOut, epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, fL012])
    · have h1e : max 0 (7 / 25 - ((1 : Fin 5).val : ℝ) * ((7 / 25) / 4)) = 21 / 100 := by norm_num
      have h2e : max 0 (2 * (7 / 25) - ((1 : Fin 5).val : ℝ) * ((7 / 25) / 4)) = 49 / 100 := by
        norm_num
      rw [h1e, h2e]
      mk3 ho3 epWifiOut_valid ho2_7 hoB_7 hoB_3 epWifiOut, 20213 / (5 * 10 ^ 7)
      mk3 hm3 epWifiStorm_valid hm2_7 hmB_7 hmB_3 epWifiStorm, 4363 / (25 * 10 ^ 6)
      mk3 hl3 epWifiBurst_valid hl2_7 hlB_7 hlB_3 epWifiBurst, 13561 / (5 * 10 ^ 8)
      mks3 hs3 epWifiStorm_valid epWifiStorm_valid hst2_7 hm3 hm3 hm2_3 hm2_7 hm2_3 hm2_7
        epWifiStorm epWifiStorm, 10467 / (25 * 10 ^ 6)
      exact loss_three_le epWifiOut_valid epWifiStorm_valid epWifiStorm_valid epWifiBurst_valid
        (by norm_num) (by norm_num)
        (by norm_num) hlt2_7 ho3 hs3 hl3 ho2_3 ho2_7 ho2_3 hst2_3 hst2_7 hst2_3 hl2_3 hl2_7 hl2_3
        (by norm_num [epWifiOut, epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, fL012])
    · have h1e : max 0 (7 / 25 - ((2 : Fin 5).val : ℝ) * ((7 / 25) / 4)) = 7 / 50 := by norm_num
      have h2e : max 0 (2 * (7 / 25) - ((2 : Fin 5).val : ℝ) * ((7 / 25) / 4)) = 21 / 50 := by
        norm_num
      rw [h1e, h2e]
      mk3 ho3 epWifiOut_valid ho2_6 hoB_6 hoB_2 epWifiOut, 30691 / (5 * 10 ^ 7)
      mk3 hm3 epWifiStorm_valid hm2_6 hmB_6 hmB_2 epWifiStorm, 3103 / 10 ^ 7
      mk3 hl3 epWifiBurst_valid hl2_6 hlB_6 hlB_2 epWifiBurst, 1827 / (25 * 10 ^ 6)
      mks3 hs3 epWifiStorm_valid epWifiStorm_valid hst2_6 hm3 hm3 hm2_2 hm2_6 hm2_2 hm2_6
        epWifiStorm epWifiStorm, 74587 / 10 ^ 8
      exact loss_three_le epWifiOut_valid epWifiStorm_valid epWifiStorm_valid epWifiBurst_valid
        (by norm_num) (by norm_num)
        (by norm_num) hlt2_6 ho3 hs3 hl3 ho2_2 ho2_6 ho2_2 hst2_2 hst2_6 hst2_2 hl2_2 hl2_6 hl2_2
        (by norm_num [epWifiOut, epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, fL012])
    · have h1e : max 0 (7 / 25 - ((3 : Fin 5).val : ℝ) * ((7 / 25) / 4)) = 7 / 100 := by norm_num
      have h2e : max 0 (2 * (7 / 25) - ((3 : Fin 5).val : ℝ) * ((7 / 25) / 4)) = 7 / 20 := by
        norm_num
      rw [h1e, h2e]
      mk3 ho3 epWifiOut_valid ho2_5 hoB_5 hoB_1 epWifiOut, 2299 / (25 * 10 ^ 5)
      mk3 hm3 epWifiStorm_valid hm2_5 hmB_5 hmB_1 epWifiStorm, 55139 / 10 ^ 8
      mk3 hl3 epWifiBurst_valid hl2_5 hlB_5 hlB_1 epWifiBurst, 24767 / 10 ^ 8
      mks3 hs3 epWifiStorm_valid epWifiStorm_valid hst2_5 hm3 hm3 hm2_1 hm2_5 hm2_1 hm2_5
        epWifiStorm epWifiStorm, 3257 / (25 * 10 ^ 5)
      exact loss_three_le epWifiOut_valid epWifiStorm_valid epWifiStorm_valid epWifiBurst_valid
        (by norm_num) (by norm_num)
        (by norm_num) hlt2_5 ho3 hs3 hl3 ho2_1 ho2_5 ho2_1 hst2_1 hst2_5 hst2_1 hl2_1 hl2_5 hl2_1
        (by norm_num [epWifiOut, epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, fL012])
    · have h1e : max 0 (7 / 25 - ((4 : Fin 5).val : ℝ) * ((7 / 25) / 4)) = 0 := by norm_num
      have h2e : max 0 (2 * (7 / 25) - ((4 : Fin 5).val : ℝ) * ((7 / 25) / 4)) = 7 / 25 := by
        norm_num
      rw [h1e, h2e]
      mk3 ho3 epWifiOut_valid ho2_4 hoB_4 hoB_0 epWifiOut, 13821 / 10 ^ 7
      mk3 hm3 epWifiStorm_valid hm2_4 hmB_4 hmB_0 epWifiStorm, 23033 / (25 * 10 ^ 6)
      mk3 hl3 epWifiBurst_valid hl2_4 hlB_4 hlB_0 epWifiBurst, 52377 / 10 ^ 8
      mks3 hs3 epWifiStorm_valid epWifiStorm_valid hst2_4 hm3 hm3 hm2_0 hm2_4 hm2_0 hm2_4
        epWifiStorm epWifiStorm, 20427 / 10 ^ 7
      exact loss_three_le epWifiOut_valid epWifiStorm_valid epWifiStorm_valid epWifiBurst_valid
        (by norm_num) (by norm_num)
        (by norm_num) hlt2_4 ho3 hs3 hl3 ho2_0 ho2_4 ho2_0 hst2_0 hst2_4 hst2_0 hl2_0 hl2_4 hl2_0
        (by norm_num [epWifiOut, epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, fL012])
  exact ⟨huR, hvR, hstepR, hfL01_ge, hfL02_ge, hfS01_ge, hfS02_ge, hfo1_ge, hfo2_ge, hfl1_ge, hfl2_ge, hfL012_ge⟩

private theorem wf_ls_spk_miss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {r : RegimeLayout} {s : Fin 2} {D : Ω → Draw (Fin 3) 2}
    (hD : Prior r.told (mkRegimeMember r) P D)
    (ep : DelayEpisodeSpecs r.told (mkRegimeMember r) 0 (r.told.host s))
    (spec : TwoPhaseLinkEpisodes r.told (mkRegimeMember r) 0 (r.told.host s))
    (jr : JitterExpRates r.told (mkRegimeMember r) 0 (r.told.host s))
    (hht : ep.hostTx = epLapHost) (hlp : ep.linkPause = epWifiLink)
    (hms : ep.mediumStorm = epWifiStorm) (hcs : ep.channelStorm = epWifiStorm)
    (hhr : ep.hostRx = epRtHost)
    (ho_eq : spec.outage = epWifiOut) (hm_eq : spec.medium = epWifiStorm)
    (hc_eq : spec.channel = epWifiStorm) (hb_eq : spec.burst = epWifiBurst)
    (htx : jr.txRate = 1000) (hown : jr.ownRate = 500) (hpkt : jr.pktRate = 500)
    (hrx : 1000 ≤ jr.rxRate) (hloss : (r.link 0 (r.told.host s)).loss = 1 / 100)
    (hrtt : (mkRegimeMember r).roundTrip 0 (r.told.host s) = 1 / 125)
    (hsc : (mkRegimeMember r).stormCoupling 0 (r.told.host s) = 1)
    (hcc : (mkRegimeMember r).channelCoupling 0 (r.told.host s) = 1)
    (hsf : (mkRegimeMember r).stormJitterFactor 0 (r.told.host s) = 1)
    (hcf : (mkRegimeMember r).channelJitterFactor 0 (r.told.host s) = 1)
    {ι : Type*} {st : ι → Time} {sq : ι → ℕ} {sym : Fin (4 + 2) → ι}
    {ℓ : Fin (4 + 2)} {att : ℕ → ι} {tCap : Time} {missed : Set Ω}
    (hsch :
      EvalLinkSchedule r s (piecewiseGrid5 ⟨58,
      by decide⟩) 3 (7 / 25) st sq sym ℓ att tCap D missed) :
    P missed ≤ ENNReal.ofReal (2689 / (5 * 10 ^ 6)) := by
  have hov : evalSpeakerOverhead r s ≤ 205 / 9600 := evalSpeakerOverhead_le r s
  let uR := wf_ls_spk_miss_le_uR
  let vR := wf_ls_spk_miss_le_vR
  let rR := wf_ls_spk_miss_le_rR
  let fL01 := wf_ls_spk_miss_le_fL01
  let fL02 := wf_ls_spk_miss_le_fL02
  let fL012 := wf_ls_spk_miss_le_fL012
  let fS01 := wf_ls_spk_miss_le_fS01
  let fS02 := wf_ls_spk_miss_le_fS02
  let fo1 := wf_ls_spk_miss_le_fo1
  let fo2 := wf_ls_spk_miss_le_fo2
  let fl1 := wf_ls_spk_miss_le_fl1
  let fl2 := wf_ls_spk_miss_le_fl2
  obtain ⟨huR, hvR, hstepR, hfL01_ge, hfL02_ge, hfS01_ge, hfS02_ge, hfo1_ge, hfo2_ge, hfl1_ge, hfl2_ge, hfL012_ge⟩ := wf_ls_spk_miss_le_prep
  exact
    evalK3_full_miss_le hD (ep) (spec) hsch (Dnet := 1207 / 1920)
      (by have hL : piecewiseGrid5 ⟨58, by decide⟩ = 13 / 20 := by norm_num [piecewiseGrid5]
          rw [hL]; linarith only [hov]) (by norm_num)
      (hDsym := (fun j' => wf_ls_s1_dsym hD ep jr hht hlp hms hcs hhr htx hown hpkt hrx hrtt hsc hcc hsf hcf
        _ _))
      (hD0 := (wf_ls_s1_d0 hD ep jr hht hlp hms hcs hhr htx hown hpkt hrx hrtt hsc hcc hsf hcf _ _))
      (hD1 := (wf_ls_s1_d1 hD ep jr hht hlp hms hcs hhr htx hown hpkt hrx hrtt hsc hcc hsf hcf _ _))
      (hD2 := (wf_ls_s1_d2 hD ep jr hht hlp hms hcs hhr htx hown hpkt hrx hrtt hsc hcc hsf hcf _ _))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (uR := uR) (vR := vR) (rR := rR) (fL01 := fL01) (fL02 := fL02) (fL012 := fL012)
      (fS01 := fS01) (fS02 := fS02) (fo1 := fo1) (fo2 := fo2) (fl1 := fl1) (fl2 := fl2)
      (by fin5_p uR) (by fin5_p vR) (by fin5_p vR) (by fin5_a vR) (by fin5_p rR)
      (by simpa [hht, hlp] using huR) (by simpa [hht, hlp] using hvR) hstepR
      (by norm_num [fL01]) (by fin5_m fL01) (by norm_num [fL01, ho_eq, hm_eq, hc_eq, hb_eq,
        epWifiOut, epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, lossOnceBound]) (by simpa [ho_eq, hm_eq, hc_eq,
        hb_eq] using hfL01_ge)
      (by norm_num [fL02]) (by fin5_m fL02) (by norm_num [fL02, ho_eq, hm_eq, hc_eq, hb_eq,
        epWifiOut, epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, lossOnceBound]) (by simpa [ho_eq, hm_eq, hc_eq,
        hb_eq] using hfL02_ge)
      (by norm_num [fL012]) (by fin5_m fL012) (by norm_num [fL012, ho_eq, hm_eq, hc_eq, hb_eq,
        epWifiOut, epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, lossOnceBound]) (by simpa [ho_eq, hm_eq, hc_eq,
        hb_eq] using hfL012_ge)
      (by norm_num [fS01]) (by fin5_m fS01) (by norm_num [fS01, ho_eq, hm_eq, hc_eq, hb_eq,
        epWifiOut, epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, lossOnceBound]) (by simpa [ho_eq, hm_eq, hc_eq,
        hb_eq] using hfS01_ge)
      (by norm_num [fS02]) (by fin5_m fS02) (by norm_num [fS02, ho_eq, hm_eq, hc_eq, hb_eq,
        epWifiOut, epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, lossOnceBound]) (by simpa [ho_eq, hm_eq, hc_eq,
        hb_eq] using hfS02_ge)
      (by norm_num [fo1]) (by fin5_m fo1) (by norm_num [fo1, ho_eq, hm_eq, hc_eq, hb_eq, epWifiOut,
        epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [ho_eq, hm_eq, hc_eq, hb_eq] using hfo1_ge)
      (by norm_num [fo2]) (by fin5_m fo2) (by norm_num [fo2, ho_eq, hm_eq, hc_eq, hb_eq, epWifiOut,
        epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [ho_eq, hm_eq, hc_eq, hb_eq] using hfo2_ge)
      (by norm_num [fl1]) (by fin5_m fl1) (by norm_num [fl1, ho_eq, hm_eq, hc_eq, hb_eq, epWifiOut,
        epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [ho_eq, hm_eq, hc_eq, hb_eq] using hfl1_ge)
      (by norm_num [fl2]) (by fin5_m fl2) (by norm_num [fl2, ho_eq, hm_eq, hc_eq, hb_eq, epWifiOut,
        epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [ho_eq, hm_eq, hc_eq, hb_eq] using hfl2_ge)
      (pL01 := 351 / 250000) (pL02 := 3129 / 10 ^ 7) (pL012 := 11 / 40000)
      (pS01 := 259 / 125000) (pS02 := 2841 / (5 * 10 ^ 6))
      (pL01D2 := 6151 / 10 ^ 8) (pL02D1 := 2781 / 10 ^ 9) (pL12D0 := 1309 / (5 * 10 ^ 8))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      (abelRelBound_fin5_le (by norm_num [rR, fL01, ho_eq, hm_eq, hc_eq, hb_eq, epWifiOut,
        epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]))
      (abelRelBound_fin5_le (by norm_num [rR, fL02, ho_eq, hm_eq, hc_eq, hb_eq, epWifiOut,
        epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]))
      (abelRelBound_fin5_le (by norm_num [rR, fL012, ho_eq, hm_eq, hc_eq, hb_eq, epWifiOut,
        epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]))
      (abelRelBound_fin5_le (by norm_num [rR, fS01, ho_eq, hm_eq, hc_eq, hb_eq, epWifiOut,
        epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]))
      (abelRelBound_fin5_le (by norm_num [rR, fS02, ho_eq, hm_eq, hc_eq, hb_eq, epWifiOut,
        epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]))
      (by
        have h1 := abelRelBound_fin5_le (pE := 609 / 25000) (r := rR) (f := fo1) (fTop :=
          epWifiOut.load) (q :=
          47013 / 10 ^ 9) (by norm_num [rR, fo1, epWifiOut, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        have h2 := abelRelBound_fin5_le (pE := min (609 / 25000) (259 / 125000)) (r := rR) (f :=
          fl1) (fTop := epWifiBurst.load) (q :=
          84949 / 10 ^ 10) (by norm_num [rR, fl1, epWifiBurst, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        rw [ho_eq, hm_eq, hc_eq, hb_eq]; norm_num [epWifiOut, epWifiStorm, epWifiStorm,
          epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
          lossOnceBound] at h1 h2 ⊢; linarith)
      (by
        have h1 := abelRelBound_fin5_le (pE := 1227 / 10 ^ 6) (r := rR) (f := fo2) (fTop :=
          epWifiOut.load) (q :=
          653 / (5 * 10 ^ 8)) (by norm_num [rR, fo2, epWifiOut, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        have h2 := abelRelBound_fin5_le (pE := min (1227 / 10 ^ 6) (2841 / (5 * 10 ^ 6))) (r :=
          rR) (f := fl2) (fTop := epWifiBurst.load) (q :=
          11069 / 10 ^ 10) (by norm_num [rR, fl2, epWifiBurst, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        rw [ho_eq, hm_eq, hc_eq, hb_eq]; norm_num [epWifiOut, epWifiStorm, epWifiStorm,
          epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
          lossOnceBound] at h1 h2 ⊢; linarith)
      (by
        have h1 := abelRelBound_fin5_le (pE := 9417 / 10 ^ 8) (r := rR) (f := fo1) (fTop :=
          epWifiOut.load) (q :=
          17657 / (25 * 10 ^ 9)) (by norm_num [rR, fo1, epWifiOut, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        have h2 := abelRelBound_fin5_le (pE := min (9417 / 10 ^ 8) (259 / 125000)) (r := rR) (f :=
          fl1) (fTop := epWifiBurst.load) (q :=
          9417 / (5 * 10 ^ 9)) (by norm_num [rR, fl1, epWifiBurst, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        rw [ho_eq, hm_eq, hc_eq, hb_eq]; norm_num [epWifiOut, epWifiStorm, epWifiStorm,
          epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
          lossOnceBound] at h1 h2 ⊢; linarith)
      (by rw [hloss, ho_eq, hm_eq, hc_eq, hb_eq]; norm_num [fecArqK3MissBound, epWifiOut,
        epWifiStorm, epWifiStorm, epWifiBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound])

/-- Certified `(4 + 2, 4)` MDS-FEC + `K = 3` ARQ per-speaker miss bounds for `wifi`
under `lipSyncWeights` at `piecewiseGrid5 ⟨58, _⟩ = 13 / 20` (`δ = 7 / 25`). -/
theorem wifi_lipSync_evalMiss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior wifi.told (mkRegimeMember wifi) P D)
    {ι₀ ι₁ : Type*} {st₀ : ι₀ → Time} {sq₀ : ι₀ → ℕ} {sym₀ : Fin (4 + 2) → ι₀}
    {ℓ₀ : Fin (4 + 2)} {att₀ : ℕ → ι₀} {tCap₀ : Time} {m₀ : Set Ω}
    {st₁ : ι₁ → Time} {sq₁ : ι₁ → ℕ} {sym₁ : Fin (4 + 2) → ι₁}
    {ℓ₁ : Fin (4 + 2)} {att₁ : ℕ → ι₁} {tCap₁ : Time} {m₁ : Set Ω}
    (hsch₀ :
      EvalLinkSchedule wifi 0 (piecewiseGrid5 ⟨58,
      by decide⟩) 3 (7 / 25) st₀ sq₀ sym₀ ℓ₀ att₀ tCap₀ D m₀)
    (hsch₁ :
      EvalLinkSchedule wifi 1 (piecewiseGrid5 ⟨58,
      by decide⟩) 3 (7 / 25) st₁ sq₁ sym₁ ℓ₁ att₁ tCap₁ D m₁) :
    P m₀ ≤ ENNReal.ofReal (2689 / (5 * 10 ^ 6)) ∧ P m₁ ≤ ENNReal.ofReal (2689 / (5 * 10 ^ 6)) :=
  ⟨wf_ls_spk_miss_le hD (wifi_delaySpecs 0) (wifi_linkEpisodes 0)
    (wifi_jitterRates 0) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by norm_num [wifi_jitterRates]) rfl rfl (by norm_num [mkRegimeMember, wifi, RegimeLayout.told,
    mkRegimeTold, offDiagonal]) (by norm_num [mkRegimeMember, wifi, RegimeLayout.told,
    mkRegimeTold, offDiagonal]) (by norm_num [mkRegimeMember, wifi, RegimeLayout.told,
    mkRegimeTold, offDiagonal]) (by norm_num [mkRegimeMember, wifi, RegimeLayout.told,
    mkRegimeTold, offDiagonal]) hsch₀,
   wf_ls_spk_miss_le hD (wifi_delaySpecs 1) (wifi_linkEpisodes 1)
     (wifi_jitterRates 1) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
     (by norm_num [wifi_jitterRates]) rfl rfl (by norm_num [mkRegimeMember, wifi,
     RegimeLayout.told, mkRegimeTold, offDiagonal]) (by norm_num [mkRegimeMember, wifi,
     RegimeLayout.told, mkRegimeTold, offDiagonal]) (by norm_num [mkRegimeMember, wifi,
     RegimeLayout.told, mkRegimeTold, offDiagonal]) (by norm_num [mkRegimeMember, wifi,
     RegimeLayout.told, mkRegimeTold, offDiagonal]) hsch₁⟩

/-- Certified `coupledObj` upper bound for `wifi` under `lipSyncWeights` on `piecewiseGrid5`
at `j = 58` (`L = 13 / 20`, `J ≤ 56854`), for constant-level and `coupledGridOpt`. -/
theorem wifi_lipSync_evalCoupledObj_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Dw : Ω → Draw (Fin 3) 2} (hD : Prior wifi.told (mkRegimeMember wifi) P Dw)
    {ι₀ ι₁ : Type*} {st₀ : ι₀ → Time} {sq₀ : ι₀ → ℕ} {sym₀ : Fin (4 + 2) → ι₀}
    {ℓ₀ : Fin (4 + 2)} {att₀ : ℕ → ι₀} {tCap₀ : Time} {m₀ : Set Ω}
    {st₁ : ι₁ → Time} {sq₁ : ι₁ → ℕ} {sym₁ : Fin (4 + 2) → ι₁}
    {ℓ₁ : Fin (4 + 2)} {att₁ : ℕ → ι₁} {tCap₁ : Time} {m₁ : Set Ω}
    (hsch₀ :
      EvalLinkSchedule wifi 0 (piecewiseGrid5 ⟨58,
      by decide⟩) 3 (7 / 25) st₀ sq₀ sym₀ ℓ₀ att₀ tCap₀ Dw m₀)
    (hsch₁ :
      EvalLinkSchedule wifi 1 (piecewiseGrid5 ⟨58,
      by decide⟩) 3 (7 / 25) st₁ sq₁ sym₁ ℓ₁ att₁ tCap₁ Dw m₁)
    {D : Fin 2 → ℝ → ℝ}
    (hD₀ : D 0 (piecewiseGrid5 ⟨58,
      by decide⟩) ≤ evalMissWeight wifi lipSyncWeights * (P m₀).toReal)
    (hD₁ : D 1 (piecewiseGrid5 ⟨58,
      by decide⟩) ≤ evalMissWeight wifi lipSyncWeights * (P m₁).toReal) :
    coupledObj 2 lipSyncWeights (1 / 20) D (fun _ => piecewiseGrid5 ⟨58, by decide⟩) ≤ 56854
    ∧ coupledObj 2 lipSyncWeights (1 / 20) D (coupledGridOpt lipSyncWeights
      (1 / 20) piecewiseGrid5 D) ≤ 56854 := by
  have _ := hD.prob
  obtain ⟨hm₀, hm₁⟩ := wifi_lipSync_evalMiss_le hD hsch₀ hsch₁
  exact evalCoupledObj_of_miss_le wifi lipSyncWeights ⟨58,
    by decide⟩ (by norm_num) (by norm_num) hm₀ hm₁ hD₀ hD₁
    (by rw [evalMissWeight_lipSync]; norm_num [Optimal.V2.levelPenalty, lipSyncWeights,
    piecewiseGrid5])

/-- Certified `(4 + 2, 4)` MDS-FEC + `K = 3` ARQ per-speaker miss bounds for `hybridWiredWifi`
under `lipSyncWeights` at `piecewiseGrid5 ⟨58, _⟩ = 13 / 20` (`δ = 7 / 25`). -/
theorem hybridWiredWifi_lipSync_evalMiss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior hybridWiredWifi.told (mkRegimeMember hybridWiredWifi) P D)
    {ι₀ ι₁ : Type*} {st₀ : ι₀ → Time} {sq₀ : ι₀ → ℕ} {sym₀ : Fin (4 + 2) → ι₀}
    {ℓ₀ : Fin (4 + 2)} {att₀ : ℕ → ι₀} {tCap₀ : Time} {m₀ : Set Ω}
    {st₁ : ι₁ → Time} {sq₁ : ι₁ → ℕ} {sym₁ : Fin (4 + 2) → ι₁}
    {ℓ₁ : Fin (4 + 2)} {att₁ : ℕ → ι₁} {tCap₁ : Time} {m₁ : Set Ω}
    (hsch₀ :
      EvalLinkSchedule hybridWiredWifi 0 (piecewiseGrid5 ⟨58,
      by decide⟩) 3 (7 / 25) st₀ sq₀ sym₀ ℓ₀ att₀ tCap₀ D m₀)
    (hsch₁ :
      EvalLinkSchedule hybridWiredWifi 1 (piecewiseGrid5 ⟨58,
      by decide⟩) 3 (7 / 25) st₁ sq₁ sym₁ ℓ₁ att₁ tCap₁ D m₁) :
    P m₀ ≤ ENNReal.ofReal (2689 / (5 * 10 ^ 6)) ∧ P m₁ ≤ ENNReal.ofReal (2689 / (5 * 10 ^ 6)) :=
  ⟨wf_ls_spk_miss_le hD (hybrid_delaySpecs 0) (hybrid_linkEpisodes 0)
    (hybrid_jitterRates 0) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by norm_num [hybrid_jitterRates]) rfl rfl (by norm_num [mkRegimeMember, hybridWiredWifi,
    RegimeLayout.told, mkRegimeTold, fromHost]) (by norm_num [mkRegimeMember, hybridWiredWifi,
    RegimeLayout.told, mkRegimeTold, incidentTo]) (by norm_num [mkRegimeMember, hybridWiredWifi,
    RegimeLayout.told, mkRegimeTold, fromHost]) (by norm_num [mkRegimeMember, hybridWiredWifi,
    RegimeLayout.told, mkRegimeTold, incidentTo]) hsch₀,
   wf_ls_spk_miss_le hD (hybrid_delaySpecs 1) (hybrid_linkEpisodes 1)
     (hybrid_jitterRates 1) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
     (by norm_num [hybrid_jitterRates]) rfl rfl (by norm_num [mkRegimeMember, hybridWiredWifi,
     RegimeLayout.told, mkRegimeTold, fromHost]) (by norm_num [mkRegimeMember, hybridWiredWifi,
     RegimeLayout.told, mkRegimeTold, incidentTo]) (by norm_num [mkRegimeMember, hybridWiredWifi,
     RegimeLayout.told, mkRegimeTold, fromHost]) (by norm_num [mkRegimeMember, hybridWiredWifi,
     RegimeLayout.told, mkRegimeTold, incidentTo]) hsch₁⟩

/-- Certified `coupledObj` upper bound for `hybridWiredWifi` under `lipSyncWeights` on
  `piecewiseGrid5`
at `j = 58` (`L = 13 / 20`, `J ≤ 56854`), for constant-level and `coupledGridOpt`. -/
theorem hybridWiredWifi_lipSync_evalCoupledObj_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Dw : Ω → Draw (Fin 3) 2} (hD :
      Prior hybridWiredWifi.told (mkRegimeMember hybridWiredWifi) P Dw)
    {ι₀ ι₁ : Type*} {st₀ : ι₀ → Time} {sq₀ : ι₀ → ℕ} {sym₀ : Fin (4 + 2) → ι₀}
    {ℓ₀ : Fin (4 + 2)} {att₀ : ℕ → ι₀} {tCap₀ : Time} {m₀ : Set Ω}
    {st₁ : ι₁ → Time} {sq₁ : ι₁ → ℕ} {sym₁ : Fin (4 + 2) → ι₁}
    {ℓ₁ : Fin (4 + 2)} {att₁ : ℕ → ι₁} {tCap₁ : Time} {m₁ : Set Ω}
    (hsch₀ :
      EvalLinkSchedule hybridWiredWifi 0 (piecewiseGrid5 ⟨58,
      by decide⟩) 3 (7 / 25) st₀ sq₀ sym₀ ℓ₀ att₀ tCap₀ Dw m₀)
    (hsch₁ :
      EvalLinkSchedule hybridWiredWifi 1 (piecewiseGrid5 ⟨58,
      by decide⟩) 3 (7 / 25) st₁ sq₁ sym₁ ℓ₁ att₁ tCap₁ Dw m₁)
    {D : Fin 2 → ℝ → ℝ}
    (hD₀ : D 0 (piecewiseGrid5 ⟨58,
      by decide⟩) ≤ evalMissWeight hybridWiredWifi lipSyncWeights * (P m₀).toReal)
    (hD₁ : D 1 (piecewiseGrid5 ⟨58,
      by decide⟩) ≤ evalMissWeight hybridWiredWifi lipSyncWeights * (P m₁).toReal) :
    coupledObj 2 lipSyncWeights (1 / 20) D (fun _ => piecewiseGrid5 ⟨58, by decide⟩) ≤ 56854
    ∧ coupledObj 2 lipSyncWeights (1 / 20) D (coupledGridOpt lipSyncWeights
      (1 / 20) piecewiseGrid5 D) ≤ 56854 := by
  have _ := hD.prob
  obtain ⟨hm₀, hm₁⟩ := hybridWiredWifi_lipSync_evalMiss_le hD hsch₀ hsch₁
  exact evalCoupledObj_of_miss_le hybridWiredWifi lipSyncWeights ⟨58,
    by decide⟩ (by norm_num) (by norm_num) hm₀ hm₁ hD₀ hD₁
    (by rw [evalMissWeight_lipSync]; norm_num [Optimal.V2.levelPenalty, lipSyncWeights,
    piecewiseGrid5])


private def cl_ll_s1_dsym_u₁ : Fin 7 → ℝ := ![
    1 / 500, 2233 / (5 * 10 ^ 20), 667 / (5 * 10 ^ 27), 2859 / 10 ^ 33, 241 / (2 * 10 ^ 35),
    687 / (25 * 10 ^ 37), 29 / (15625 * 10 ^ 35)]

private def cl_ll_s1_dsym_v₂ : Fin 7 → ℝ := ![
    1 / 100, 141 / (5 * 10 ^ 10), 1967 / 10 ^ 17, 157 / (625 * 10 ^ 17), 2341 / 10 ^ 24,
    103 / (125 * 10 ^ 23), 1459 / (2 * 10 ^ 28)]

private def cl_ll_s1_dsym_u₂ : Fin 7 → ℝ := ![
    599 / 50000, 2001 / 10 ^ 8, 283 / (5 * 10 ^ 13), 837 / (2 * 10 ^ 19), 7361 / 10 ^ 24,
    1291 / 10 ^ 26, 8929 / 10 ^ 29]

private def cl_ll_s1_dsym_v₃ : Fin 7 → ℝ := ![
    17 / 500, 1241 / (2 * 10 ^ 5), 1379 / 10 ^ 6, 3181 / 10 ^ 7, 7679 / 10 ^ 8,
    487 / (25 * 10 ^ 6), 5187 / 10 ^ 9]

private def cl_ll_s1_dsym_u₃ : Fin 7 → ℝ := ![
    2279 / 50000, 3279 / (5 * 10 ^ 5), 719 / (5 * 10 ^ 5), 331 / 10 ^ 6, 7971 / 10 ^ 8,
    1009 / (5 * 10 ^ 7), 67 / (125 * 10 ^ 5)]

private def cl_ll_s1_dsym_v₄ : Fin 7 → ℝ := ![
    7 / 250, 4973 / 10 ^ 7, 353 / (25 * 10 ^ 6), 5467 / 10 ^ 10, 2691 / 10 ^ 11, 1543 / 10 ^ 12,
    1003 / 10 ^ 13]

private def cl_ll_s1_dsym_u₄ : Fin 7 → ℝ := ![
    7231 / 10 ^ 5, 4063 / (5 * 10 ^ 5), 323 / (2 * 10 ^ 5), 3657 / 10 ^ 7, 4371 / (5 * 10 ^ 7),
    11 / (5 * 10 ^ 5), 581 / 10 ^ 8]

private def cl_ll_s1_dsym_v₅ : Fin 7 → ℝ := ![
    1 / 120000, 1811 / 10 ^ 47, 4053 / (5 * 10 ^ 55), 101 / 10 ^ 59, 3303 / 10 ^ 64,
    6503 / 10 ^ 67, 499 / (125 * 10 ^ 66)]

private theorem cl_ll_s1_dsym_hu₁ : ∀ k : Fin 7,
    min epLapHost.load (epLapHost.longer expNegQuad ((k.val : ℝ) * (1248097 / 1555200)))
      ≤ cl_ll_s1_dsym_u₁ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ml0 epLapHost cl_ll_s1_dsym_u₁
  · ml1 epLapHost_valid epLapHost cl_ll_s1_dsym_u₁, 4047 / (2 * 10 ^ 7), 133 / 312500
  · ml1 epLapHost_valid epLapHost cl_ll_s1_dsym_u₁, 25931 / 10 ^ 10, 59659 / 10 ^ 10
  · ml1 epLapHost_valid epLapHost cl_ll_s1_dsym_u₁, 547 / (3125 * 10 ^ 6), 20621 / (5 * 10 ^ 10)
  · ml1 epLapHost_valid epLapHost cl_ll_s1_dsym_u₁, 24989 / 10 ^ 12, 29753 / (5 * 10 ^ 11)
  · ml1 epLapHost_valid epLapHost cl_ll_s1_dsym_u₁, 54489 / 10 ^ 13, 6527 / (5 * 10 ^ 11)
  · ml1 epLapHost_valid epLapHost cl_ll_s1_dsym_u₁, 39 / (25 * 10 ^ 9), 7503 / (2 * 10 ^ 12)

private theorem cl_ll_s1_dsym_hv₂ : ∀ k : Fin 7,
    scaledLonger 1 epWifiLink expNegQuad ((k.val : ℝ) * (1248097 / 1555200))
      ≤ cl_ll_s1_dsym_v₂ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epWifiLink cl_ll_s1_dsym_v₂
  · sl1 epWifiLink_valid epWifiLink cl_ll_s1_dsym_v₂, 4769 / 250000, 8211 / (2 * 10 ^ 5)
  · sl1 epWifiLink_valid epWifiLink cl_ll_s1_dsym_v₂, 9097 / (125 * 10 ^ 5), 1487 / 625000
  · sl1 epWifiLink_valid epWifiLink cl_ll_s1_dsym_v₂, 263 / 3906250, 201 / 781250
  · sl1 epWifiLink_valid epWifiLink cl_ll_s1_dsym_v₂, 11029 / 10 ^ 9, 45177 / 10 ^ 9
  · sl1 epWifiLink_valid epWifiLink cl_ll_s1_dsym_v₂, 25931 / 10 ^ 10, 11029 / 10 ^ 9
  · sl1 epWifiLink_valid epWifiLink cl_ll_s1_dsym_v₂, 77827 / 10 ^ 11, 33871 / 10 ^ 10

private theorem cl_ll_s1_dsym_hv₃ : ∀ k : Fin 7,
    scaledLonger 1 epClustMed expNegQuad ((k.val : ℝ) * (1248097 / 1555200))
      ≤ cl_ll_s1_dsym_v₃ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epClustMed cl_ll_s1_dsym_v₃
  · sl2 epClustMed_valid epClustMed cl_ll_s1_dsym_v₃, 4047 / (2 * 10 ^ 7), 16737 / 25000, 37379 / 50000
  · sl2 epClustMed_valid epClustMed cl_ll_s1_dsym_v₃, 25931 / 10 ^ 10, 2241 / 5000, 3493 / 6250
  · sl2 epClustMed_valid epClustMed cl_ll_s1_dsym_v₃, 547 / (3125 * 10 ^ 6), 30007 / 10 ^ 5, 41781 / 10 ^ 5
  · sl2 epClustMed_valid epClustMed cl_ll_s1_dsym_v₃, 24989 / 10 ^ 12, 10047 / 50000, 6247 / 20000
  · sl2 epClustMed_valid epClustMed cl_ll_s1_dsym_v₃, 54489 / 10 ^ 13, 1683 / 12500, 23353 / 10 ^ 5
  · sl2 epClustMed_valid epClustMed cl_ll_s1_dsym_v₃, 39 / (25 * 10 ^ 9), 90339 / 10 ^ 6, 2183 / 12500

private theorem cl_ll_s1_dsym_hv₄ : ∀ k : Fin 7,
    scaledLonger (1 / 5 : ℝ) epClustChan expNegQuad ((k.val : ℝ) * (1248097 / 1555200))
      ≤ cl_ll_s1_dsym_v₄ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epClustChan cl_ll_s1_dsym_v₄
  · sl2 epClustChan_valid epClustChan cl_ll_s1_dsym_v₄, 4047 / (2 * 10 ^ 7), 36673 / 10 ^ 5, 9713 / 20000
  · sl2 epClustChan_valid epClustChan cl_ll_s1_dsym_v₄, 25931 / 10 ^ 10, 1683 / 12500, 23589 / 10 ^ 5
  · sl2 epClustChan_valid epClustChan cl_ll_s1_dsym_v₄, 547 / (3125 * 10 ^ 6), 24961 / (5 * 10 ^ 5), 459 / 4000
  · sl2 epClustChan_valid epClustChan cl_ll_s1_dsym_v₄, 24989 / 10 ^ 12, 4769 / 250000, 5617 / 10 ^ 5
  · sl2 epClustChan_valid epClustChan cl_ll_s1_dsym_v₄, 54489 / 10 ^ 13, 19169 / (25 * 10 ^ 5), 27887 / 10 ^ 6
  · sl2 epClustChan_valid epClustChan cl_ll_s1_dsym_v₄, 39 / (25 * 10 ^ 9), 32807 / 10 ^ 7, 14161 / 10 ^ 6

private theorem cl_ll_s1_dsym_hv₅ : ∀ k : Fin 7,
    scaledLonger 1 epRtHost expNegQuad ((k.val : ℝ) * (1248097 / 1555200))
      ≤ cl_ll_s1_dsym_v₅ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epRtHost cl_ll_s1_dsym_v₅
  · sl1 epRtHost_valid epRtHost cl_ll_s1_dsym_v₅, 5371 / (25 * 10 ^ 12), 1251 / (125 * 10 ^ 10)
  · sl1 epRtHost_valid epRtHost cl_ll_s1_dsym_v₅, 1757 / 10 ^ 15, 16567 / (2 * 10 ^ 15)
  · sl1 epRtHost_valid epRtHost cl_ll_s1_dsym_v₅, 5219 / (5 * 10 ^ 16), 247 / (5 * 10 ^ 14)
  · sl1 epRtHost_valid epRtHost cl_ll_s1_dsym_v₅, 3509 / (25 * 10 ^ 16), 66557 / 10 ^ 18
  · sl1 epRtHost_valid epRtHost cl_ll_s1_dsym_v₅, 14783 / (5 * 10 ^ 18), 3509 / (25 * 10 ^ 16)
  · sl1 epRtHost_valid epRtHost cl_ll_s1_dsym_v₅, 16551 / (2 * 10 ^ 19), 9829 / (25 * 10 ^ 17)

private theorem cl_ll_s1_dsym {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior clusteredWifi.told (mkRegimeMember clusteredWifi) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember clusteredWifi) (D ω) 0
        (clusteredWifi.told.host s) t q (9559 / 1920 - 4 / 125)} ≤ ENNReal.ofReal (3021 / (5 * 10 ^ 8)) :=
          by
  have hne : (0 : Fin 3) ≠ clusteredWifi.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember clusteredWifi).roundTrip 0 (clusteredWifi.told.host s) = 1 / 125 := by
    fin_cases s <;> rfl
  have hsc : (mkRegimeMember clusteredWifi).stormCoupling 0 (clusteredWifi.told.host s) = 1 := by
    fin_cases s <;> norm_num [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
      offDiagonal]
  have hcc :
    (mkRegimeMember clusteredWifi).channelCoupling 0 (clusteredWifi.told.host s) = 1 / 5 := by
    fin_cases s <;> norm_num [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
      offDiagonal]
  have hsf : (mkRegimeMember clusteredWifi).stormJitterFactor 0 (clusteredWifi.told.host s) = 2 :=
    by
    fin_cases s <;> norm_num [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
      offDiagonal]
  have hcf :
    (mkRegimeMember clusteredWifi).channelJitterFactor 0 (clusteredWifi.told.host s) = 2 := by
    fin_cases s <;> norm_num [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
      offDiagonal]
  have hu₁ : ∀ k :
    Fin 7,
    min (clust_delaySpecs s).hostTx.load ((clust_delaySpecs s).hostTx.longer expNegQuad ((k.val :
    ℝ) * (1248097 / 1555200))) ≤ cl_ll_s1_dsym_u₁ k := by
    dsimp only [clust_delaySpecs]; exact cl_ll_s1_dsym_hu₁
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (clust_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (1248097 / 1555200)) ≤ cl_ll_s1_dsym_v₂ k := by
    dsimp only [clust_delaySpecs]; exact cl_ll_s1_dsym_hv₂
  have hv₃ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember clusteredWifi).stormCoupling 0 (clusteredWifi.told.host s))
    (clust_delaySpecs s).mediumStorm expNegQuad ((k.val : ℝ) * (1248097 / 1555200)) ≤ cl_ll_s1_dsym_v₃ k := by
    rw [hsc]; dsimp only [clust_delaySpecs]; exact cl_ll_s1_dsym_hv₃
  have hv₄ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember clusteredWifi).channelCoupling 0 (clusteredWifi.told.host s))
    (clust_delaySpecs s).channelStorm expNegQuad ((k.val : ℝ) * (1248097 / 1555200)) ≤ cl_ll_s1_dsym_v₄ k := by
    rw [hcc]; dsimp only [clust_delaySpecs]; exact cl_ll_s1_dsym_hv₄
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (clust_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (1248097 / 1555200)) ≤ cl_ll_s1_dsym_v₅ k := by
    dsimp only [clust_delaySpecs]; exact cl_ll_s1_dsym_hv₅
  have hstep2 : ∀ k : Fin 7, abelConvAt cl_ll_s1_dsym_u₁ cl_ll_s1_dsym_v₂ k ≤ cl_ll_s1_dsym_u₂ k := by abel7 cl_ll_s1_dsym_u₁ cl_ll_s1_dsym_v₂ cl_ll_s1_dsym_u₂
  have hstep3 : ∀ k : Fin 7, abelConvAt cl_ll_s1_dsym_u₂ cl_ll_s1_dsym_v₃ k ≤ cl_ll_s1_dsym_u₃ k := by abel7 cl_ll_s1_dsym_u₂ cl_ll_s1_dsym_v₃ cl_ll_s1_dsym_u₃
  have hstep4 : ∀ k : Fin 7, abelConvAt cl_ll_s1_dsym_u₃ cl_ll_s1_dsym_v₄ k ≤ cl_ll_s1_dsym_u₄ k := by abel7 cl_ll_s1_dsym_u₃ cl_ll_s1_dsym_v₄ cl_ll_s1_dsym_u₄
  have hstep5 : abelConvAt cl_ll_s1_dsym_u₄ cl_ll_s1_dsym_v₅ (Fin.last 6) ≤ 5811 / 10 ^ 9 :=
    abelConvAt_last_fin7 (by norm_num [cl_ll_s1_dsym_u₄, cl_ll_s1_dsym_v₅])
  mkj hj00 clust_jitterRates, clust_jitterRates s, 1, 450, 10 / 81, 27651 / 10 ^ 9, 1933 / 10 ^ 19
  mkj hj10 clust_jitterRates, clust_jitterRates s, 3, 475 / 3, 10 / 81, 537 / 62500,
    563 / (25 * 10 ^ 8)
  mkj hj01 clust_jitterRates, clust_jitterRates s, 3, 475 / 3, 10 / 81, 537 / 62500,
    563 / (25 * 10 ^ 8)
  mkj hj11 clust_jitterRates, clust_jitterRates s, 5, 90, 10 / 81, 7833 / 125000, 2271 / 10 ^ 7
  exact obsDelay6_fullStorm_le hD hne (clust_delaySpecs s) (clust_jitterRates s)
    (h := 1248097 / 1555200) (B_jit := 10 / 81) (q_ep := 5811 / 10 ^ 9) (q_jit :=
      1151 / (5 * 10 ^ 9))
    (θ₀₀ := 450) (θ₁₀ := 475 / 3) (θ₀₁ := 475 / 3) (θ₁₁ := 90)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p cl_ll_s1_dsym_u₁) (by fin7_p cl_ll_s1_dsym_v₂) (by fin7_p cl_ll_s1_dsym_v₂) (by fin7_a cl_ll_s1_dsym_v₂) (by fin7_p cl_ll_s1_dsym_u₂)
    (by fin7_p cl_ll_s1_dsym_v₃) (by fin7_p cl_ll_s1_dsym_v₃) (by fin7_a cl_ll_s1_dsym_v₃) (by fin7_p cl_ll_s1_dsym_u₃)
    (by fin7_p cl_ll_s1_dsym_v₄) (by fin7_p cl_ll_s1_dsym_v₄) (by fin7_a cl_ll_s1_dsym_v₄) (by fin7_p cl_ll_s1_dsym_u₄)
    (by fin7_p cl_ll_s1_dsym_v₅) (by fin7_p cl_ll_s1_dsym_v₅) (by fin7_a cl_ll_s1_dsym_v₅)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₃ hstep3 hv₄ hstep4 hv₅ hstep5
    (by norm_num [clust_jitterRates]) (by rw [hsf]; norm_num [clust_jitterRates])
    (by rw [hcf]; norm_num [clust_jitterRates]) (by rw [hsf, hcf]; norm_num [clust_jitterRates])
    (by
      rw [hsf, hcf]; norm_num only
      have hlm : (clust_delaySpecs s).mediumStorm.load = 17 / 500 := by
        norm_num [clust_delaySpecs, epClustMed, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      have hlc : (clust_delaySpecs s).channelStorm.load = 7 / 250 := by
        norm_num [clust_delaySpecs, epClustChan, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      rw [hlm, hlc]; linarith [hj00, hj10, hj01, hj11])
    (by norm_num) t q

private def cl_ll_s1_d0_u₁ : Fin 7 → ℝ := ![
    1 / 500, 1919 / (5 * 10 ^ 20), 1127 / 10 ^ 28, 601 / (25 * 10 ^ 31), 1011 / 10 ^ 36,
    2303 / 10 ^ 39, 311 / (2 * 10 ^ 40)]

private def cl_ll_s1_d0_v₂ : Fin 7 → ℝ := ![
    1 / 100, 2581 / 10 ^ 12, 1723 / 10 ^ 17, 1079 / (5 * 10 ^ 20), 1993 / 10 ^ 24, 6979 / 10 ^ 27,
    6161 / 10 ^ 29]

private def cl_ll_s1_d0_u₂ : Fin 7 → ℝ := ![
    599 / 50000, 2001 / 10 ^ 8, 259 / (5 * 10 ^ 13), 1831 / (5 * 10 ^ 19), 3153 / (5 * 10 ^ 23),
    137 / (125 * 10 ^ 23), 1509 / (2 * 10 ^ 28)]

private def cl_ll_s1_d0_v₃ : Fin 7 → ℝ := ![
    17 / 500, 96 / 15625, 169 / 125000, 3093 / 10 ^ 7, 3703 / (5 * 10 ^ 7), 373 / (2 * 10 ^ 7),
    4931 / 10 ^ 9]

private def cl_ll_s1_d0_u₃ : Fin 7 → ℝ := ![
    2279 / 50000, 3249 / (5 * 10 ^ 5), 141 / 10 ^ 5, 3219 / 10 ^ 7, 769 / 10 ^ 7,
    483 / (25 * 10 ^ 6), 5097 / 10 ^ 9]

private def cl_ll_s1_d0_v₄ : Fin 7 → ℝ := ![
    7 / 250, 971 / (2 * 10 ^ 6), 1351 / 10 ^ 8, 5147 / 10 ^ 10, 1247 / (5 * 10 ^ 10),
    141 / 10 ^ 11, 9041 / 10 ^ 14]

private def cl_ll_s1_d0_u₄ : Fin 7 → ℝ := ![
    7231 / 10 ^ 5, 1007 / 125000, 317 / (2 * 10 ^ 5), 3559 / 10 ^ 7, 8441 / 10 ^ 8,
    527 / (25 * 10 ^ 6), 691 / (125 * 10 ^ 6)]

private def cl_ll_s1_d0_v₅ : Fin 7 → ℝ := ![
    1 / 120000, 303 / (2 * 10 ^ 46), 1693 / (25 * 10 ^ 54), 8433 / 10 ^ 61, 2759 / 10 ^ 64,
    543 / 10 ^ 66, 3333 / 10 ^ 69]

private theorem cl_ll_s1_d0_hu₁ : ∀ k : Fin 7,
    min epLapHost.load (epLapHost.longer expNegQuad ((k.val : ℝ) * (39313879 / 48672000)))
      ≤ cl_ll_s1_d0_u₁ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ml0 epLapHost cl_ll_s1_d0_u₁
  · ml1 epLapHost_valid epLapHost cl_ll_s1_d0_u₁, 4869 / (25 * 10 ^ 6), 41017 / 10 ^ 8
  · ml1 epLapHost_valid epLapHost cl_ll_s1_d0_u₁, 3107 / (125 * 10 ^ 7), 28607 / (5 * 10 ^ 9)
  · ml1 epLapHost_valid epLapHost cl_ll_s1_d0_u₁, 419 / (25 * 10 ^ 8), 79 / (2 * 10 ^ 8)
  · ml1 epLapHost_valid epLapHost cl_ll_s1_d0_u₁, 11957 / (5 * 10 ^ 11), 89 / (15625 * 10 ^ 5)
  · ml1 epLapHost_valid epLapHost cl_ll_s1_d0_u₁, 13033 / (25 * 10 ^ 11), 3123 / (25 * 10 ^ 10)
  · ml1 epLapHost_valid epLapHost cl_ll_s1_d0_u₁, 7461 / (5 * 10 ^ 12), 3589 / 10 ^ 12

private theorem cl_ll_s1_d0_hv₂ : ∀ k : Fin 7,
    scaledLonger 1 epWifiLink expNegQuad ((k.val : ℝ) * (39313879 / 48672000))
      ≤ cl_ll_s1_d0_v₂ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epWifiLink cl_ll_s1_d0_v₂
  · sl1 epWifiLink_valid epWifiLink cl_ll_s1_d0_v₂, 18617 / 10 ^ 6, 20117 / (5 * 10 ^ 5)
  · sl1 epWifiLink_valid epWifiLink cl_ll_s1_d0_v₂, 14043 / (2 * 10 ^ 7), 11513 / (5 * 10 ^ 6)
  · sl1 epWifiLink_valid epWifiLink cl_ll_s1_d0_v₂, 32353 / (5 * 10 ^ 8), 24773 / 10 ^ 8
  · sl1 epWifiLink_valid epWifiLink cl_ll_s1_d0_v₂, 10581 / 10 ^ 9, 21699 / (5 * 10 ^ 8)
  · sl1 epWifiLink_valid epWifiLink cl_ll_s1_d0_v₂, 3107 / (125 * 10 ^ 7), 10581 / 10 ^ 9
  · sl1 epWifiLink_valid epWifiLink cl_ll_s1_d0_v₂, 37279 / (5 * 10 ^ 10), 4059 / (125 * 10 ^ 7)

private theorem cl_ll_s1_d0_hv₃ : ∀ k : Fin 7,
    scaledLonger 1 epClustMed expNegQuad ((k.val : ℝ) * (39313879 / 48672000))
      ≤ cl_ll_s1_d0_v₃ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epClustMed cl_ll_s1_d0_v₃
  · sl2 epClustMed_valid epClustMed cl_ll_s1_d0_v₃, 4869 / (25 * 10 ^ 6), 33387 / 50000, 74617 / 10 ^ 5
  · sl2 epClustMed_valid epClustMed cl_ll_s1_d0_v₃, 3107 / (125 * 10 ^ 7), 44587 / 10 ^ 5, 55677 / 10 ^ 5
  · sl2 epClustMed_valid epClustMed cl_ll_s1_d0_v₃, 419 / (25 * 10 ^ 8), 14887 / 50000, 8309 / 20000
  · sl2 epClustMed_valid epClustMed cl_ll_s1_d0_v₃, 11957 / (5 * 10 ^ 11), 9943 / 50000, 31001 / 10 ^ 5
  · sl2 epClustMed_valid epClustMed cl_ll_s1_d0_v₃, 13033 / (25 * 10 ^ 11), 1329 / 10000, 11567 / 50000
  · sl2 epClustMed_valid epClustMed cl_ll_s1_d0_v₃, 7461 / (5 * 10 ^ 12), 88953 / 10 ^ 6, 4317 / 25000

private theorem cl_ll_s1_d0_hv₄ : ∀ k : Fin 7,
    scaledLonger (1 / 5 : ℝ) epClustChan expNegQuad ((k.val : ℝ) * (39313879 / 48672000))
      ≤ cl_ll_s1_d0_v₄ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epClustChan cl_ll_s1_d0_v₄
  · sl2 epClustChan_valid epClustChan cl_ll_s1_d0_v₄, 4869 / (25 * 10 ^ 6), 7287 / 20000, 24169 / 50000
  · sl2 epClustChan_valid epClustChan cl_ll_s1_d0_v₄, 3107 / (125 * 10 ^ 7), 1329 / 10000, 23369 / 10 ^ 5
  · sl2 epClustChan_valid epClustChan cl_ll_s1_d0_v₄, 419 / (25 * 10 ^ 8), 48979 / 10 ^ 6, 2829 / 25000
  · sl2 epClustChan_valid epClustChan cl_ll_s1_d0_v₄, 11957 / (5 * 10 ^ 11), 18617 / 10 ^ 6, 13787 / 250000
  · sl2 epClustChan_valid epClustChan cl_ll_s1_d0_v₄, 13033 / (25 * 10 ^ 11), 1863 / 250000, 27271 / 10 ^ 6
  · sl2 epClustChan_valid epClustChan cl_ll_s1_d0_v₄, 7461 / (5 * 10 ^ 12), 3973 / 1250000, 69 / 5000

private theorem cl_ll_s1_d0_hv₅ : ∀ k : Fin 7,
    scaledLonger 1 epRtHost expNegQuad ((k.val : ℝ) * (39313879 / 48672000))
      ≤ cl_ll_s1_d0_v₅ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epRtHost cl_ll_s1_d0_v₅
  · sl1 epRtHost_valid epRtHost cl_ll_s1_d0_v₅, 20547 / 10 ^ 14, 23931 / (25 * 10 ^ 12)
  · sl1 epRtHost_valid epRtHost cl_ll_s1_d0_v₅, 8399 / (5 * 10 ^ 15), 79203 / 10 ^ 16
  · sl1 epRtHost_valid epRtHost cl_ll_s1_d0_v₅, 99779 / 10 ^ 18, 11807 / (25 * 10 ^ 15)
  · sl1 epRtHost_valid epRtHost cl_ll_s1_d0_v₅, 6709 / (5 * 10 ^ 17), 63627 / 10 ^ 18
  · sl1 epRtHost_valid epRtHost cl_ll_s1_d0_v₅, 14131 / (5 * 10 ^ 18), 6709 / (5 * 10 ^ 17)
  · sl1 epRtHost_valid epRtHost cl_ll_s1_d0_v₅, 15821 / (2 * 10 ^ 19), 37583 / 10 ^ 19

private theorem cl_ll_s1_d0 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior clusteredWifi.told (mkRegimeMember clusteredWifi) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember clusteredWifi) (D ω) 0
        (clusteredWifi.told.host s) t q (9559 / 1920)} ≤ ENNReal.ofReal (5743 / 10 ^ 9) := by
  have hne : (0 : Fin 3) ≠ clusteredWifi.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember clusteredWifi).roundTrip 0 (clusteredWifi.told.host s) = 1 / 125 := by
    fin_cases s <;> rfl
  have hsc : (mkRegimeMember clusteredWifi).stormCoupling 0 (clusteredWifi.told.host s) = 1 := by
    fin_cases s <;> norm_num [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
      offDiagonal]
  have hcc :
    (mkRegimeMember clusteredWifi).channelCoupling 0 (clusteredWifi.told.host s) = 1 / 5 := by
    fin_cases s <;> norm_num [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
      offDiagonal]
  have hsf : (mkRegimeMember clusteredWifi).stormJitterFactor 0 (clusteredWifi.told.host s) = 2 :=
    by
    fin_cases s <;> norm_num [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
      offDiagonal]
  have hcf :
    (mkRegimeMember clusteredWifi).channelJitterFactor 0 (clusteredWifi.told.host s) = 2 := by
    fin_cases s <;> norm_num [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
      offDiagonal]
  have hu₁ : ∀ k :
    Fin 7,
    min (clust_delaySpecs s).hostTx.load ((clust_delaySpecs s).hostTx.longer expNegQuad ((k.val :
    ℝ) * (39313879 / 48672000))) ≤ cl_ll_s1_d0_u₁ k := by
    dsimp only [clust_delaySpecs]; exact cl_ll_s1_d0_hu₁
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (clust_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (39313879 / 48672000)) ≤ cl_ll_s1_d0_v₂ k := by
    dsimp only [clust_delaySpecs]; exact cl_ll_s1_d0_hv₂
  have hv₃ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember clusteredWifi).stormCoupling 0 (clusteredWifi.told.host s))
    (clust_delaySpecs s).mediumStorm expNegQuad ((k.val : ℝ) * (39313879 / 48672000)) ≤ cl_ll_s1_d0_v₃ k := by
    rw [hsc]; dsimp only [clust_delaySpecs]; exact cl_ll_s1_d0_hv₃
  have hv₄ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember clusteredWifi).channelCoupling 0 (clusteredWifi.told.host s))
    (clust_delaySpecs s).channelStorm expNegQuad ((k.val : ℝ) * (39313879 / 48672000)) ≤ cl_ll_s1_d0_v₄ k := by
    rw [hcc]; dsimp only [clust_delaySpecs]; exact cl_ll_s1_d0_hv₄
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (clust_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (39313879 / 48672000)) ≤ cl_ll_s1_d0_v₅ k := by
    dsimp only [clust_delaySpecs]; exact cl_ll_s1_d0_hv₅
  have hstep2 : ∀ k : Fin 7, abelConvAt cl_ll_s1_d0_u₁ cl_ll_s1_d0_v₂ k ≤ cl_ll_s1_d0_u₂ k := by abel7 cl_ll_s1_d0_u₁ cl_ll_s1_d0_v₂ cl_ll_s1_d0_u₂
  have hstep3 : ∀ k : Fin 7, abelConvAt cl_ll_s1_d0_u₂ cl_ll_s1_d0_v₃ k ≤ cl_ll_s1_d0_u₃ k := by abel7 cl_ll_s1_d0_u₂ cl_ll_s1_d0_v₃ cl_ll_s1_d0_u₃
  have hstep4 : ∀ k : Fin 7, abelConvAt cl_ll_s1_d0_u₃ cl_ll_s1_d0_v₄ k ≤ cl_ll_s1_d0_u₄ k := by abel7 cl_ll_s1_d0_u₃ cl_ll_s1_d0_v₄ cl_ll_s1_d0_u₄
  have hstep5 : abelConvAt cl_ll_s1_d0_u₄ cl_ll_s1_d0_v₅ (Fin.last 6) ≤ 5529 / 10 ^ 9 :=
    abelConvAt_last_fin7 (by norm_num [cl_ll_s1_d0_u₄, cl_ll_s1_d0_v₅])
  mkj hj00 clust_jitterRates, clust_jitterRates s, 1, 450, 21 / 169, 5309 / (2 * 10 ^ 8),
    821 / (5 * 10 ^ 18)
  mkj hj10 clust_jitterRates, clust_jitterRates s, 3, 475 / 3, 21 / 169, 41767 / (5 * 10 ^ 6),
    503 / (25 * 10 ^ 8)
  mkj hj01 clust_jitterRates, clust_jitterRates s, 3, 475 / 3, 21 / 169, 41767 / (5 * 10 ^ 6),
    503 / (25 * 10 ^ 8)
  mkj hj11 clust_jitterRates, clust_jitterRates s, 5, 90, 21 / 169, 61559 / 10 ^ 6,
    423 / (2 * 10 ^ 6)
  exact obsDelay6_fullStorm_le hD hne (clust_delaySpecs s) (clust_jitterRates s)
    (h := 39313879 / 48672000) (B_jit := 21 / 169) (q_ep := 5529 / 10 ^ 9) (q_jit := 2139 / 10 ^ 10)
    (θ₀₀ := 450) (θ₁₀ := 475 / 3) (θ₀₁ := 475 / 3) (θ₁₁ := 90)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p cl_ll_s1_d0_u₁) (by fin7_p cl_ll_s1_d0_v₂) (by fin7_p cl_ll_s1_d0_v₂) (by fin7_a cl_ll_s1_d0_v₂) (by fin7_p cl_ll_s1_d0_u₂)
    (by fin7_p cl_ll_s1_d0_v₃) (by fin7_p cl_ll_s1_d0_v₃) (by fin7_a cl_ll_s1_d0_v₃) (by fin7_p cl_ll_s1_d0_u₃)
    (by fin7_p cl_ll_s1_d0_v₄) (by fin7_p cl_ll_s1_d0_v₄) (by fin7_a cl_ll_s1_d0_v₄) (by fin7_p cl_ll_s1_d0_u₄)
    (by fin7_p cl_ll_s1_d0_v₅) (by fin7_p cl_ll_s1_d0_v₅) (by fin7_a cl_ll_s1_d0_v₅)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₃ hstep3 hv₄ hstep4 hv₅ hstep5
    (by norm_num [clust_jitterRates]) (by rw [hsf]; norm_num [clust_jitterRates])
    (by rw [hcf]; norm_num [clust_jitterRates]) (by rw [hsf, hcf]; norm_num [clust_jitterRates])
    (by
      rw [hsf, hcf]; norm_num only
      have hlm : (clust_delaySpecs s).mediumStorm.load = 17 / 500 := by
        norm_num [clust_delaySpecs, epClustMed, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      have hlc : (clust_delaySpecs s).channelStorm.load = 7 / 250 := by
        norm_num [clust_delaySpecs, epClustChan, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      rw [hlm, hlc]; linarith [hj00, hj10, hj01, hj11])
    (by norm_num) t q

private def cl_ll_s1_d1_u₁ : Fin 7 → ℝ := ![
    1 / 500, 357 / 10 ^ 16, 4489 / 10 ^ 24, 89 / (625 * 10 ^ 24), 7143 / 10 ^ 32,
    359 / (2 * 10 ^ 33), 129 / 10 ^ 35]

private def cl_ll_s1_d1_v₂ : Fin 7 → ℝ := ![
    1 / 100, 341 / 10 ^ 9, 763 / (2 * 10 ^ 13), 2071 / 10 ^ 17, 4063 / 10 ^ 20, 2173 / 10 ^ 22,
    2491 / 10 ^ 24]

private def cl_ll_s1_d1_u₂ : Fin 7 → ℝ := ![
    599 / 50000, 407 / (2 * 10 ^ 7), 7201 / 10 ^ 13, 9697 / 10 ^ 17, 8197 / 10 ^ 20,
    1491 / (5 * 10 ^ 21), 2921 / 10 ^ 24]

private def cl_ll_s1_d1_v₃ : Fin 7 → ℝ := ![
    17 / 500, 207 / 20000, 3763 / 10 ^ 6, 1389 / 10 ^ 6, 5211 / 10 ^ 7, 997 / (5 * 10 ^ 6),
    7787 / 10 ^ 8]

private def cl_ll_s1_d1_u₃ : Fin 7 → ℝ := ![
    2279 / 50000, 533 / 50000, 3843 / 10 ^ 6, 709 / (5 * 10 ^ 5), 1329 / (25 * 10 ^ 5),
    2033 / 10 ^ 7, 3967 / (5 * 10 ^ 7)]

private def cl_ll_s1_d1_v₄ : Fin 7 → ℝ := ![
    7 / 250, 349 / (2 * 10 ^ 5), 297 / (2 * 10 ^ 6), 359 / (25 * 10 ^ 6), 1599 / 10 ^ 9,
    503 / (25 * 10 ^ 8), 277 / 10 ^ 10]

private def cl_ll_s1_d1_u₄ : Fin 7 → ℝ := ![
    7231 / 10 ^ 5, 1331 / 10 ^ 5, 4237 / 10 ^ 6, 1517 / 10 ^ 6, 5637 / 10 ^ 7, 537 / (25 * 10 ^ 5),
    209 / (25 * 10 ^ 5)]

private def cl_ll_s1_d1_v₅ : Fin 7 → ℝ := ![
    1 / 120000, 1367 / 10 ^ 42, 3379 / (5 * 10 ^ 50), 8689 / 10 ^ 56, 1443 / (5 * 10 ^ 58),
    2867 / (5 * 10 ^ 61), 1771 / (5 * 10 ^ 63)]

private theorem cl_ll_s1_d1_hu₁ : ∀ k : Fin 7,
    min epLapHost.load (epLapHost.longer expNegQuad ((k.val : ℝ) * (13679399 / 25632000)))
      ≤ cl_ll_s1_d1_u₁ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ml0 epLapHost cl_ll_s1_d1_u₁
  · ml1 epLapHost_valid epLapHost cl_ll_s1_d1_u₁, 9783 / (5 * 10 ^ 6), 18523 / (5 * 10 ^ 6)
  · ml1 epLapHost_valid epLapHost cl_ll_s1_d1_u₁, 1423 / (4 * 10 ^ 7), 78471 / 10 ^ 9
  · ml1 epLapHost_valid epLapHost cl_ll_s1_d1_u₁, 26359 / 10 ^ 10, 30317 / (5 * 10 ^ 9)
  · ml1 epLapHost_valid epLapHost cl_ll_s1_d1_u₁, 39213 / 10 ^ 11, 4593 / (5 * 10 ^ 9)
  · ml1 epLapHost_valid epLapHost cl_ll_s1_d1_u₁, 43747 / (5 * 10 ^ 11), 20703 / 10 ^ 11
  · ml1 epLapHost_valid epLapHost cl_ll_s1_d1_u₁, 25417 / 10 ^ 12, 60523 / 10 ^ 12

private theorem cl_ll_s1_d1_hv₂ : ∀ k : Fin 7,
    scaledLonger 1 epWifiLink expNegQuad ((k.val : ℝ) * (13679399 / 25632000))
      ≤ cl_ll_s1_d1_v₂ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epWifiLink cl_ll_s1_d1_v₂
  · sl1 epWifiLink_valid epWifiLink cl_ll_s1_d1_v₂, 34897 / (5 * 10 ^ 5), 1481 / 12500
  · sl1 epWifiLink_valid epWifiLink cl_ll_s1_d1_v₂, 58023 / 10 ^ 7, 15023 / 10 ^ 6
  · sl1 epWifiLink_valid epWifiLink cl_ll_s1_d1_v₂, 73791 / 10 ^ 8, 4819 / (2 * 10 ^ 6)
  · sl1 epWifiLink_valid epWifiLink cl_ll_s1_d1_v₂, 13983 / 10 ^ 8, 25711 / (5 * 10 ^ 7)
  · sl1 epWifiLink_valid epWifiLink cl_ll_s1_d1_v₂, 1423 / (4 * 10 ^ 7), 13983 / 10 ^ 8
  · sl1 epWifiLink_valid epWifiLink cl_ll_s1_d1_v₂, 11207 / 10 ^ 9, 9177 / (2 * 10 ^ 8)

private theorem cl_ll_s1_d1_hv₃ : ∀ k : Fin 7,
    scaledLonger 1 epClustMed expNegQuad ((k.val : ℝ) * (13679399 / 25632000))
      ≤ cl_ll_s1_d1_v₃ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epClustMed cl_ll_s1_d1_v₃
  · sl2 epClustMed_valid epClustMed cl_ll_s1_d1_v₃, 9783 / (5 * 10 ^ 6), 3829 / 5000, 82411 / 10 ^ 5
  · sl2 epClustMed_valid epClustMed cl_ll_s1_d1_v₃, 1423 / (4 * 10 ^ 7), 11729 / 20000, 13583 / 20000
  · sl2 epClustMed_valid epClustMed cl_ll_s1_d1_v₃, 26359 / 10 ^ 10, 4491 / 10000, 55969 / 10 ^ 5
  · sl2 epClustMed_valid epClustMed cl_ll_s1_d1_v₃, 39213 / 10 ^ 11, 4299 / 12500, 11531 / 25000
  · sl2 epClustMed_valid epClustMed cl_ll_s1_d1_v₃, 43747 / (5 * 10 ^ 11), 26339 / 10 ^ 5, 38011 / 10 ^ 5
  · sl2 epClustMed_valid epClustMed cl_ll_s1_d1_v₃, 25417 / 10 ^ 12, 10087 / 50000, 15663 / 50000

private theorem cl_ll_s1_d1_hv₄ : ∀ k : Fin 7,
    scaledLonger (1 / 5 : ℝ) epClustChan expNegQuad ((k.val : ℝ) * (13679399 / 25632000))
      ≤ cl_ll_s1_d1_v₄ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epClustChan cl_ll_s1_d1_v₄
  · sl2 epClustChan_valid epClustChan cl_ll_s1_d1_v₄, 9783 / (5 * 10 ^ 6), 1283 / 2500, 61859 / 10 ^ 5
  · sl2 epClustChan_valid epClustChan cl_ll_s1_d1_v₄, 1423 / (4 * 10 ^ 7), 26339 / 10 ^ 5, 19133 / 50000
  · sl2 epClustChan_valid epClustChan cl_ll_s1_d1_v₄, 26359 / 10 ^ 10, 13531 / 10 ^ 5, 11837 / 50000
  · sl2 epClustChan_valid epClustChan cl_ll_s1_d1_v₄, 39213 / 10 ^ 11, 34897 / (5 * 10 ^ 5), 2931 / 20000
  · sl2 epClustChan_valid epClustChan cl_ll_s1_d1_v₄, 43747 / (5 * 10 ^ 11), 9089 / 250000, 284 / 3125
  · sl2 epClustChan_valid epClustChan cl_ll_s1_d1_v₄, 25417 / 10 ^ 12, 2407 / 125000, 56569 / 10 ^ 6

private theorem cl_ll_s1_d1_hv₅ : ∀ k : Fin 7,
    scaledLonger 1 epRtHost expNegQuad ((k.val : ℝ) * (13679399 / 25632000))
      ≤ cl_ll_s1_d1_v₅ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epRtHost cl_ll_s1_d1_v₅
  · sl1 epRtHost_valid epRtHost cl_ll_s1_d1_v₅, 35623 / 10 ^ 13, 16379 / 10 ^ 12
  · sl1 epRtHost_valid epRtHost cl_ll_s1_d1_v₅, 29859 / 10 ^ 15, 6997 / (5 * 10 ^ 13)
  · sl1 epRtHost_valid epRtHost cl_ll_s1_d1_v₅, 8939 / (5 * 10 ^ 15), 84287 / 10 ^ 16
  · sl1 epRtHost_valid epRtHost cl_ll_s1_d1_v₅, 24133 / 10 ^ 17, 2853 / (25 * 10 ^ 14)
  · sl1 epRtHost_valid epRtHost cl_ll_s1_d1_v₅, 50951 / 10 ^ 18, 24133 / 10 ^ 17
  · sl1 epRtHost_valid epRtHost cl_ll_s1_d1_v₅, 14283 / 10 ^ 18, 4233 / (625 * 10 ^ 14)

private theorem cl_ll_s1_d1 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior clusteredWifi.told (mkRegimeMember clusteredWifi) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember clusteredWifi) (D ω) 0
        (clusteredWifi.told.host s) t q (9559 / 1920 - 8 / 5)} ≤ ENNReal.ofReal (4181 / (5 * 10 ^ 7)) := by
  have hne : (0 : Fin 3) ≠ clusteredWifi.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember clusteredWifi).roundTrip 0 (clusteredWifi.told.host s) = 1 / 125 := by
    fin_cases s <;> rfl
  have hsc : (mkRegimeMember clusteredWifi).stormCoupling 0 (clusteredWifi.told.host s) = 1 := by
    fin_cases s <;> norm_num [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
      offDiagonal]
  have hcc :
    (mkRegimeMember clusteredWifi).channelCoupling 0 (clusteredWifi.told.host s) = 1 / 5 := by
    fin_cases s <;> norm_num [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
      offDiagonal]
  have hsf : (mkRegimeMember clusteredWifi).stormJitterFactor 0 (clusteredWifi.told.host s) = 2 :=
    by
    fin_cases s <;> norm_num [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
      offDiagonal]
  have hcf :
    (mkRegimeMember clusteredWifi).channelJitterFactor 0 (clusteredWifi.told.host s) = 2 := by
    fin_cases s <;> norm_num [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
      offDiagonal]
  have hu₁ : ∀ k :
    Fin 7,
    min (clust_delaySpecs s).hostTx.load ((clust_delaySpecs s).hostTx.longer expNegQuad ((k.val :
    ℝ) * (13679399 / 25632000))) ≤ cl_ll_s1_d1_u₁ k := by
    dsimp only [clust_delaySpecs]; exact cl_ll_s1_d1_hu₁
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (clust_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (13679399 / 25632000)) ≤ cl_ll_s1_d1_v₂ k := by
    dsimp only [clust_delaySpecs]; exact cl_ll_s1_d1_hv₂
  have hv₃ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember clusteredWifi).stormCoupling 0 (clusteredWifi.told.host s))
    (clust_delaySpecs s).mediumStorm expNegQuad ((k.val : ℝ) * (13679399 / 25632000)) ≤ cl_ll_s1_d1_v₃ k := by
    rw [hsc]; dsimp only [clust_delaySpecs]; exact cl_ll_s1_d1_hv₃
  have hv₄ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember clusteredWifi).channelCoupling 0 (clusteredWifi.told.host s))
    (clust_delaySpecs s).channelStorm expNegQuad ((k.val : ℝ) * (13679399 / 25632000)) ≤ cl_ll_s1_d1_v₄ k := by
    rw [hcc]; dsimp only [clust_delaySpecs]; exact cl_ll_s1_d1_hv₄
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (clust_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (13679399 / 25632000)) ≤ cl_ll_s1_d1_v₅ k := by
    dsimp only [clust_delaySpecs]; exact cl_ll_s1_d1_hv₅
  have hstep2 : ∀ k : Fin 7, abelConvAt cl_ll_s1_d1_u₁ cl_ll_s1_d1_v₂ k ≤ cl_ll_s1_d1_u₂ k := by abel7 cl_ll_s1_d1_u₁ cl_ll_s1_d1_v₂ cl_ll_s1_d1_u₂
  have hstep3 : ∀ k : Fin 7, abelConvAt cl_ll_s1_d1_u₂ cl_ll_s1_d1_v₃ k ≤ cl_ll_s1_d1_u₃ k := by abel7 cl_ll_s1_d1_u₂ cl_ll_s1_d1_v₃ cl_ll_s1_d1_u₃
  have hstep4 : ∀ k : Fin 7, abelConvAt cl_ll_s1_d1_u₃ cl_ll_s1_d1_v₄ k ≤ cl_ll_s1_d1_u₄ k := by abel7 cl_ll_s1_d1_u₃ cl_ll_s1_d1_v₄ cl_ll_s1_d1_u₄
  have hstep5 : abelConvAt cl_ll_s1_d1_u₄ cl_ll_s1_d1_v₅ (Fin.last 6) ≤ 8361 / 10 ^ 8 :=
    abelConvAt_last_fin7 (by norm_num [cl_ll_s1_d1_u₄, cl_ll_s1_d1_v₅])
  mkj hj00 clust_jitterRates, clust_jitterRates s, 1, 450, 15 / 89, 37527 / 10 ^ 10, 6557 / 10 ^ 23
  mkj hj10 clust_jitterRates, clust_jitterRates s, 3, 475 / 3, 15 / 89, 9781 / (5 * 10 ^ 6),
    6051 / 10 ^ 13
  mkj hj01 clust_jitterRates, clust_jitterRates s, 3, 475 / 3, 15 / 89, 9781 / (5 * 10 ^ 6),
    6051 / 10 ^ 13
  mkj hj11 clust_jitterRates, clust_jitterRates s, 5, 95, 15 / 89, 4813 / 250000,
    2071 / (5 * 10 ^ 8)
  exact obsDelay6_fullStorm_le hD hne (clust_delaySpecs s) (clust_jitterRates s)
    (h := 13679399 / 25632000) (B_jit := 15 / 89) (q_ep := 8361 / 10 ^ 8) (q_jit := 3981 / 10 ^ 12)
    (θ₀₀ := 450) (θ₁₀ := 475 / 3) (θ₀₁ := 475 / 3) (θ₁₁ := 95)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p cl_ll_s1_d1_u₁) (by fin7_p cl_ll_s1_d1_v₂) (by fin7_p cl_ll_s1_d1_v₂) (by fin7_a cl_ll_s1_d1_v₂) (by fin7_p cl_ll_s1_d1_u₂)
    (by fin7_p cl_ll_s1_d1_v₃) (by fin7_p cl_ll_s1_d1_v₃) (by fin7_a cl_ll_s1_d1_v₃) (by fin7_p cl_ll_s1_d1_u₃)
    (by fin7_p cl_ll_s1_d1_v₄) (by fin7_p cl_ll_s1_d1_v₄) (by fin7_a cl_ll_s1_d1_v₄) (by fin7_p cl_ll_s1_d1_u₄)
    (by fin7_p cl_ll_s1_d1_v₅) (by fin7_p cl_ll_s1_d1_v₅) (by fin7_a cl_ll_s1_d1_v₅)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₃ hstep3 hv₄ hstep4 hv₅ hstep5
    (by norm_num [clust_jitterRates]) (by rw [hsf]; norm_num [clust_jitterRates])
    (by rw [hcf]; norm_num [clust_jitterRates]) (by rw [hsf, hcf]; norm_num [clust_jitterRates])
    (by
      rw [hsf, hcf]; norm_num only
      have hlm : (clust_delaySpecs s).mediumStorm.load = 17 / 500 := by
        norm_num [clust_delaySpecs, epClustMed, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      have hlc : (clust_delaySpecs s).channelStorm.load = 7 / 250 := by
        norm_num [clust_delaySpecs, epClustChan, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      rw [hlm, hlc]; linarith [hj00, hj10, hj01, hj11])
    (by norm_num) t q

private def cl_ll_s1_d2_u₁ : Fin 7 → ℝ := ![
    1 / 500, 1981 / 10 ^ 12, 323 / (25 * 10 ^ 15), 739 / (5 * 10 ^ 20), 1309 / 10 ^ 24,
    2243 / (5 * 10 ^ 26), 391 / 10 ^ 28]

private def cl_ll_s1_d2_v₂ : Fin 7 → ℝ := ![
    1 / 100, 1067 / (25 * 10 ^ 6), 2069 / 10 ^ 10, 147 / 10 ^ 11, 1667 / 10 ^ 14, 2907 / 10 ^ 16,
    149 / (2 * 10 ^ 16)]

private def cl_ll_s1_d2_u₂ : Fin 7 → ℝ := ![
    599 / 50000, 313 / (5 * 10 ^ 6), 2919 / 10 ^ 10, 1881 / 10 ^ 12, 979 / (5 * 10 ^ 13),
    647 / (2 * 10 ^ 15), 8017 / 10 ^ 18]

private def cl_ll_s1_d2_v₃ : Fin 7 → ℝ := ![
    17 / 500, 21 / 1250, 393 / 40000, 721 / 125000, 3399 / 10 ^ 6, 2011 / 10 ^ 6, 299 / 250000]

private def cl_ll_s1_d2_u₃ : Fin 7 → ℝ := ![
    2279 / 50000, 1707 / 10 ^ 5, 991 / 10 ^ 5, 2909 / (5 * 10 ^ 5), 857 / 250000, 507 / 250000,
    603 / (5 * 10 ^ 5)]

private def cl_ll_s1_d2_v₄ : Fin 7 → ℝ := ![
    7 / 250, 1453 / 250000, 24 / 15625, 1041 / (25 * 10 ^ 5), 233 / (2 * 10 ^ 6),
    169 / (5 * 10 ^ 6), 51 / (5 * 10 ^ 6)]

private def cl_ll_s1_d2_u₄ : Fin 7 → ℝ := ![
    7231 / 10 ^ 5, 1171 / 50000, 47 / 4000, 401 / 62500, 3653 / 10 ^ 6, 1063 / (5 * 10 ^ 5),
    251 / (2 * 10 ^ 5)]

private def cl_ll_s1_d2_v₅ : Fin 7 → ℝ := ![
    1 / 120000, 667 / (125 * 10 ^ 32), 3527 / 10 ^ 43, 1239 / (25 * 10 ^ 46), 859 / (5 * 10 ^ 50),
    1751 / (5 * 10 ^ 53), 2199 / 10 ^ 56]

private theorem cl_ll_s1_d2_hu₁ : ∀ k : Fin 7,
    min epLapHost.load (epLapHost.longer expNegQuad ((k.val : ℝ) * (80741 / 288000)))
      ≤ cl_ll_s1_d2_u₁ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ml0 epLapHost cl_ll_s1_d2_u₁
  · ml1 epLapHost_valid epLapHost cl_ll_s1_d2_u₁, 30897 / 10 ^ 6, 5803 / 125000
  · ml1 epLapHost_valid epLapHost cl_ll_s1_d2_u₁, 15131 / 10 ^ 7, 909 / 312500
  · ml1 epLapHost_valid epLapHost cl_ll_s1_d2_u₁, 15311 / 10 ^ 8, 13 / 40000
  · ml1 epLapHost_valid epLapHost cl_ll_s1_d2_u₁, 6523 / (25 * 10 ^ 7), 7241 / (125 * 10 ^ 6)
  · ml1 epLapHost_valid epLapHost cl_ll_s1_d2_u₁, 3917 / (625 * 10 ^ 6), 891 / (625 * 10 ^ 5)
  · ml1 epLapHost_valid epLapHost cl_ll_s1_d2_u₁, 19059 / 10 ^ 10, 44001 / 10 ^ 10

private theorem cl_ll_s1_d2_hv₂ : ∀ k : Fin 7,
    scaledLonger 1 epWifiLink expNegQuad ((k.val : ℝ) * (80741 / 288000))
      ≤ cl_ll_s1_d2_v₂ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epWifiLink cl_ll_s1_d2_v₂
  · sl1 epWifiLink_valid epWifiLink cl_ll_s1_d2_v₂, 1231 / 5000, 32583 / 10 ^ 5
  · sl1 epWifiLink_valid epWifiLink cl_ll_s1_d2_v₂, 30549 / (5 * 10 ^ 5), 133 / 1250
  · sl1 epWifiLink_valid epWifiLink cl_ll_s1_d2_v₂, 15943 / 10 ^ 6, 35363 / 10 ^ 6
  · sl1 epWifiLink_valid epWifiLink cl_ll_s1_d2_v₂, 23063 / (5 * 10 ^ 6), 12323 / 10 ^ 6
  · sl1 epWifiLink_valid epWifiLink cl_ll_s1_d2_v₂, 15131 / 10 ^ 7, 23063 / (5 * 10 ^ 6)
  · sl1 epWifiLink_valid epWifiLink cl_ll_s1_d2_v₂, 14003 / (25 * 10 ^ 6), 18721 / 10 ^ 7

private theorem cl_ll_s1_d2_hv₃ : ∀ k : Fin 7,
    scaledLonger 1 epClustMed expNegQuad ((k.val : ℝ) * (80741 / 288000))
      ≤ cl_ll_s1_d2_v₃ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epClustMed cl_ll_s1_d2_v₃
  · sl2 epClustMed_valid epClustMed cl_ll_s1_d2_v₃, 30897 / 10 ^ 6, 86921 / 10 ^ 5, 90337 / 10 ^ 5
  · sl2 epClustMed_valid epClustMed cl_ll_s1_d2_v₃, 15131 / 10 ^ 7, 2361 / 3125, 10201 / 12500
  · sl2 epClustMed_valid epClustMed cl_ll_s1_d2_v₃, 15311 / 10 ^ 8, 65671 / 10 ^ 5, 36861 / 50000
  · sl2 epClustMed_valid epClustMed cl_ll_s1_d2_v₃, 6523 / (25 * 10 ^ 7), 57081 / 10 ^ 5, 33299 / 50000
  · sl2 epClustMed_valid epClustMed cl_ll_s1_d2_v₃, 3917 / (625 * 10 ^ 6), 3101 / 6250, 30081 / 50000
  · sl2 epClustMed_valid epClustMed cl_ll_s1_d2_v₃, 19059 / 10 ^ 10, 21563 / 50000, 13587 / 25000

private theorem cl_ll_s1_d2_hv₄ : ∀ k : Fin 7,
    scaledLonger (1 / 5 : ℝ) epClustChan expNegQuad ((k.val : ℝ) * (80741 / 288000))
      ≤ cl_ll_s1_d2_v₄ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epClustChan cl_ll_s1_d2_v₄
  · sl2 epClustChan_valid epClustChan cl_ll_s1_d2_v₄, 30897 / 10 ^ 6, 35219 / 50000, 777 / 1000
  · sl2 epClustChan_valid epClustChan cl_ll_s1_d2_v₄, 15131 / 10 ^ 7, 3101 / 6250, 60373 / 10 ^ 5
  · sl2 epClustChan_valid epClustChan cl_ll_s1_d2_v₄, 15311 / 10 ^ 8, 34949 / 10 ^ 5, 4691 / 10000
  · sl2 epClustChan_valid epClustChan cl_ll_s1_d2_v₄, 6523 / (25 * 10 ^ 7), 1231 / 5000, 729 / 2000
  · sl2 epClustChan_valid epClustChan cl_ll_s1_d2_v₄, 3917 / (625 * 10 ^ 6), 4337 / 25000, 28323 / 10 ^ 5
  · sl2 epClustChan_valid epClustChan cl_ll_s1_d2_v₄, 19059 / 10 ^ 10, 1529 / 12500, 2201 / 10000

private theorem cl_ll_s1_d2_hv₅ : ∀ k : Fin 7,
    scaledLonger 1 epRtHost expNegQuad ((k.val : ℝ) * (80741 / 288000))
      ≤ cl_ll_s1_d2_v₅ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epRtHost cl_ll_s1_d2_v₅
  · sl1 epRtHost_valid epRtHost cl_ll_s1_d2_v₅, 1761 / (625 * 10 ^ 7), 3113 / (25 * 10 ^ 8)
  · sl1 epRtHost_valid epRtHost cl_ll_s1_d2_v₅, 25387 / 10 ^ 13, 2339 / (2 * 10 ^ 11)
  · sl1 epRtHost_valid epRtHost cl_ll_s1_d2_v₅, 777 / (5 * 10 ^ 12), 72467 / 10 ^ 14
  · sl1 epRtHost_valid epRtHost cl_ll_s1_d2_v₅, 10601 / (5 * 10 ^ 14), 49727 / (5 * 10 ^ 14)
  · sl1 epRtHost_valid epRtHost cl_ll_s1_d2_v₅, 22523 / (5 * 10 ^ 15), 10601 / (5 * 10 ^ 14)
  · sl1 epRtHost_valid epRtHost cl_ll_s1_d2_v₅, 317 / (25 * 10 ^ 13), 7477 / (125 * 10 ^ 13)

private theorem cl_ll_s1_d2 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior clusteredWifi.told (mkRegimeMember clusteredWifi) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember clusteredWifi) (D ω) 0
        (clusteredWifi.told.host s) t q (9559 / 1920 - 2 * (8 / 5))} ≤ ENNReal.ofReal (79 / 62500) := by
  have hne : (0 : Fin 3) ≠ clusteredWifi.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember clusteredWifi).roundTrip 0 (clusteredWifi.told.host s) = 1 / 125 := by
    fin_cases s <;> rfl
  have hsc : (mkRegimeMember clusteredWifi).stormCoupling 0 (clusteredWifi.told.host s) = 1 := by
    fin_cases s <;> norm_num [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
      offDiagonal]
  have hcc :
    (mkRegimeMember clusteredWifi).channelCoupling 0 (clusteredWifi.told.host s) = 1 / 5 := by
    fin_cases s <;> norm_num [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
      offDiagonal]
  have hsf : (mkRegimeMember clusteredWifi).stormJitterFactor 0 (clusteredWifi.told.host s) = 2 :=
    by
    fin_cases s <;> norm_num [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
      offDiagonal]
  have hcf :
    (mkRegimeMember clusteredWifi).channelJitterFactor 0 (clusteredWifi.told.host s) = 2 := by
    fin_cases s <;> norm_num [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
      offDiagonal]
  have hu₁ : ∀ k :
    Fin 7,
    min (clust_delaySpecs s).hostTx.load ((clust_delaySpecs s).hostTx.longer expNegQuad ((k.val :
    ℝ) * (80741 / 288000))) ≤ cl_ll_s1_d2_u₁ k := by
    dsimp only [clust_delaySpecs]; exact cl_ll_s1_d2_hu₁
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (clust_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (80741 / 288000)) ≤ cl_ll_s1_d2_v₂ k := by
    dsimp only [clust_delaySpecs]; exact cl_ll_s1_d2_hv₂
  have hv₃ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember clusteredWifi).stormCoupling 0 (clusteredWifi.told.host s))
    (clust_delaySpecs s).mediumStorm expNegQuad ((k.val : ℝ) * (80741 / 288000)) ≤ cl_ll_s1_d2_v₃ k := by
    rw [hsc]; dsimp only [clust_delaySpecs]; exact cl_ll_s1_d2_hv₃
  have hv₄ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember clusteredWifi).channelCoupling 0 (clusteredWifi.told.host s))
    (clust_delaySpecs s).channelStorm expNegQuad ((k.val : ℝ) * (80741 / 288000)) ≤ cl_ll_s1_d2_v₄ k := by
    rw [hcc]; dsimp only [clust_delaySpecs]; exact cl_ll_s1_d2_hv₄
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (clust_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (80741 / 288000)) ≤ cl_ll_s1_d2_v₅ k := by
    dsimp only [clust_delaySpecs]; exact cl_ll_s1_d2_hv₅
  have hstep2 : ∀ k : Fin 7, abelConvAt cl_ll_s1_d2_u₁ cl_ll_s1_d2_v₂ k ≤ cl_ll_s1_d2_u₂ k := by abel7 cl_ll_s1_d2_u₁ cl_ll_s1_d2_v₂ cl_ll_s1_d2_u₂
  have hstep3 : ∀ k : Fin 7, abelConvAt cl_ll_s1_d2_u₂ cl_ll_s1_d2_v₃ k ≤ cl_ll_s1_d2_u₃ k := by abel7 cl_ll_s1_d2_u₂ cl_ll_s1_d2_v₃ cl_ll_s1_d2_u₃
  have hstep4 : ∀ k : Fin 7, abelConvAt cl_ll_s1_d2_u₃ cl_ll_s1_d2_v₄ k ≤ cl_ll_s1_d2_u₄ k := by abel7 cl_ll_s1_d2_u₃ cl_ll_s1_d2_v₄ cl_ll_s1_d2_u₄
  have hstep5 : abelConvAt cl_ll_s1_d2_u₄ cl_ll_s1_d2_v₅ (Fin.last 6) ≤ 157 / 125000 :=
    abelConvAt_last_fin7 (by norm_num [cl_ll_s1_d2_u₄, cl_ll_s1_d2_v₅])
  mkj hj00 clust_jitterRates, clust_jitterRates s, 1, 450, 17 / 192, 10549 / (5 * 10 ^ 7),
    131 / (2 * 10 ^ 14)
  mkj hj10 clust_jitterRates, clust_jitterRates s, 3, 150, 17 / 192, 7379 / (2 * 10 ^ 5),
    229 / 6250000
  mkj hj01 clust_jitterRates, clust_jitterRates s, 3, 150, 17 / 192, 7379 / (2 * 10 ^ 5),
    229 / 6250000
  mkj hj11 clust_jitterRates, clust_jitterRates s, 5, 90, 17 / 192, 2731 / 20000, 5121 / 10 ^ 6
  exact obsDelay6_fullStorm_le hD hne (clust_delaySpecs s) (clust_jitterRates s)
    (h := 80741 / 288000) (B_jit := 17 / 192) (q_ep := 157 / 125000) (q_jit := 7147 / 10 ^ 9)
    (θ₀₀ := 450) (θ₁₀ := 150) (θ₀₁ := 150) (θ₁₁ := 90)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p cl_ll_s1_d2_u₁) (by fin7_p cl_ll_s1_d2_v₂) (by fin7_p cl_ll_s1_d2_v₂) (by fin7_a cl_ll_s1_d2_v₂) (by fin7_p cl_ll_s1_d2_u₂)
    (by fin7_p cl_ll_s1_d2_v₃) (by fin7_p cl_ll_s1_d2_v₃) (by fin7_a cl_ll_s1_d2_v₃) (by fin7_p cl_ll_s1_d2_u₃)
    (by fin7_p cl_ll_s1_d2_v₄) (by fin7_p cl_ll_s1_d2_v₄) (by fin7_a cl_ll_s1_d2_v₄) (by fin7_p cl_ll_s1_d2_u₄)
    (by fin7_p cl_ll_s1_d2_v₅) (by fin7_p cl_ll_s1_d2_v₅) (by fin7_a cl_ll_s1_d2_v₅)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₃ hstep3 hv₄ hstep4 hv₅ hstep5
    (by norm_num [clust_jitterRates]) (by rw [hsf]; norm_num [clust_jitterRates])
    (by rw [hcf]; norm_num [clust_jitterRates]) (by rw [hsf, hcf]; norm_num [clust_jitterRates])
    (by
      rw [hsf, hcf]; norm_num only
      have hlm : (clust_delaySpecs s).mediumStorm.load = 17 / 500 := by
        norm_num [clust_delaySpecs, epClustMed, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      have hlc : (clust_delaySpecs s).channelStorm.load = 7 / 250 := by
        norm_num [clust_delaySpecs, epClustChan, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      rw [hlm, hlc]; linarith [hj00, hj10, hj01, hj11])
    (by norm_num) t q

private theorem cl_ll_spk_miss_le_ho_cramer :
    epBusyCramer epClustOut expNegQuad (0) ≤ 7 / 1000 ∧
    epTwiceCramer epClustOut expNegQuad (0) ≤ 7 / 1000 ∧
    epBusyCramer epClustOut expNegQuad (2 / 5) ≤ 4897 / (2 * 10 ^ 6) ∧
    epTwiceCramer epClustOut expNegQuad (2 / 5) ≤ 999 / (4 * 10 ^ 5) ∧
    epBusyCramer epClustOut expNegQuad (4 / 5) ≤ 2943 / (25 * 10 ^ 5) ∧
    epTwiceCramer epClustOut expNegQuad (4 / 5) ≤ 6131 / (5 * 10 ^ 6) ∧
    epBusyCramer epClustOut expNegQuad (6 / 5) ≤ 5789 / 10 ^ 7 ∧
    epTwiceCramer epClustOut expNegQuad (6 / 5) ≤ 6279 / 10 ^ 7 ∧
    epBusyCramer epClustOut expNegQuad (8 / 5) ≤ 2913 / 10 ^ 7 ∧
    epTwiceCramer epClustOut expNegQuad (8 / 5) ≤ 3403 / 10 ^ 7 ∧
    epBusyCramer epClustOut expNegQuad (2) ≤ 14991 / 10 ^ 8 ∧
    epTwiceCramer epClustOut expNegQuad (2) ≤ 19891 / 10 ^ 8 ∧
    epBusyCramer epClustOut expNegQuad (12 / 5) ≤ 78749 / 10 ^ 9 ∧
    epTwiceCramer epClustOut expNegQuad (12 / 5) ≤ 511 / (4 * 10 ^ 6) ∧
    epBusyCramer epClustOut expNegQuad (14 / 5) ≤ 42121 / 10 ^ 9 ∧
    epTwiceCramer epClustOut expNegQuad (14 / 5) ≤ 91121 / 10 ^ 9 ∧
    epBusyCramer epClustOut expNegQuad (16 / 5) ≤ 22871 / 10 ^ 9 ∧
    epTwiceCramer epClustOut expNegQuad (16 / 5) ≤ 71871 / 10 ^ 9 := by
  mkB0 hoB_0 ho2_0 epClustOut, 0, 7 / 1000, 7 / 1000
  mkB2 hoB_1 ho2_1 epClustOut_valid epClustOut, 2 / 5, 4897 / (2 * 10 ^ 6), 999 / (4 * 10 ^ 5),
    11753 / (5 * 10 ^ 6), 49751 / 50000, 42793 / 50000, 13549 / 10 ^ 5, 40937 / 50000, 17043 / 20000
  mkB2 hoB_2 ho2_2 epClustOut_valid epClustOut, 4 / 5, 2943 / (25 * 10 ^ 5), 6131 / (5 * 10 ^ 6),
    133 / 125000, 19801 / 20000, 293 / 400, 19303 / 10 ^ 6, 67033 / 10 ^ 5, 14523 / 20000
  mkB2 hoB_3 ho2_3 epClustOut_valid epClustOut, 6 / 5, 5789 / 10 ^ 7, 6279 / 10 ^ 7,
    48229 / 10 ^ 8, 6157 / 6250, 62691 / 10 ^ 5, 16659 / (5 * 10 ^ 6), 27441 / 50000, 61879 / 10 ^ 5
  mkB2 hoB_4 ho2_4 epClustOut_valid epClustOut, 8 / 5, 2913 / 10 ^ 7, 3403 / 10 ^ 7,
    21893 / 10 ^ 8, 4901 / 5000, 10731 / 20000, 3703 / (5 * 10 ^ 6), 44933 / 10 ^ 5, 5273 / 10000
  mkB2 hoB_5 ho2_5 epClustOut_valid epClustOut, 2, 14991 / 10 ^ 8, 19891 / 10 ^ 8,
    2489 / (25 * 10 ^ 6), 97531 / 10 ^ 5, 45921 / 10 ^ 5, 2577 / (125 * 10 ^ 5), 36789 / 10 ^ 5,
    44933 / 10 ^ 5
  mkB2 hoB_6 ho2_6 epClustOut_valid epClustOut, 12 / 5, 78749 / 10 ^ 9, 511 / (4 * 10 ^ 6),
    45361 / 10 ^ 9, 19409 / 20000, 19651 / 50000, 68647 / 10 ^ 9, 30121 / 10 ^ 5, 3829 / 10000
  mkB2 hoB_7 ho2_7 epClustOut_valid epClustOut, 14 / 5, 42121 / 10 ^ 9, 91121 / 10 ^ 9,
    5179 / (25 * 10 ^ 7), 96561 / 10 ^ 5, 33637 / 10 ^ 5, 13149 / (5 * 10 ^ 8), 24663 / 10 ^ 5,
    32629 / 10 ^ 5
  mkB2 hoB_8 ho2_8 epClustOut_valid epClustOut, 16 / 5, 22871 / 10 ^ 9, 71871 / 10 ^ 9,
    18971 / (2 * 10 ^ 9), 96079 / 10 ^ 5, 2879 / 10000, 5627 / (5 * 10 ^ 8), 4039 / 20000,
    13903 / 50000
  exact ⟨hoB_0, ho2_0, hoB_1, ho2_1, hoB_2, ho2_2, hoB_3, ho2_3, hoB_4, ho2_4, hoB_5, ho2_5, hoB_6, ho2_6, hoB_7, ho2_7, hoB_8, ho2_8⟩

private theorem cl_ll_spk_miss_le_hm_cramer :
    epBusyCramer epClustMed expNegQuad (0) ≤ 17 / 500 ∧
    epTwiceCramer epClustMed expNegQuad (0) ≤ 17 / 500 ∧
    epBusyCramer epClustMed expNegQuad (2 / 5) ≤ 16721 / 10 ^ 6 ∧
    epTwiceCramer epClustMed expNegQuad (2 / 5) ≤ 17877 / 10 ^ 6 ∧
    epBusyCramer epClustMed expNegQuad (4 / 5) ≤ 1381 / 125000 ∧
    epTwiceCramer epClustMed expNegQuad (4 / 5) ≤ 3051 / 250000 ∧
    epBusyCramer epClustMed expNegQuad (6 / 5) ≤ 19307 / (25 * 10 ^ 5) ∧
    epTwiceCramer epClustMed expNegQuad (6 / 5) ≤ 22197 / (25 * 10 ^ 5) ∧
    epBusyCramer epClustMed expNegQuad (8 / 5) ≤ 26551 / (5 * 10 ^ 6) ∧
    epTwiceCramer epClustMed expNegQuad (8 / 5) ≤ 32331 / (5 * 10 ^ 6) ∧
    epBusyCramer epClustMed expNegQuad (2) ≤ 30251 / 10 ^ 7 ∧
    epTwiceCramer epClustMed expNegQuad (2) ≤ 41811 / 10 ^ 7 ∧
    epBusyCramer epClustMed expNegQuad (12 / 5) ≤ 17469 / 10 ^ 7 ∧
    epTwiceCramer epClustMed expNegQuad (12 / 5) ≤ 29029 / 10 ^ 7 ∧
    epBusyCramer epClustMed expNegQuad (14 / 5) ≤ 10179 / 10 ^ 7 ∧
    epTwiceCramer epClustMed expNegQuad (14 / 5) ≤ 21739 / 10 ^ 7 ∧
    epBusyCramer epClustMed expNegQuad (16 / 5) ≤ 59673 / 10 ^ 8 ∧
    epTwiceCramer epClustMed expNegQuad (16 / 5) ≤ 2191 / 1250000 := by
  mkB0 hmB_0 hm2_0 epClustMed, 0, 17 / 500, 17 / 500
  mkB2 hmB_1 hm2_1 epClustMed_valid epClustMed, 2 / 5, 16721 / 10 ^ 6, 17877 / 10 ^ 6,
    6677 / (5 * 10 ^ 5), 95123 / 10 ^ 5, 10971 / 12500, 77749 / 10 ^ 7, 40937 / 50000,
    86503 / 10 ^ 5
  mkB2 hmB_2 hm2_2 epClustMed_valid epClustMed, 4 / 5, 1381 / 125000, 3051 / 250000,
    7793 / 1250000, 22621 / 25000, 77033 / 10 ^ 5, 2577 / (125 * 10 ^ 5), 67033 / 10 ^ 5,
    74827 / 10 ^ 5
  mkB2 hmB_3 hm2_3 epClustMed_valid epClustMed, 6 / 5, 19307 / (25 * 10 ^ 5),
    22197 / (25 * 10 ^ 5), 1173 / (4 * 10 ^ 5), 86071 / 10 ^ 5, 6761 / 10000, 16993 / 10 ^ 9,
    27441 / 50000, 64727 / 10 ^ 5
  mkB2 hmB_4 hm2_4 epClustMed_valid epClustMed, 8 / 5, 26551 / (5 * 10 ^ 6), 32331 / (5 * 10 ^ 6),
    13911 / 10 ^ 7, 40937 / 50000, 2967 / 5000, 26473 / 10 ^ 10, 44933 / 10 ^ 5, 5599 / 10000
  mkB2 hmB_5 hm2_5 epClustMed_valid epClustMed, 2, 30251 / 10 ^ 7, 41811 / 10 ^ 7, 66623 / 10 ^ 8,
    77881 / 10 ^ 5, 52081 / 10 ^ 5, 60581 / 10 ^ 11, 36789 / 10 ^ 5, 48433 / 10 ^ 5
  mkB2 hmB_6 hm2_6 epClustMed_valid epClustMed, 12 / 5, 17469 / 10 ^ 7, 29029 / 10 ^ 7,
    32241 / 10 ^ 8, 37041 / 50000, 45711 / 10 ^ 5, 447 / (25 * 10 ^ 8), 30121 / 10 ^ 5, 5237 / 12500
  mkB2 hmB_7 hm2_7 epClustMed_valid epClustMed, 14 / 5, 10179 / 10 ^ 7, 21739 / 10 ^ 7,
    789 / (5 * 10 ^ 6), 70469 / 10 ^ 5, 1003 / 2500, 3949 / (625 * 10 ^ 8), 24663 / 10 ^ 5,
    36241 / 10 ^ 5
  mkB2 hmB_8 hm2_8 epClustMed_valid epClustMed, 16 / 5, 59673 / 10 ^ 8, 2191 / 1250000,
    78147 / 10 ^ 9, 67033 / 10 ^ 5, 35213 / 10 ^ 5, 25531 / 10 ^ 12, 4039 / 20000, 627 / 2000
  exact ⟨hmB_0, hm2_0, hmB_1, hm2_1, hmB_2, hm2_2, hmB_3, hm2_3, hmB_4, hm2_4, hmB_5, hm2_5, hmB_6, hm2_6, hmB_7, hm2_7, hmB_8, hm2_8⟩

private theorem cl_ll_spk_miss_le_hc_cramer :
    epBusyCramer epClustChan expNegQuad (0) ≤ 7 / 250 ∧
    epTwiceCramer epClustChan expNegQuad (0) ≤ 7 / 250 ∧
    epBusyCramer epClustChan expNegQuad (2 / 5) ≤ 13 / 800 ∧
    epTwiceCramer epClustChan expNegQuad (2 / 5) ≤ 8517 / (5 * 10 ^ 5) ∧
    epBusyCramer epClustChan expNegQuad (4 / 5) ≤ 739 / 62500 ∧
    epTwiceCramer epClustChan expNegQuad (4 / 5) ≤ 197 / 15625 ∧
    epBusyCramer epClustChan expNegQuad (6 / 5) ≤ 88541 / 10 ^ 7 ∧
    epTwiceCramer epClustChan expNegQuad (6 / 5) ≤ 96381 / 10 ^ 7 ∧
    epBusyCramer epClustChan expNegQuad (8 / 5) ≤ 2703 / (4 * 10 ^ 5) ∧
    epTwiceCramer epClustChan expNegQuad (8 / 5) ≤ 15083 / (2 * 10 ^ 6) ∧
    epBusyCramer epClustChan expNegQuad (2) ≤ 52403 / 10 ^ 7 ∧
    epTwiceCramer epClustChan expNegQuad (2) ≤ 60243 / 10 ^ 7 ∧
    epBusyCramer epClustChan expNegQuad (12 / 5) ≤ 41169 / 10 ^ 7 ∧
    epTwiceCramer epClustChan expNegQuad (12 / 5) ≤ 49009 / 10 ^ 7 ∧
    epBusyCramer epClustChan expNegQuad (14 / 5) ≤ 32673 / 10 ^ 7 ∧
    epTwiceCramer epClustChan expNegQuad (14 / 5) ≤ 40513 / 10 ^ 7 ∧
    epBusyCramer epClustChan expNegQuad (16 / 5) ≤ 6531 / (25 * 10 ^ 5) ∧
    epTwiceCramer epClustChan expNegQuad (16 / 5) ≤ 8491 / (25 * 10 ^ 5) := by
  mkB0 hcB_0 hc2_0 epClustChan, 0, 7 / 250, 7 / 250
  mkB2 hcB_1 hc2_1 epClustChan_valid epClustChan, 2 / 5, 13 / 800, 8517 / (5 * 10 ^ 5),
    769 / 50000, 19801 / 20000, 93591 / 10 ^ 5, 36789 / 10 ^ 5, 22621 / 25000, 46527 / 50000
  mkB2 hcB_2 hc2_2 epClustChan_valid epClustChan, 4 / 5, 739 / 62500, 197 / 15625, 259 / 25000,
    4901 / 5000, 87593 / 10 ^ 5, 13549 / 10 ^ 5, 40937 / 50000, 86589 / 10 ^ 5
  mkB2 hcB_3 hc2_3 epClustChan_valid epClustChan, 6 / 5, 88541 / 10 ^ 7, 96381 / 10 ^ 7,
    70509 / 10 ^ 7, 19409 / 20000, 81979 / 10 ^ 5, 50387 / 10 ^ 6, 37041 / 50000, 40287 / 50000
  mkB2 hcB_4 hc2_4 epClustChan_valid epClustChan, 8 / 5, 2703 / (4 * 10 ^ 5), 15083 / (2 * 10 ^ 6),
    24041 / (5 * 10 ^ 6), 96079 / 10 ^ 5, 3069 / 4000, 19303 / 10 ^ 6, 67033 / 10 ^ 5,
    74977 / 10 ^ 5
  mkB2 hcB_5 hc2_5 epClustChan_valid epClustChan, 2, 52403 / 10 ^ 7, 60243 / 10 ^ 7,
    16421 / (5 * 10 ^ 6), 95123 / 10 ^ 5, 2244 / 3125, 77749 / 10 ^ 7, 30327 / 50000, 8721 / 12500
  mkB2 hcB_6 hc2_6 epClustChan_valid epClustChan, 12 / 5, 41169 / 10 ^ 7, 49009 / 10 ^ 7,
    22473 / 10 ^ 7, 94177 / 10 ^ 5, 33603 / 50000, 16659 / (5 * 10 ^ 6), 27441 / 50000,
    64921 / 10 ^ 5
  mkB2 hcB_7 hc2_7 epClustChan_valid epClustChan, 14 / 5, 32673 / 10 ^ 7, 40513 / 10 ^ 7,
    963 / 625000, 2331 / 2500, 62899 / 10 ^ 5, 15231 / 10 ^ 7, 49659 / 10 ^ 5, 60411 / 10 ^ 5
  mkB2 hcB_8 hc2_8 epClustChan_valid epClustChan, 16 / 5, 6531 / (25 * 10 ^ 5),
    8491 / (25 * 10 ^ 5), 5293 / (5 * 10 ^ 6), 11539 / 12500, 58867 / 10 ^ 5, 3703 / (5 * 10 ^ 6),
    44933 / 10 ^ 5, 11243 / 20000
  exact ⟨hcB_0, hc2_0, hcB_1, hc2_1, hcB_2, hc2_2, hcB_3, hc2_3, hcB_4, hc2_4, hcB_5, hc2_5, hcB_6, hc2_6, hcB_7, hc2_7, hcB_8, hc2_8⟩

private theorem cl_ll_spk_miss_le_hl_cramer :
    epBusyCramer epClustBurst expNegQuad (0) ≤ 1 / 10 ∧
    epTwiceCramer epClustBurst expNegQuad (0) ≤ 1 / 10 ∧
    epBusyCramer epClustBurst expNegQuad (2 / 5) ≤ 5013 / (5 * 10 ^ 7) ∧
    epTwiceCramer epClustBurst expNegQuad (2 / 5) ≤ 10101 / 10 ^ 6 ∧
    epBusyCramer epClustBurst expNegQuad (4 / 5) ≤ 21059 / (25 * 10 ^ 10) ∧
    epTwiceCramer epClustBurst expNegQuad (4 / 5) ≤ 10001 / 10 ^ 6 ∧
    epBusyCramer epClustBurst expNegQuad (6 / 5) ≤ 487 / (4 * 10 ^ 12) ∧
    epTwiceCramer epClustBurst expNegQuad (6 / 5) ≤ 10001 / 10 ^ 6 ∧
    epBusyCramer epClustBurst expNegQuad (8 / 5) ≤ 4943 / (125 * 10 ^ 14) ∧
    epTwiceCramer epClustBurst expNegQuad (8 / 5) ≤ 10001 / 10 ^ 6 ∧
    epBusyCramer epClustBurst expNegQuad (2) ≤ 14051 / (5 * 10 ^ 18) ∧
    epTwiceCramer epClustBurst expNegQuad (2) ≤ 10001 / 10 ^ 6 ∧
    epBusyCramer epClustBurst expNegQuad (12 / 5) ≤ 38411 / 10 ^ 21 ∧
    epTwiceCramer epClustBurst expNegQuad (12 / 5) ≤ 10001 / 10 ^ 6 ∧
    epBusyCramer epClustBurst expNegQuad (14 / 5) ≤ 88811 / 10 ^ 23 ∧
    epTwiceCramer epClustBurst expNegQuad (14 / 5) ≤ 10001 / 10 ^ 6 ∧
    epBusyCramer epClustBurst expNegQuad (16 / 5) ≤ 15657 / (5 * 10 ^ 23) ∧
    epTwiceCramer epClustBurst expNegQuad (16 / 5) ≤ 10001 / 10 ^ 6 := by
  mkB0 hlB_0 hl2_0 epClustBurst, 0, 1 / 10, 1 / 10
  mkB1 hlB_1 hl2_1 epClustBurst_valid epClustBurst, 2 / 5, 5013 / (5 * 10 ^ 7), 10101 / 10 ^ 6,
    1151 / (5 * 10 ^ 8), 67033 / 10 ^ 5, 827 / 5000, 19303 / 10 ^ 6, 45511 / (5 * 10 ^ 5)
  mkB1 hlB_2 hl2_2 epClustBurst_valid epClustBurst, 4 / 5, 21059 / (25 * 10 ^ 10), 10001 / 10 ^ 6,
    24743 / 10 ^ 14, 44933 / 10 ^ 5, 881 / 31250, 3703 / (5 * 10 ^ 6), 92817 / 10 ^ 7
  mkB1 hlB_3 hl2_3 epClustBurst_valid epClustBurst, 6 / 5, 487 / (4 * 10 ^ 12), 10001 / 10 ^ 6,
    98861 / 10 ^ 18, 30121 / 10 ^ 5, 5497 / 10 ^ 6, 68647 / 10 ^ 9, 13123 / 10 ^ 7
  mkB1 hlB_4 hl2_4 epClustBurst_valid epClustBurst, 8 / 5, 4943 / (125 * 10 ^ 14), 10001 / 10 ^ 6,
    15727 / 10 ^ 20, 4039 / 20000, 13123 / 10 ^ 7, 5627 / (5 * 10 ^ 8), 819 / 3125000
  mkB1 hlB_5 hl2_5 epClustBurst_valid epClustBurst, 2, 14051 / (5 * 10 ^ 18), 10001 / 10 ^ 6,
    9253 / (125 * 10 ^ 20), 13549 / 10 ^ 5, 19051 / (5 * 10 ^ 7), 26473 / 10 ^ 10, 68647 / 10 ^ 9
  mkB1 hlB_6 hl2_6 epClustBurst_valid epClustBurst, 12 / 5, 38411 / 10 ^ 21, 10001 / 10 ^ 6,
    15657 / (2 * 10 ^ 24), 45511 / (5 * 10 ^ 5), 3257 / (25 * 10 ^ 6), 79477 / 10 ^ 11,
    11007 / (5 * 10 ^ 8)
  mkB1 hlB_7 hl2_7 epClustBurst_valid epClustBurst, 14 / 5, 88811 / 10 ^ 23, 10001 / 10 ^ 6,
    15251 / 10 ^ 26, 61309 / 10 ^ 6, 25401 / (5 * 10 ^ 8), 28413 / 10 ^ 11, 20561 / (25 * 10 ^ 8)
  mkB1 hlB_8 hl2_8 epClustBurst_valid epClustBurst, 16 / 5, 15657 / (5 * 10 ^ 23), 10001 / 10 ^ 6,
    47647 / 10 ^ 28, 2073 / 50000, 11007 / (5 * 10 ^ 8), 11577 / 10 ^ 11, 34577 / 10 ^ 10
  exact ⟨hlB_0, hl2_0, hlB_1, hl2_1, hlB_2, hl2_2, hlB_3, hl2_3, hlB_4, hl2_4, hlB_5, hl2_5, hlB_6, hl2_6, hlB_7, hl2_7, hlB_8, hl2_8⟩

private abbrev cl_ll_fL012 : Fin 5 → ℝ := ![
    1987 / (5 * 10 ^ 7), 6907 / 10 ^ 8, 313 / (25 * 10 ^ 5), 147 / 625000, 5863 / 10 ^ 7]

private theorem cl_ll_hfL012_ge : ∀ k :
    Fin 5,
    lossThreeCramer expNegQuad epClustOut epClustMed epClustChan epClustBurst (max 0 (8 / 5 -
    (k.val : ℝ) * ((8 / 5) / 4))) (max 0 (8 / 5 - (k.val :
    ℝ) * ((8 / 5) / 4))) (max 0 (2 * (8 / 5) - (k.val : ℝ) * ((8 / 5) / 4))) ≤ cl_ll_fL012 k := by
  obtain ⟨hoB_0, ho2_0, hoB_1, ho2_1, hoB_2, ho2_2, hoB_3, ho2_3, hoB_4, ho2_4, hoB_5, ho2_5, hoB_6, ho2_6, hoB_7, ho2_7, hoB_8, ho2_8⟩ := cl_ll_spk_miss_le_ho_cramer
  obtain ⟨hmB_0, hm2_0, hmB_1, hm2_1, hmB_2, hm2_2, hmB_3, hm2_3, hmB_4, hm2_4, hmB_5, hm2_5, hmB_6, hm2_6, hmB_7, hm2_7, hmB_8, hm2_8⟩ := cl_ll_spk_miss_le_hm_cramer
  obtain ⟨hcB_0, hc2_0, hcB_1, hc2_1, hcB_2, hc2_2, hcB_3, hc2_3, hcB_4, hc2_4, hcB_5, hc2_5, hcB_6, hc2_6, hcB_7, hc2_7, hcB_8, hc2_8⟩ := cl_ll_spk_miss_le_hc_cramer
  obtain ⟨hlB_0, hl2_0, hlB_1, hl2_1, hlB_2, hl2_2, hlB_3, hl2_3, hlB_4, hl2_4, hlB_5, hl2_5, hlB_6, hl2_6, hlB_7, hl2_7, hlB_8, hl2_8⟩ := cl_ll_spk_miss_le_hl_cramer
  mks2 hst2_0 hm2_0 hc2_0 epClustMed epClustChan, 31 / 500
  mks2 hst2_1 hm2_1 hc2_1 epClustMed epClustChan, 7363 / (2 * 10 ^ 5)
  mks2 hst2_2 hm2_2 hc2_2 epClustMed epClustChan, 6679 / 250000
  mks2 hst2_3 hm2_3 hc2_3 epClustMed epClustChan, 20421 / 10 ^ 6
  mks2 hst2_4 hm2_4 hc2_4 epClustMed epClustChan, 1989 / 125000
  mks2 hst2_5 hm2_5 hc2_5 epClustMed epClustChan, 1211 / 10 ^ 5
  mks2 hst2_6 hm2_6 hc2_6 epClustMed epClustChan, 48539 / (5 * 10 ^ 6)
  mks2 hst2_7 hm2_7 hc2_7 epClustMed epClustChan, 20323 / (25 * 10 ^ 5)
  mks2 hst2_8 hm2_8 hc2_8 epClustMed epClustChan, 17633 / (25 * 10 ^ 5)
  mkl2 hlt2_0 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_0 hst2_0 hl2_0 epClustOut
    epClustMed epClustChan epClustBurst, 33 / 2500
  mkl2 hlt2_1 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_1 hst2_1 hl2_1 epClustOut
    epClustMed epClustChan epClustBurst, 14781 / (5 * 10 ^ 6)
  mkl2 hlt2_2 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_2 hst2_2 hl2_2 epClustOut
    epClustMed epClustChan epClustBurst, 7901 / (5 * 10 ^ 6)
  mkl2 hlt2_3 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_3 hst2_3 hl2_3 epClustOut
    epClustMed epClustChan epClustBurst, 45947 / (5 * 10 ^ 7)
  mkl2 hlt2_4 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_4 hst2_4 hl2_4 epClustOut
    epClustMed epClustChan epClustBurst, 229 / 390625
  mkl2 hlt2_5 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_5 hst2_5 hl2_5 epClustOut
    epClustMed epClustChan epClustBurst, 40683 / 10 ^ 8
  mkl2 hlt2_6 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_6 hst2_6 hl2_6 epClustOut
    epClustMed epClustChan epClustBurst, 7791 / (25 * 10 ^ 6)
  mkl2 hlt2_7 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_7 hst2_7 hl2_7 epClustOut
    epClustMed epClustChan epClustBurst, 25923 / 10 ^ 8
  mkl2 hlt2_8 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_8 hst2_8 hl2_8 epClustOut
    epClustMed epClustChan epClustBurst, 11461 / (5 * 10 ^ 7)
  let fL012 : Fin 5 → ℝ := cl_ll_fL012
  have hfL012_ge : ∀ k :
    Fin 5,
    lossThreeCramer expNegQuad epClustOut epClustMed epClustChan epClustBurst (max 0 (8 / 5 -
    (k.val : ℝ) * ((8 / 5) / 4))) (max 0 (8 / 5 - (k.val :
    ℝ) * ((8 / 5) / 4))) (max 0 (2 * (8 / 5) - (k.val : ℝ) * ((8 / 5) / 4))) ≤ fL012 k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · have h1e : max 0 (8 / 5 - ((0 : Fin 5).val : ℝ) * ((8 / 5) / 4)) = 8 / 5 := by norm_num
      have h2e : max 0 (2 * (8 / 5) - ((0 : Fin 5).val : ℝ) * ((8 / 5) / 4)) = 16 / 5 := by norm_num
      rw [h1e, h2e]
      mk3 ho3 epClustOut_valid ho2_8 hoB_8 hoB_4 epClustOut, 27293 / 10 ^ 9
      mk3 hm3 epClustMed_valid hm2_8 hmB_8 hmB_4 epClustMed, 99713 / 10 ^ 8
      mk3 hc3 epClustChan_valid hc2_8 hcB_8 hcB_4 epClustChan, 1883 / 625000
      mk3 hl3 epClustBurst_valid hl2_8 hlB_8 hlB_4 epClustBurst, 10001 / 10 ^ 7
      mks3 hs3 epClustMed_valid epClustChan_valid hst2_8 hm3 hc3 hm2_4 hm2_8 hc2_4 hc2_8 epClustMed
        epClustChan, 10099 / (2 * 10 ^ 6)
      exact loss_three_le epClustOut_valid epClustMed_valid epClustChan_valid epClustBurst_valid
        (by norm_num) (by norm_num)
        (by norm_num) hlt2_8 ho3 hs3 hl3 ho2_4 ho2_8 ho2_4 hst2_4 hst2_8 hst2_4 hl2_4 hl2_8 hl2_4
        (by norm_num [epClustOut, epClustMed, epClustChan, epClustBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, fL012])
    · have h1e : max 0 (8 / 5 - ((1 : Fin 5).val : ℝ) * ((8 / 5) / 4)) = 6 / 5 := by norm_num
      have h2e : max 0 (2 * (8 / 5) - ((1 : Fin 5).val : ℝ) * ((8 / 5) / 4)) = 14 / 5 := by norm_num
      rw [h1e, h2e]
      mk3 ho3 epClustOut_valid ho2_7 hoB_7 hoB_3 epClustOut, 50569 / 10 ^ 9
      mk3 hm3 epClustMed_valid hm2_7 hmB_7 hmB_3 epClustMed, 989 / 625000
      mk3 hc3 epClustChan_valid hc2_7 hcB_7 hcB_3 epClustChan, 37851 / 10 ^ 7
      mk3 hl3 epClustBurst_valid hl2_7 hlB_7 hlB_3 epClustBurst, 10001 / 10 ^ 7
      mks3 hs3 epClustMed_valid epClustChan_valid hst2_7 hm3 hc3 hm2_3 hm2_7 hc2_3 hc2_7 epClustMed
        epClustChan, 16797 / (25 * 10 ^ 5)
      exact loss_three_le epClustOut_valid epClustMed_valid epClustChan_valid epClustBurst_valid
        (by norm_num) (by norm_num)
        (by norm_num) hlt2_7 ho3 hs3 hl3 ho2_3 ho2_7 ho2_3 hst2_3 hst2_7 hst2_3 hl2_3 hl2_7 hl2_3
        (by norm_num [epClustOut, epClustMed, epClustChan, epClustBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, fL012])
    · have h1e : max 0 (8 / 5 - ((2 : Fin 5).val : ℝ) * ((8 / 5) / 4)) = 4 / 5 := by norm_num
      have h2e : max 0 (2 * (8 / 5) - ((2 : Fin 5).val : ℝ) * ((8 / 5) / 4)) = 12 / 5 := by norm_num
      rw [h1e, h2e]
      mk3 ho3 epClustOut_valid ho2_6 hoB_6 hoB_2 epClustOut, 95573 / 10 ^ 9
      mk3 hm3 epClustMed_valid hm2_6 hmB_6 hmB_2 epClustMed, 203 / 80000
      mk3 hc3 epClustChan_valid hc2_6 hcB_6 hcB_2 epClustChan, 4801 / 10 ^ 6
      mk3 hl3 epClustBurst_valid hl2_6 hlB_6 hlB_2 epClustBurst, 10001 / 10 ^ 7
      mks3 hs3 epClustMed_valid epClustChan_valid hst2_6 hm3 hc3 hm2_2 hm2_6 hc2_2 hc2_6 epClustMed
        epClustChan, 11409 / 1250000
      exact loss_three_le epClustOut_valid epClustMed_valid epClustChan_valid epClustBurst_valid
        (by norm_num) (by norm_num)
        (by norm_num) hlt2_6 ho3 hs3 hl3 ho2_2 ho2_6 ho2_2 hst2_2 hst2_6 hst2_2 hl2_2 hl2_6 hl2_2
        (by norm_num [epClustOut, epClustMed, epClustChan, epClustBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, fL012])
    · have h1e : max 0 (8 / 5 - ((3 : Fin 5).val : ℝ) * ((8 / 5) / 4)) = 2 / 5 := by norm_num
      have h2e : max 0 (2 * (8 / 5) - ((3 : Fin 5).val : ℝ) * ((8 / 5) / 4)) = 2 := by norm_num
      rw [h1e, h2e]
      mk3 ho3 epClustOut_valid ho2_5 hoB_5 hoB_1 epClustOut, 9227 / (5 * 10 ^ 7)
      mk3 hm3 epClustMed_valid hm2_5 hmB_5 hmB_1 epClustMed, 41811 / 10 ^ 7
      mk3 hc3 epClustChan_valid hc2_5 hcB_5 hcB_1 epClustChan, 60243 / 10 ^ 7
      mk3 hl3 epClustBurst_valid hl2_5 hlB_5 hlB_1 epClustBurst, 10201 / 10 ^ 7
      mks3 hs3 epClustMed_valid epClustChan_valid hst2_5 hm3 hc3 hm2_1 hm2_5 hc2_1 hc2_5 epClustMed
        epClustChan, 1211 / 10 ^ 5
      exact loss_three_le epClustOut_valid epClustMed_valid epClustChan_valid epClustBurst_valid
        (by norm_num) (by norm_num)
        (by norm_num) hlt2_5 ho3 hs3 hl3 ho2_1 ho2_5 ho2_1 hst2_1 hst2_5 hst2_1 hl2_1 hl2_5 hl2_1
        (by norm_num [epClustOut, epClustMed, epClustChan, epClustBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, fL012])
    · have h1e : max 0 (8 / 5 - ((4 : Fin 5).val : ℝ) * ((8 / 5) / 4)) = 0 := by norm_num
      have h2e : max 0 (2 * (8 / 5) - ((4 : Fin 5).val : ℝ) * ((8 / 5) / 4)) = 8 / 5 := by norm_num
      rw [h1e, h2e]
      mk3 ho3 epClustOut_valid ho2_4 hoB_4 hoB_0 epClustOut, 3403 / 10 ^ 7
      mk3 hm3 epClustMed_valid hm2_4 hmB_4 hmB_0 epClustMed, 32331 / (5 * 10 ^ 6)
      mk3 hc3 epClustChan_valid hc2_4 hcB_4 hcB_0 epClustChan, 15083 / (2 * 10 ^ 6)
      mk3 hl3 epClustBurst_valid hl2_4 hlB_4 hlB_0 epClustBurst, 10001 / 10 ^ 6
      mks3 hs3 epClustMed_valid epClustChan_valid hst2_4 hm3 hc3 hm2_0 hm2_4 hc2_0 hc2_4 epClustMed
        epClustChan, 1989 / 125000
      exact loss_three_le epClustOut_valid epClustMed_valid epClustChan_valid epClustBurst_valid
        (by norm_num) (by norm_num)
        (by norm_num) hlt2_4 ho3 hs3 hl3 ho2_0 ho2_4 ho2_0 hst2_0 hst2_4 hst2_0 hl2_0 hl2_4 hl2_0
        (by norm_num [epClustOut, epClustMed, epClustChan, epClustBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, fL012])
  exact hfL012_ge

private abbrev cl_ll_spk_miss_le_uR : Fin 5 → ℝ := ![
    1 / 500, 8377 / 10 ^ 15, 4809 / 10 ^ 21, 1189 / (5 * 10 ^ 24), 1449 / 10 ^ 28]
private abbrev cl_ll_spk_miss_le_vR : Fin 5 → ℝ := ![
    1 / 100, 2123 / (5 * 10 ^ 8), 23 / (78125 * 10 ^ 5), 5139 / 10 ^ 15, 2099 / 10 ^ 17]
private abbrev cl_ll_spk_miss_le_rR : Fin 5 → ℝ := ![
    599 / 50000, 303 / (125 * 10 ^ 5), 143 / (125 * 10 ^ 8), 551 / (5 * 10 ^ 13), 3123 / 10 ^ 17]
private abbrev cl_ll_spk_miss_le_fL01 : Fin 5 → ℝ := ![5863 / 10 ^ 7, 919 / 10 ^ 6, 1581 / 10 ^ 6, 2957 / 10 ^ 6, 33 / 2500]
private abbrev cl_ll_spk_miss_le_fL02 : Fin 5 → ℝ := ![
    2293 / 10 ^ 7, 2593 / 10 ^ 7, 3117 / 10 ^ 7, 4069 / 10 ^ 7, 5863 / 10 ^ 7]
private abbrev cl_ll_spk_miss_le_fL012 : Fin 5 → ℝ := cl_ll_fL012
private abbrev cl_ll_spk_miss_le_fS01 : Fin 5 → ℝ := ![199 / 12500, 2043 / 10 ^ 5, 167 / 6250, 1841 / 50000, 31 / 500]
private abbrev cl_ll_spk_miss_le_fS02 : Fin 5 → ℝ := ![
    3527 / (5 * 10 ^ 5), 813 / 10 ^ 5, 2427 / 250000, 1211 / 10 ^ 5, 199 / 12500]
private abbrev cl_ll_spk_miss_le_fo1 : Fin 5 → ℝ := ![
    3403 / 10 ^ 7, 6279 / 10 ^ 7, 1227 / 10 ^ 6, 1249 / (5 * 10 ^ 5), 7 / 1000]
private abbrev cl_ll_spk_miss_le_fo2 : Fin 5 → ℝ := ![
    1797 / (25 * 10 ^ 6), 9113 / 10 ^ 8, 639 / (5 * 10 ^ 6), 199 / 10 ^ 6, 3403 / 10 ^ 7]
private abbrev cl_ll_spk_miss_le_fl1 : Fin 5 → ℝ := ![1001 / 10 ^ 5, 1001 / 10 ^ 5, 1001 / 10 ^ 5, 1011 / 10 ^ 5, 1 / 10]
private abbrev cl_ll_spk_miss_le_fl2 : Fin 5 → ℝ := ![
    1001 / 10 ^ 5, 1001 / 10 ^ 5, 1001 / 10 ^ 5, 1001 / 10 ^ 5, 1001 / 10 ^ 5]

private theorem cl_ll_spk_miss_le_prep :
    (∀ k : Fin 5, min epLapHost.load (epLapHost.longer expNegQuad ((k.val :
    ℝ) * ((8 / 5) / 4))) ≤ cl_ll_spk_miss_le_uR k) ∧ (∀ k : Fin 5, scaledLonger 1 epWifiLink expNegQuad ((k.val :
    ℝ) * ((8 / 5) / 4)) ≤ cl_ll_spk_miss_le_vR k) ∧ (∀ k : Fin 5, abelConvAt cl_ll_spk_miss_le_uR cl_ll_spk_miss_le_vR k ≤ cl_ll_spk_miss_le_rR k) ∧ (∀ k :
    Fin 5,
    lossTwiceCramer expNegQuad epClustOut epClustMed epClustChan epClustBurst (max 0 (8 / 5 -
    (k.val : ℝ) * ((8 / 5) / 4))) ≤ cl_ll_spk_miss_le_fL01 k) ∧ (∀ k :
    Fin 5,
    lossTwiceCramer expNegQuad epClustOut epClustMed epClustChan epClustBurst (max 0 (2 *
    (8 / 5) - (k.val : ℝ) * ((8 / 5) / 4))) ≤ cl_ll_spk_miss_le_fL02 k) ∧ (∀ k :
    Fin 5, stormTwiceCramer expNegQuad epClustMed epClustChan (max 0 (8 / 5 - (k.val :
    ℝ) * ((8 / 5) / 4))) ≤ cl_ll_spk_miss_le_fS01 k) ∧ (∀ k :
    Fin 5, stormTwiceCramer expNegQuad epClustMed epClustChan (max 0 (2 * (8 / 5) - (k.val :
    ℝ) * ((8 / 5) / 4))) ≤ cl_ll_spk_miss_le_fS02 k) ∧ (∀ k : Fin 5, epTwiceCramer epClustOut expNegQuad (max 0 (8 / 5 - (k.val :
    ℝ) * ((8 / 5) / 4))) ≤ cl_ll_spk_miss_le_fo1 k) ∧ (∀ k : Fin 5, epTwiceCramer epClustOut expNegQuad (max 0 (2 * (8 / 5) - (k.val :
    ℝ) * ((8 / 5) / 4))) ≤ cl_ll_spk_miss_le_fo2 k) ∧ (∀ k : Fin 5, epTwiceCramer epClustBurst expNegQuad (max 0 (8 / 5 - (k.val :
    ℝ) * ((8 / 5) / 4))) ≤ cl_ll_spk_miss_le_fl1 k) ∧ (∀ k : Fin 5, epTwiceCramer epClustBurst expNegQuad (max 0 (2 * (8 / 5) - (k.val :
    ℝ) * ((8 / 5) / 4))) ≤ cl_ll_spk_miss_le_fl2 k) := by
  let uR : Fin 5 → ℝ := cl_ll_spk_miss_le_uR
  let vR : Fin 5 → ℝ := cl_ll_spk_miss_le_vR
  let rR : Fin 5 → ℝ := cl_ll_spk_miss_le_rR
  have huR : ∀ k : Fin 5, min epLapHost.load (epLapHost.longer expNegQuad ((k.val :
    ℝ) * ((8 / 5) / 4))) ≤ uR k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · ml0 epLapHost uR
    · ml1 epLapHost_valid epLapHost uR, 77749 / 10 ^ 7, 533 / 40000
    · ml1 epLapHost_valid epLapHost uR, 2577 / (125 * 10 ^ 5), 8667 / (2 * 10 ^ 7)
    · ml1 epLapHost_valid epLapHost uR, 16993 / 10 ^ 9, 38037 / 10 ^ 9
    · ml1 epLapHost_valid epLapHost uR, 26473 / 10 ^ 10, 60893 / 10 ^ 10
  have hvR : ∀ k : Fin 5, scaledLonger 1 epWifiLink expNegQuad ((k.val :
    ℝ) * ((8 / 5) / 4)) ≤ vR k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · sl0 epWifiLink vR
    · sl1 epWifiLink_valid epWifiLink vR, 13549 / 10 ^ 5, 4039 / 20000
    · sl1 epWifiLink_valid epWifiLink vR, 19303 / 10 ^ 6, 2073 / 50000
    · sl1 epWifiLink_valid epWifiLink vR, 16659 / (5 * 10 ^ 6), 92817 / 10 ^ 7
    · sl1 epWifiLink_valid epWifiLink vR, 3703 / (5 * 10 ^ 6), 967 / (4 * 10 ^ 5)
  have hstepR : ∀ k : Fin 5, abelConvAt uR vR k ≤ rR k := by abel5 uR vR rR
  obtain ⟨hoB_0, ho2_0, hoB_1, ho2_1, hoB_2, ho2_2, hoB_3, ho2_3, hoB_4, ho2_4, hoB_5, ho2_5, hoB_6, ho2_6, hoB_7, ho2_7, hoB_8, ho2_8⟩ := cl_ll_spk_miss_le_ho_cramer
  obtain ⟨hmB_0, hm2_0, hmB_1, hm2_1, hmB_2, hm2_2, hmB_3, hm2_3, hmB_4, hm2_4, hmB_5, hm2_5, hmB_6, hm2_6, hmB_7, hm2_7, hmB_8, hm2_8⟩ := cl_ll_spk_miss_le_hm_cramer
  obtain ⟨hcB_0, hc2_0, hcB_1, hc2_1, hcB_2, hc2_2, hcB_3, hc2_3, hcB_4, hc2_4, hcB_5, hc2_5, hcB_6, hc2_6, hcB_7, hc2_7, hcB_8, hc2_8⟩ := cl_ll_spk_miss_le_hc_cramer
  obtain ⟨hlB_0, hl2_0, hlB_1, hl2_1, hlB_2, hl2_2, hlB_3, hl2_3, hlB_4, hl2_4, hlB_5, hl2_5, hlB_6, hl2_6, hlB_7, hl2_7, hlB_8, hl2_8⟩ := cl_ll_spk_miss_le_hl_cramer
  mks2 hst2_0 hm2_0 hc2_0 epClustMed epClustChan, 31 / 500
  mks2 hst2_1 hm2_1 hc2_1 epClustMed epClustChan, 7363 / (2 * 10 ^ 5)
  mks2 hst2_2 hm2_2 hc2_2 epClustMed epClustChan, 6679 / 250000
  mks2 hst2_3 hm2_3 hc2_3 epClustMed epClustChan, 20421 / 10 ^ 6
  mks2 hst2_4 hm2_4 hc2_4 epClustMed epClustChan, 1989 / 125000
  mks2 hst2_5 hm2_5 hc2_5 epClustMed epClustChan, 1211 / 10 ^ 5
  mks2 hst2_6 hm2_6 hc2_6 epClustMed epClustChan, 48539 / (5 * 10 ^ 6)
  mks2 hst2_7 hm2_7 hc2_7 epClustMed epClustChan, 20323 / (25 * 10 ^ 5)
  mks2 hst2_8 hm2_8 hc2_8 epClustMed epClustChan, 17633 / (25 * 10 ^ 5)
  mkl2 hlt2_0 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_0 hst2_0 hl2_0 epClustOut
    epClustMed epClustChan epClustBurst, 33 / 2500
  mkl2 hlt2_1 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_1 hst2_1 hl2_1 epClustOut
    epClustMed epClustChan epClustBurst, 14781 / (5 * 10 ^ 6)
  mkl2 hlt2_2 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_2 hst2_2 hl2_2 epClustOut
    epClustMed epClustChan epClustBurst, 7901 / (5 * 10 ^ 6)
  mkl2 hlt2_3 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_3 hst2_3 hl2_3 epClustOut
    epClustMed epClustChan epClustBurst, 45947 / (5 * 10 ^ 7)
  mkl2 hlt2_4 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_4 hst2_4 hl2_4 epClustOut
    epClustMed epClustChan epClustBurst, 229 / 390625
  mkl2 hlt2_5 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_5 hst2_5 hl2_5 epClustOut
    epClustMed epClustChan epClustBurst, 40683 / 10 ^ 8
  mkl2 hlt2_6 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_6 hst2_6 hl2_6 epClustOut
    epClustMed epClustChan epClustBurst, 7791 / (25 * 10 ^ 6)
  mkl2 hlt2_7 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_7 hst2_7 hl2_7 epClustOut
    epClustMed epClustChan epClustBurst, 25923 / 10 ^ 8
  mkl2 hlt2_8 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_8 hst2_8 hl2_8 epClustOut
    epClustMed epClustChan epClustBurst, 11461 / (5 * 10 ^ 7)
  let fL01 : Fin 5 → ℝ := cl_ll_spk_miss_le_fL01
  let fL02 : Fin 5 → ℝ := cl_ll_spk_miss_le_fL02
  let fL012 : Fin 5 → ℝ := cl_ll_spk_miss_le_fL012
  let fS01 : Fin 5 → ℝ := cl_ll_spk_miss_le_fS01
  let fS02 : Fin 5 → ℝ := cl_ll_spk_miss_le_fS02
  let fo1 : Fin 5 → ℝ := cl_ll_spk_miss_le_fo1
  let fo2 : Fin 5 → ℝ := cl_ll_spk_miss_le_fo2
  let fl1 : Fin 5 → ℝ := cl_ll_spk_miss_le_fl1
  let fl2 : Fin 5 → ℝ := cl_ll_spk_miss_le_fl2
  have hfL01_ge : ∀ k :
    Fin 5,
    lossTwiceCramer expNegQuad epClustOut epClustMed epClustChan epClustBurst (max 0 (8 / 5 -
    (k.val : ℝ) * ((8 / 5) / 4))) ≤ fL01 k := by
    lk5_all fL01 hlt2_4 hlt2_3 hlt2_2 hlt2_1 hlt2_0
  have hfL02_ge : ∀ k :
    Fin 5,
    lossTwiceCramer expNegQuad epClustOut epClustMed epClustChan epClustBurst (max 0 (2 *
    (8 / 5) - (k.val : ℝ) * ((8 / 5) / 4))) ≤ fL02 k := by
    lk5_all fL02 hlt2_8 hlt2_7 hlt2_6 hlt2_5 hlt2_4
  have hfS01_ge : ∀ k :
    Fin 5, stormTwiceCramer expNegQuad epClustMed epClustChan (max 0 (8 / 5 - (k.val :
    ℝ) * ((8 / 5) / 4))) ≤ fS01 k := by
    lk5_all fS01 hst2_4 hst2_3 hst2_2 hst2_1 hst2_0
  have hfS02_ge : ∀ k :
    Fin 5, stormTwiceCramer expNegQuad epClustMed epClustChan (max 0 (2 * (8 / 5) - (k.val :
    ℝ) * ((8 / 5) / 4))) ≤ fS02 k := by
    lk5_all fS02 hst2_8 hst2_7 hst2_6 hst2_5 hst2_4
  have hfo1_ge : ∀ k : Fin 5, epTwiceCramer epClustOut expNegQuad (max 0 (8 / 5 - (k.val :
    ℝ) * ((8 / 5) / 4))) ≤ fo1 k := by
    lk5_all fo1 ho2_4 ho2_3 ho2_2 ho2_1 ho2_0
  have hfo2_ge : ∀ k : Fin 5, epTwiceCramer epClustOut expNegQuad (max 0 (2 * (8 / 5) - (k.val :
    ℝ) * ((8 / 5) / 4))) ≤ fo2 k := by
    lk5_all fo2 ho2_8 ho2_7 ho2_6 ho2_5 ho2_4
  have hfl1_ge : ∀ k : Fin 5, epTwiceCramer epClustBurst expNegQuad (max 0 (8 / 5 - (k.val :
    ℝ) * ((8 / 5) / 4))) ≤ fl1 k := by
    lk5_all fl1 hl2_4 hl2_3 hl2_2 hl2_1 hl2_0
  have hfl2_ge : ∀ k : Fin 5, epTwiceCramer epClustBurst expNegQuad (max 0 (2 * (8 / 5) - (k.val :
    ℝ) * ((8 / 5) / 4))) ≤ fl2 k := by
    lk5_all fl2 hl2_8 hl2_7 hl2_6 hl2_5 hl2_4
  exact ⟨huR, hvR, hstepR, hfL01_ge, hfL02_ge, hfS01_ge, hfS02_ge, hfo1_ge, hfo2_ge, hfl1_ge, hfl2_ge⟩

private theorem cl_ll_spk_miss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD :
      Prior clusteredWifi.told (mkRegimeMember clusteredWifi) P D) (s : Fin 2)
    {ι : Type*} {st : ι → Time} {sq : ι → ℕ} {sym : Fin (4 + 2) → ι}
    {ℓ : Fin (4 + 2)} {att : ℕ → ι} {tCap : Time} {missed : Set Ω}
    (hsch :
      EvalLinkSchedule clusteredWifi s (piecewiseGrid5 ⟨120,
      by decide⟩) 3 (8 / 5) st sq sym ℓ att tCap D missed) :
    P missed ≤ ENNReal.ofReal (2369 / (25 * 10 ^ 6)) := by
  have hov : evalSpeakerOverhead clusteredWifi s ≤ 205 / 9600 := evalSpeakerOverhead_le clusteredWifi s
  let uR := cl_ll_spk_miss_le_uR
  let vR := cl_ll_spk_miss_le_vR
  let rR := cl_ll_spk_miss_le_rR
  let fL01 := cl_ll_spk_miss_le_fL01
  let fL02 := cl_ll_spk_miss_le_fL02
  let fL012 := cl_ll_spk_miss_le_fL012
  let fS01 := cl_ll_spk_miss_le_fS01
  let fS02 := cl_ll_spk_miss_le_fS02
  let fo1 := cl_ll_spk_miss_le_fo1
  let fo2 := cl_ll_spk_miss_le_fo2
  let fl1 := cl_ll_spk_miss_le_fl1
  let fl2 := cl_ll_spk_miss_le_fl2
  obtain ⟨huR, hvR, hstepR, hfL01_ge, hfL02_ge, hfS01_ge, hfS02_ge, hfo1_ge, hfo2_ge, hfl1_ge, hfl2_ge⟩ := cl_ll_spk_miss_le_prep
  have hfL012_ge := cl_ll_hfL012_ge
  exact
    evalK3_full_miss_le hD (clust_delaySpecs s) (clust_linkEpisodes s) hsch (Dnet := 9559 / 1920)
      (by have hL : piecewiseGrid5 ⟨120, by decide⟩ = 5 := by norm_num [piecewiseGrid5]
          rw [hL]; linarith only [hov]) (by norm_num)
      (hDsym := (fun j' => cl_ll_s1_dsym hD s _ _))
      (hD0 := (cl_ll_s1_d0 hD s _ _))
      (hD1 := (cl_ll_s1_d1 hD s _ _))
      (hD2 := (cl_ll_s1_d2 hD s _ _))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (uR := uR) (vR := vR) (rR := rR) (fL01 := fL01) (fL02 := fL02) (fL012 := fL012)
      (fS01 := fS01) (fS02 := fS02) (fo1 := fo1) (fo2 := fo2) (fl1 := fl1) (fl2 := fl2)
      (by fin5_p uR) (by fin5_p vR) (by fin5_p vR) (by fin5_a vR) (by fin5_p rR)
      (by simpa [clust_delaySpecs] using huR) (by simpa [clust_delaySpecs] using hvR) hstepR
      (by norm_num [fL01]) (by fin5_m fL01) (by norm_num [fL01, clust_linkEpisodes, epClustOut,
        epClustMed, epClustChan, epClustBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [clust_linkEpisodes] using hfL01_ge)
      (by norm_num [fL02]) (by fin5_m fL02) (by norm_num [fL02, clust_linkEpisodes, epClustOut,
        epClustMed, epClustChan, epClustBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [clust_linkEpisodes] using hfL02_ge)
      (by norm_num [fL012]) (by fin5_m fL012) (by norm_num [fL012, clust_linkEpisodes, epClustOut,
        epClustMed, epClustChan, epClustBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [clust_linkEpisodes] using hfL012_ge)
      (by norm_num [fS01]) (by fin5_m fS01) (by norm_num [fS01, clust_linkEpisodes, epClustOut,
        epClustMed, epClustChan, epClustBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [clust_linkEpisodes] using hfS01_ge)
      (by norm_num [fS02]) (by fin5_m fS02) (by norm_num [fS02, clust_linkEpisodes, epClustOut,
        epClustMed, epClustChan, epClustBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [clust_linkEpisodes] using hfS02_ge)
      (by norm_num [fo1]) (by fin5_m fo1) (by norm_num [fo1, clust_linkEpisodes, epClustOut,
        epClustMed, epClustChan, epClustBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [clust_linkEpisodes] using hfo1_ge)
      (by norm_num [fo2]) (by fin5_m fo2) (by norm_num [fo2, clust_linkEpisodes, epClustOut,
        epClustMed, epClustChan, epClustBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [clust_linkEpisodes] using hfo2_ge)
      (by norm_num [fl1]) (by fin5_m fl1) (by norm_num [fl1, clust_linkEpisodes, epClustOut,
        epClustMed, epClustChan, epClustBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [clust_linkEpisodes] using hfl1_ge)
      (by norm_num [fl2]) (by fin5_m fl2) (by norm_num [fl2, clust_linkEpisodes, epClustOut,
        epClustMed, epClustChan, epClustBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [clust_linkEpisodes] using hfl2_ge)
      (pL01 := 369 / 625000) (pL02 := 2297 / 10 ^ 7) (pL012 := 809 / (2 * 10 ^ 7))
      (pS01 := 799 / 50000) (pS02 := 7067 / 10 ^ 6)
      (pL01D2 := 381 / (25 * 10 ^ 6)) (pL02D1 := 9627 / 10 ^ 10) (pL12D0 := 363 / (5 * 10 ^ 9))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      (abelRelBound_fin5_le (by norm_num [rR, fL01, clust_linkEpisodes, epClustOut, epClustMed,
        epClustChan, epClustBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound]))
      (abelRelBound_fin5_le (by norm_num [rR, fL02, clust_linkEpisodes, epClustOut, epClustMed,
        epClustChan, epClustBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound]))
      (abelRelBound_fin5_le (by norm_num [rR, fL012, clust_linkEpisodes, epClustOut, epClustMed,
        epClustChan, epClustBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound]))
      (abelRelBound_fin5_le (by norm_num [rR, fS01, clust_linkEpisodes, epClustOut, epClustMed,
        epClustChan, epClustBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound]))
      (abelRelBound_fin5_le (by norm_num [rR, fS02, clust_linkEpisodes, epClustOut, epClustMed,
        epClustChan, epClustBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound]))
      (by
        have h1 := abelRelBound_fin5_le (pE := 79 / 62500) (r := rR) (f := fo1) (fTop :=
          epClustOut.load) (q :=
          80821 / 10 ^ 11) (by norm_num [rR, fo1, epClustOut, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        have h2 := abelRelBound_fin5_le (pE := min (79 / 62500) (799 / 50000)) (r := rR) (f :=
          fl1) (fTop := epClustBurst.load) (q :=
          12653 / 10 ^ 9) (by norm_num [rR, fl1, epClustBurst, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        rw [clust_linkEpisodes]; norm_num [epClustOut, epClustMed, epClustChan, epClustBurst,
          TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound] at h1 h2 ⊢; linarith)
      (by
        have h1 := abelRelBound_fin5_le (pE := 4181 / (5 * 10 ^ 7)) (r := rR) (f := fo2) (fTop :=
          epClustOut.load) (q :=
          851 / 10 ^ 11) (by norm_num [rR, fo2, epClustOut, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        have h2 := abelRelBound_fin5_le (pE := min (4181 / (5 * 10 ^ 7)) (7067 / 10 ^ 6)) (r :=
          rR) (f := fl2) (fTop := epClustBurst.load) (q :=
          10463 / (125 * 10 ^ 8)) (by norm_num [rR, fl2, epClustBurst, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        rw [clust_linkEpisodes]; norm_num [epClustOut, epClustMed, epClustChan, epClustBurst,
          TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound] at h1 h2 ⊢; linarith)
      (by
        have h1 := abelRelBound_fin5_le (pE := 5743 / 10 ^ 9) (r := rR) (f := fo1) (fTop :=
          epClustOut.load) (q :=
          70613 / 10 ^ 13) (by norm_num [rR, fo1, epClustOut, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        have h2 := abelRelBound_fin5_le (pE := min (5743 / 10 ^ 9) (799 / 50000)) (r := rR) (f :=
          fl1) (fTop := epClustBurst.load) (q :=
          5749 / 10 ^ 11) (by norm_num [rR, fl1, epClustBurst, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        rw [clust_linkEpisodes]; norm_num [epClustOut, epClustMed, epClustChan, epClustBurst,
          TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound] at h1 h2 ⊢; linarith)
      (by fin_cases s <;> norm_num [fecArqK3MissBound, clusteredWifi, RegimeLayout.link, pairSelect, RegimeLayout.told,
        mkRegimeTold, wifiLink, clusteredWifiLink, clust_linkEpisodes, epClustOut, epClustMed,
        epClustChan, epClustBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound])

/-- Certified `(4 + 2, 4)` MDS-FEC + `K = 3` ARQ per-speaker miss bounds for `clusteredWifi`
under `lowLatencyWeights` at `piecewiseGrid5 ⟨120, _⟩ = 5` (`δ = 8 / 5`). -/
theorem clusteredWifi_lowLatency_evalMiss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior clusteredWifi.told (mkRegimeMember clusteredWifi) P D)
    {ι₀ ι₁ : Type*} {st₀ : ι₀ → Time} {sq₀ : ι₀ → ℕ} {sym₀ : Fin (4 + 2) → ι₀}
    {ℓ₀ : Fin (4 + 2)} {att₀ : ℕ → ι₀} {tCap₀ : Time} {m₀ : Set Ω}
    {st₁ : ι₁ → Time} {sq₁ : ι₁ → ℕ} {sym₁ : Fin (4 + 2) → ι₁}
    {ℓ₁ : Fin (4 + 2)} {att₁ : ℕ → ι₁} {tCap₁ : Time} {m₁ : Set Ω}
    (hsch₀ :
      EvalLinkSchedule clusteredWifi 0 (piecewiseGrid5 ⟨120,
      by decide⟩) 3 (8 / 5) st₀ sq₀ sym₀ ℓ₀ att₀ tCap₀ D m₀)
    (hsch₁ :
      EvalLinkSchedule clusteredWifi 1 (piecewiseGrid5 ⟨120,
      by decide⟩) 3 (8 / 5) st₁ sq₁ sym₁ ℓ₁ att₁ tCap₁ D m₁) :
    P m₀ ≤ ENNReal.ofReal (2369 / (25 * 10 ^ 6)) ∧ P m₁ ≤ ENNReal.ofReal (2369 / (25 * 10 ^ 6)) :=
  ⟨cl_ll_spk_miss_le hD 0 hsch₀, cl_ll_spk_miss_le hD 1 hsch₁⟩

/-- Certified `coupledObj` upper bound for `clusteredWifi` under `lowLatencyWeights` on
  `piecewiseGrid5`
at `j = 120` (`L = 5`, `J ≤ 48372 / 5`), for constant-level and `coupledGridOpt`. -/
theorem clusteredWifi_lowLatency_evalCoupledObj_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Dw : Ω → Draw (Fin 3) 2} (hD : Prior clusteredWifi.told (mkRegimeMember clusteredWifi) P Dw)
    {ι₀ ι₁ : Type*} {st₀ : ι₀ → Time} {sq₀ : ι₀ → ℕ} {sym₀ : Fin (4 + 2) → ι₀}
    {ℓ₀ : Fin (4 + 2)} {att₀ : ℕ → ι₀} {tCap₀ : Time} {m₀ : Set Ω}
    {st₁ : ι₁ → Time} {sq₁ : ι₁ → ℕ} {sym₁ : Fin (4 + 2) → ι₁}
    {ℓ₁ : Fin (4 + 2)} {att₁ : ℕ → ι₁} {tCap₁ : Time} {m₁ : Set Ω}
    (hsch₀ :
      EvalLinkSchedule clusteredWifi 0 (piecewiseGrid5 ⟨120,
      by decide⟩) 3 (8 / 5) st₀ sq₀ sym₀ ℓ₀ att₀ tCap₀ Dw m₀)
    (hsch₁ :
      EvalLinkSchedule clusteredWifi 1 (piecewiseGrid5 ⟨120,
      by decide⟩) 3 (8 / 5) st₁ sq₁ sym₁ ℓ₁ att₁ tCap₁ Dw m₁)
    {D : Fin 2 → ℝ → ℝ}
    (hD₀ : D 0 (piecewiseGrid5 ⟨120,
      by decide⟩) ≤ evalMissWeight clusteredWifi lowLatencyWeights * (P m₀).toReal)
    (hD₁ : D 1 (piecewiseGrid5 ⟨120,
      by decide⟩) ≤ evalMissWeight clusteredWifi lowLatencyWeights * (P m₁).toReal) :
    coupledObj 2 lowLatencyWeights (1 / 20) D (fun _ => piecewiseGrid5 ⟨120, by decide⟩) ≤ 48372 / 5
    ∧ coupledObj 2 lowLatencyWeights (1 / 20) D (coupledGridOpt lowLatencyWeights
      (1 / 20) piecewiseGrid5 D) ≤ 48372 / 5 := by
  have _ := hD.prob
  obtain ⟨hm₀, hm₁⟩ := clusteredWifi_lowLatency_evalMiss_le hD hsch₀ hsch₁
  exact evalCoupledObj_of_miss_le clusteredWifi lowLatencyWeights ⟨120,
    by decide⟩ (by norm_num) (by norm_num) hm₀ hm₁ hD₀ hD₁
    (by rw [evalMissWeight_lowLatency]; norm_num [Optimal.V2.levelPenalty, lowLatencyWeights,
    piecewiseGrid5])

private def cl_ls_s1_dsym_u₁ : Fin 7 → ℝ := ![
    1 / 500, 701 / (25 * 10 ^ 9), 193 / (2 * 10 ^ 14), 1127 / (5 * 10 ^ 18), 1397 / (5 * 10 ^ 21),
    9 / (78125 * 10 ^ 17), 9 / (8 * 10 ^ 23)]

private def cl_ls_s1_dsym_v₂ : Fin 7 → ℝ := ![
    1 / 100, 249 / (2 * 10 ^ 6), 1613 / 10 ^ 9, 159 / (625 * 10 ^ 7), 67 / (125 * 10 ^ 9),
    191 / (125 * 10 ^ 11), 359 / (625 * 10 ^ 12)]

private def cl_ls_s1_dsym_u₂ : Fin 7 → ℝ := ![
    599 / 50000, 1443 / 10 ^ 7, 93 / (5 * 10 ^ 7), 1431 / (5 * 10 ^ 10), 5859 / 10 ^ 13,
    1633 / 10 ^ 14, 6039 / 10 ^ 16]

private def cl_ls_s1_dsym_v₃ : Fin 7 → ℝ := ![
    17 / 500, 933 / 50000, 303 / 25000, 1577 / (2 * 10 ^ 5), 5143 / 10 ^ 6, 3363 / 10 ^ 6,
    441 / (2 * 10 ^ 5)]

private def cl_ls_s1_dsym_u₃ : Fin 7 → ℝ := ![
    2279 / 50000, 1899 / 10 ^ 5, 1221 / 10 ^ 5, 7937 / 10 ^ 6, 5177 / 10 ^ 6, 677 / (2 * 10 ^ 5),
    111 / 50000]

private def cl_ls_s1_dsym_v₄ : Fin 7 → ℝ := ![
    7 / 250, 3781 / (5 * 10 ^ 5), 129 / 50000, 1117 / 1250000, 197 / 625000, 71 / 625000,
    4187 / 10 ^ 8]

private def cl_ls_s1_dsym_u₄ : Fin 7 → ℝ := ![
    7231 / 10 ^ 5, 337 / 12500, 1507 / 10 ^ 5, 903 / 10 ^ 5, 5629 / 10 ^ 6, 359 / 10 ^ 5,
    2323 / 10 ^ 6]

private def cl_ls_s1_dsym_v₅ : Fin 7 → ℝ := ![
    1 / 120000, 111 / (625 * 10 ^ 28), 1381 / 10 ^ 40, 407 / (2 * 10 ^ 44), 3609 / (5 * 10 ^ 48),
    1491 / 10 ^ 51, 1889 / (2 * 10 ^ 53)]

private theorem cl_ls_s1_dsym_hu₁ : ∀ k : Fin 7,
    min epLapHost.load (epLapHost.longer expNegQuad ((k.val : ℝ) * (2557999 / 11347200)))
      ≤ cl_ls_s1_dsym_u₁ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ml0 epLapHost cl_ls_s1_dsym_u₁
  · ml1 epLapHost_valid epLapHost cl_ls_s1_dsym_u₁, 60241 / 10 ^ 6, 84107 / 10 ^ 6
  · ml1 epLapHost_valid epLapHost cl_ls_s1_dsym_u₁, 45027 / 10 ^ 7, 1259 / 156250
  · ml1 epLapHost_valid epLapHost cl_ls_s1_dsym_u₁, 27211 / (5 * 10 ^ 7), 1377 / 1250000
  · ml1 epLapHost_valid epLapHost cl_ls_s1_dsym_u₁, 629 / 6250000, 21631 / 10 ^ 8
  · ml1 epLapHost_valid epLapHost cl_ls_s1_dsym_u₁, 5053 / (2 * 10 ^ 8), 56127 / 10 ^ 9
  · ml1 epLapHost_valid epLapHost cl_ls_s1_dsym_u₁, 39469 / (5 * 10 ^ 9), 3579 / (2 * 10 ^ 8)

private theorem cl_ls_s1_dsym_hv₂ : ∀ k : Fin 7,
    scaledLonger 1 epWifiLink expNegQuad ((k.val : ℝ) * (2557999 / 11347200))
      ≤ cl_ls_s1_dsym_v₂ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epWifiLink cl_ls_s1_dsym_v₂
  · sl1 epWifiLink_valid epWifiLink cl_ls_s1_dsym_v₂, 32397 / 10 ^ 5, 10147 / 25000
  · sl1 epWifiLink_valid epWifiLink cl_ls_s1_dsym_v₂, 10519 / 10 ^ 5, 16483 / 10 ^ 5
  · sl1 epWifiLink_valid epWifiLink cl_ls_s1_dsym_v₂, 34779 / 10 ^ 6, 67311 / 10 ^ 6
  · sl1 epWifiLink_valid epWifiLink cl_ls_s1_dsym_v₂, 3017 / 250000, 28007 / 10 ^ 6
  · sl1 epWifiLink_valid epWifiLink cl_ls_s1_dsym_v₂, 45027 / 10 ^ 7, 3017 / 250000
  · sl1 epWifiLink_valid epWifiLink cl_ls_s1_dsym_v₂, 2279 / 1250000, 54487 / 10 ^ 7

private theorem cl_ls_s1_dsym_hv₃ : ∀ k : Fin 7,
    scaledLonger 1 epClustMed expNegQuad ((k.val : ℝ) * (2557999 / 11347200))
      ≤ cl_ls_s1_dsym_v₃ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epClustMed cl_ls_s1_dsym_v₃
  · sl2 epClustMed_valid epClustMed cl_ls_s1_dsym_v₃, 60241 / 10 ^ 6, 89341 / 10 ^ 5, 46077 / 50000
  · sl2 epClustMed_valid epClustMed cl_ls_s1_dsym_v₃, 45027 / 10 ^ 7, 39909 / 50000, 84923 / 10 ^ 5
  · sl2 epClustMed_valid epClustMed cl_ls_s1_dsym_v₃, 27211 / (5 * 10 ^ 7), 7131 / 10000, 78259 / 10 ^ 5
  · sl2 epClustMed_valid epClustMed cl_ls_s1_dsym_v₃, 629 / 6250000, 63709 / 10 ^ 5, 36059 / 50000
  · sl2 epClustMed_valid epClustMed cl_ls_s1_dsym_v₃, 5053 / (2 * 10 ^ 8), 28459 / 50000, 66459 / 10 ^ 5
  · sl2 epClustMed_valid epClustMed cl_ls_s1_dsym_v₃, 39469 / (5 * 10 ^ 9), 50851 / 10 ^ 5, 15311 / 25000

private theorem cl_ls_s1_dsym_hv₄ : ∀ k : Fin 7,
    scaledLonger (1 / 5 : ℝ) epClustChan expNegQuad ((k.val : ℝ) * (2557999 / 11347200))
      ≤ cl_ls_s1_dsym_v₄ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epClustChan cl_ls_s1_dsym_v₄
  · sl2 epClustChan_valid epClustChan cl_ls_s1_dsym_v₄, 60241 / 10 ^ 6, 18861 / 25000, 40819 / 50000
  · sl2 epClustChan_valid epClustChan cl_ls_s1_dsym_v₄, 45027 / 10 ^ 7, 28459 / 50000, 66647 / 10 ^ 5
  · sl2 epClustChan_valid epClustChan cl_ls_s1_dsym_v₄, 27211 / (5 * 10 ^ 7), 42941 / 10 ^ 5, 6801 / 12500
  · sl2 epClustChan_valid epClustChan cl_ls_s1_dsym_v₄, 629 / 6250000, 32397 / 10 ^ 5, 22209 / 50000
  · sl2 epClustChan_valid epClustChan cl_ls_s1_dsym_v₄, 5053 / (2 * 10 ^ 8), 6111 / 25000, 18131 / 50000
  · sl2 epClustChan_valid epClustChan cl_ls_s1_dsym_v₄, 39469 / (5 * 10 ^ 9), 9223 / 50000, 7401 / 25000

private theorem cl_ls_s1_dsym_hv₅ : ∀ k : Fin 7,
    scaledLonger 1 epRtHost expNegQuad ((k.val : ℝ) * (2557999 / 11347200))
      ≤ cl_ls_s1_dsym_v₅ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epRtHost cl_ls_s1_dsym_v₅
  · sl1 epRtHost_valid epRtHost cl_ls_s1_dsym_v₅, 6019 / (5 * 10 ^ 9), 12997 / (25 * 10 ^ 8)
  · sl1 epRtHost_valid epRtHost cl_ls_s1_dsym_v₅, 5647 / (5 * 10 ^ 11), 25769 / (5 * 10 ^ 11)
  · sl1 epRtHost_valid epRtHost cl_ls_s1_dsym_v₅, 1749 / (25 * 10 ^ 11), 6487 / (2 * 10 ^ 12)
  · sl1 epRtHost_valid epRtHost cl_ls_s1_dsym_v₅, 95999 / 10 ^ 15, 1121 / (25 * 10 ^ 11)
  · sl1 epRtHost_valid epRtHost cl_ls_s1_dsym_v₅, 1279 / (625 * 10 ^ 11), 95999 / 10 ^ 15
  · sl1 epRtHost_valid epRtHost cl_ls_s1_dsym_v₅, 57729 / 10 ^ 16, 27159 / 10 ^ 15

private theorem cl_ls_s1_dsym {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior clusteredWifi.told (mkRegimeMember clusteredWifi) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember clusteredWifi) (D ω) 0
        (clusteredWifi.told.host s) t q (14051 / 9600 - 4 / 125)} ≤ ENNReal.ofReal (297 / 125000) := by
  have hne : (0 : Fin 3) ≠ clusteredWifi.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember clusteredWifi).roundTrip 0 (clusteredWifi.told.host s) = 1 / 125 := by
    fin_cases s <;> rfl
  have hsc : (mkRegimeMember clusteredWifi).stormCoupling 0 (clusteredWifi.told.host s) = 1 := by
    fin_cases s <;> norm_num [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
      offDiagonal]
  have hcc :
    (mkRegimeMember clusteredWifi).channelCoupling 0 (clusteredWifi.told.host s) = 1 / 5 := by
    fin_cases s <;> norm_num [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
      offDiagonal]
  have hsf : (mkRegimeMember clusteredWifi).stormJitterFactor 0 (clusteredWifi.told.host s) = 2 :=
    by
    fin_cases s <;> norm_num [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
      offDiagonal]
  have hcf :
    (mkRegimeMember clusteredWifi).channelJitterFactor 0 (clusteredWifi.told.host s) = 2 := by
    fin_cases s <;> norm_num [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
      offDiagonal]
  have hu₁ : ∀ k :
    Fin 7,
    min (clust_delaySpecs s).hostTx.load ((clust_delaySpecs s).hostTx.longer expNegQuad ((k.val :
    ℝ) * (2557999 / 11347200))) ≤ cl_ls_s1_dsym_u₁ k := by
    dsimp only [clust_delaySpecs]; exact cl_ls_s1_dsym_hu₁
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (clust_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (2557999 / 11347200)) ≤ cl_ls_s1_dsym_v₂ k := by
    dsimp only [clust_delaySpecs]; exact cl_ls_s1_dsym_hv₂
  have hv₃ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember clusteredWifi).stormCoupling 0 (clusteredWifi.told.host s))
    (clust_delaySpecs s).mediumStorm expNegQuad ((k.val : ℝ) * (2557999 / 11347200)) ≤ cl_ls_s1_dsym_v₃ k := by
    rw [hsc]; dsimp only [clust_delaySpecs]; exact cl_ls_s1_dsym_hv₃
  have hv₄ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember clusteredWifi).channelCoupling 0 (clusteredWifi.told.host s))
    (clust_delaySpecs s).channelStorm expNegQuad ((k.val : ℝ) * (2557999 / 11347200)) ≤ cl_ls_s1_dsym_v₄ k := by
    rw [hcc]; dsimp only [clust_delaySpecs]; exact cl_ls_s1_dsym_hv₄
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (clust_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (2557999 / 11347200)) ≤ cl_ls_s1_dsym_v₅ k := by
    dsimp only [clust_delaySpecs]; exact cl_ls_s1_dsym_hv₅
  have hstep2 : ∀ k : Fin 7, abelConvAt cl_ls_s1_dsym_u₁ cl_ls_s1_dsym_v₂ k ≤ cl_ls_s1_dsym_u₂ k := by abel7 cl_ls_s1_dsym_u₁ cl_ls_s1_dsym_v₂ cl_ls_s1_dsym_u₂
  have hstep3 : ∀ k : Fin 7, abelConvAt cl_ls_s1_dsym_u₂ cl_ls_s1_dsym_v₃ k ≤ cl_ls_s1_dsym_u₃ k := by abel7 cl_ls_s1_dsym_u₂ cl_ls_s1_dsym_v₃ cl_ls_s1_dsym_u₃
  have hstep4 : ∀ k : Fin 7, abelConvAt cl_ls_s1_dsym_u₃ cl_ls_s1_dsym_v₄ k ≤ cl_ls_s1_dsym_u₄ k := by abel7 cl_ls_s1_dsym_u₃ cl_ls_s1_dsym_v₄ cl_ls_s1_dsym_u₄
  have hstep5 : abelConvAt cl_ls_s1_dsym_u₄ cl_ls_s1_dsym_v₅ (Fin.last 6) ≤ 581 / 250000 :=
    abelConvAt_last_fin7 (by norm_num [cl_ls_s1_dsym_u₄, cl_ls_s1_dsym_v₅])
  mkj hj00 clust_jitterRates, clust_jitterRates s, 1, 450, 14 / 197, 74321 / 10 ^ 8, 1009 / 10 ^ 13
  mkj hj10 clust_jitterRates, clust_jitterRates s, 3, 150, 14 / 197, 4377 / 62500, 4757 / 10 ^ 7
  mkj hj01 clust_jitterRates, clust_jitterRates s, 3, 150, 14 / 197, 4377 / 62500, 4757 / 10 ^ 7
  mkj hj11 clust_jitterRates, clust_jitterRates s, 5, 85, 14 / 197, 5523 / 25000, 1143 / 50000
  exact obsDelay6_fullStorm_le hD hne (clust_delaySpecs s) (clust_jitterRates s)
    (h := 2557999 / 11347200) (B_jit := 14 / 197) (q_ep := 581 / 250000) (q_jit :=
      2563 / (5 * 10 ^ 7))
    (θ₀₀ := 450) (θ₁₀ := 150) (θ₀₁ := 150) (θ₁₁ := 85)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p cl_ls_s1_dsym_u₁) (by fin7_p cl_ls_s1_dsym_v₂) (by fin7_p cl_ls_s1_dsym_v₂) (by fin7_a cl_ls_s1_dsym_v₂) (by fin7_p cl_ls_s1_dsym_u₂)
    (by fin7_p cl_ls_s1_dsym_v₃) (by fin7_p cl_ls_s1_dsym_v₃) (by fin7_a cl_ls_s1_dsym_v₃) (by fin7_p cl_ls_s1_dsym_u₃)
    (by fin7_p cl_ls_s1_dsym_v₄) (by fin7_p cl_ls_s1_dsym_v₄) (by fin7_a cl_ls_s1_dsym_v₄) (by fin7_p cl_ls_s1_dsym_u₄)
    (by fin7_p cl_ls_s1_dsym_v₅) (by fin7_p cl_ls_s1_dsym_v₅) (by fin7_a cl_ls_s1_dsym_v₅)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₃ hstep3 hv₄ hstep4 hv₅ hstep5
    (by norm_num [clust_jitterRates]) (by rw [hsf]; norm_num [clust_jitterRates])
    (by rw [hcf]; norm_num [clust_jitterRates]) (by rw [hsf, hcf]; norm_num [clust_jitterRates])
    (by
      rw [hsf, hcf]; norm_num only
      have hlm : (clust_delaySpecs s).mediumStorm.load = 17 / 500 := by
        norm_num [clust_delaySpecs, epClustMed, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      have hlc : (clust_delaySpecs s).channelStorm.load = 7 / 250 := by
        norm_num [clust_delaySpecs, epClustChan, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      rw [hlm, hlc]; linarith [hj00, hj10, hj01, hj11])
    (by norm_num) t q

private def cl_ls_s1_d0_u₁ : Fin 7 → ℝ := ![
    1 / 500, 2191 / 10 ^ 11, 3179 / (5 * 10 ^ 15), 1371 / 10 ^ 19, 327 / (2 * 10 ^ 21),
    1649 / (25 * 10 ^ 23), 1589 / (25 * 10 ^ 25)]

private def cl_ls_s1_d0_v₂ : Fin 7 → ℝ := ![
    1 / 100, 141 / 1250000, 1333 / 10 ^ 9, 1943 / 10 ^ 11, 3849 / 10 ^ 13, 261 / (25 * 10 ^ 12),
    471 / (125 * 10 ^ 13)]

private def cl_ls_s1_d0_u₂ : Fin 7 → ℝ := ![
    599 / 50000, 663 / (5 * 10 ^ 6), 1557 / 10 ^ 9, 1103 / (5 * 10 ^ 10), 4231 / 10 ^ 13,
    1119 / 10 ^ 14, 397 / 10 ^ 15]

private def cl_ls_s1_d0_v₃ : Fin 7 → ℝ := ![
    17 / 500, 231 / 12500, 1189 / 10 ^ 5, 7661 / 10 ^ 6, 99 / 20000, 3207 / 10 ^ 6, 2083 / 10 ^ 6]

private def cl_ls_s1_d0_u₃ : Fin 7 → ℝ := ![
    2279 / 50000, 47 / 2500, 599 / 50000, 7713 / 10 ^ 6, 623 / 125000, 3229 / 10 ^ 6, 2097 / 10 ^ 6]

private def cl_ls_s1_d0_v₄ : Fin 7 → ℝ := ![
    7 / 250, 7381 / 10 ^ 6, 123 / 50000, 333 / (4 * 10 ^ 5), 2873 / 10 ^ 7, 507 / (5 * 10 ^ 6),
    3669 / 10 ^ 8]

private def cl_ls_s1_d0_u₄ : Fin 7 → ℝ := ![
    7231 / 10 ^ 5, 133 / 5000, 46 / 3125, 1093 / 125000, 2703 / (5 * 10 ^ 5), 3419 / 10 ^ 6,
    137 / 62500]

private def cl_ls_s1_d0_v₅ : Fin 7 → ℝ := ![
    1 / 120000, 9869 / 10 ^ 33, 7531 / 10 ^ 41, 221 / (2 * 10 ^ 44), 3907 / 10 ^ 49,
    4029 / (5 * 10 ^ 51), 51 / 10 ^ 52]

private theorem cl_ls_s1_d0_hu₁ : ∀ k : Fin 7,
    min epLapHost.load (epLapHost.longer expNegQuad ((k.val : ℝ) * (730181 / 3168000)))
      ≤ cl_ls_s1_d0_u₁ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ml0 epLapHost cl_ls_s1_d0_u₁
  · ml1 epLapHost_valid epLapHost cl_ls_s1_d0_u₁, 28307 / (5 * 10 ^ 5), 79601 / 10 ^ 6
  · ml1 epLapHost_valid epLapHost cl_ls_s1_d0_u₁, 40519 / 10 ^ 7, 36537 / (5 * 10 ^ 6)
  · ml1 epLapHost_valid epLapHost cl_ls_s1_d0_u₁, 12001 / (25 * 10 ^ 6), 97697 / 10 ^ 8
  · ml1 epLapHost_valid epLapHost cl_ls_s1_d0_u₁, 87929 / 10 ^ 9, 4743 / (25 * 10 ^ 6)
  · ml1 epLapHost_valid epLapHost cl_ls_s1_d0_u₁, 10981 / (5 * 10 ^ 8), 1957 / (4 * 10 ^ 7)
  · ml1 epLapHost_valid epLapHost cl_ls_s1_d0_u₁, 68403 / 10 ^ 10, 777 / (5 * 10 ^ 7)

private theorem cl_ls_s1_d0_hv₂ : ∀ k : Fin 7,
    scaledLonger 1 epWifiLink expNegQuad ((k.val : ℝ) * (730181 / 3168000))
      ≤ cl_ls_s1_d0_v₂ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epWifiLink cl_ls_s1_d0_v₂
  · sl1 epWifiLink_valid epWifiLink cl_ls_s1_d0_v₂, 7897 / 25000, 1591 / 4000
  · sl1 epWifiLink_valid epWifiLink cl_ls_s1_d0_v₂, 2501 / 25000, 15831 / 10 ^ 5
  · sl1 epWifiLink_valid epWifiLink cl_ls_s1_d0_v₂, 4041 / 125000, 12681 / (2 * 10 ^ 5)
  · sl1 epWifiLink_valid epWifiLink cl_ls_s1_d0_v₂, 11011 / 10 ^ 6, 25927 / 10 ^ 6
  · sl1 epWifiLink_valid epWifiLink cl_ls_s1_d0_v₂, 40519 / 10 ^ 7, 11011 / 10 ^ 6
  · sl1 epWifiLink_valid epWifiLink cl_ls_s1_d0_v₂, 4061 / (25 * 10 ^ 5), 49151 / 10 ^ 7

private theorem cl_ls_s1_d0_hv₃ : ∀ k : Fin 7,
    scaledLonger 1 epClustMed expNegQuad ((k.val : ℝ) * (730181 / 3168000))
      ≤ cl_ls_s1_d0_v₃ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epClustMed cl_ls_s1_d0_v₃
  · sl2 epClustMed_valid epClustMed cl_ls_s1_d0_v₃, 28307 / (5 * 10 ^ 5), 17823 / 20000, 18397 / 20000
  · sl2 epClustMed_valid epClustMed cl_ls_s1_d0_v₃, 40519 / 10 ^ 7, 15883 / 20000, 21153 / 25000
  · sl2 epClustMed_valid epClustMed cl_ls_s1_d0_v₃, 12001 / (25 * 10 ^ 6), 70771 / 10 ^ 5, 7783 / 10000
  · sl2 epClustMed_valid epClustMed cl_ls_s1_d0_v₃, 87929 / 10 ^ 9, 63067 / 10 ^ 5, 71591 / 10 ^ 5
  · sl2 epClustMed_valid epClustMed cl_ls_s1_d0_v₃, 10981 / (5 * 10 ^ 8), 56203 / 10 ^ 5, 65853 / 10 ^ 5
  · sl2 epClustMed_valid epClustMed cl_ls_s1_d0_v₃, 68403 / 10 ^ 10, 10017 / 20000, 30287 / 50000

private theorem cl_ls_s1_d0_hv₄ : ∀ k : Fin 7,
    scaledLonger (1 / 5 : ℝ) epClustChan expNegQuad ((k.val : ℝ) * (730181 / 3168000))
      ≤ cl_ls_s1_d0_v₄ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epClustChan cl_ls_s1_d0_v₄
  · sl2 epClustChan_valid epClustChan cl_ls_s1_d0_v₄, 28307 / (5 * 10 ^ 5), 74969 / 10 ^ 5, 81267 / 10 ^ 5
  · sl2 epClustChan_valid epClustChan cl_ls_s1_d0_v₄, 40519 / 10 ^ 7, 56203 / 10 ^ 5, 66043 / 10 ^ 5
  · sl2 epClustChan_valid epClustChan cl_ls_s1_d0_v₄, 12001 / (25 * 10 ^ 6), 21067 / 50000, 53671 / 10 ^ 5
  · sl2 epClustChan_valid epClustChan cl_ls_s1_d0_v₄, 87929 / 10 ^ 9, 7897 / 25000, 1363 / 3125
  · sl2 epClustChan_valid epClustChan cl_ls_s1_d0_v₄, 10981 / (5 * 10 ^ 8), 5921 / 25000, 17723 / 50000
  · sl2 epClustChan_valid epClustChan cl_ls_s1_d0_v₄, 68403 / 10 ^ 10, 17761 / 10 ^ 5, 28807 / 10 ^ 5

private theorem cl_ls_s1_d0_hv₅ : ∀ k : Fin 7,
    scaledLonger 1 epRtHost expNegQuad ((k.val : ℝ) * (730181 / 3168000))
      ≤ cl_ls_s1_d0_v₅ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epRtHost cl_ls_s1_d0_v₅
  · sl1 epRtHost_valid epRtHost cl_ls_s1_d0_v₅, 5197 / (5 * 10 ^ 9), 2813 / (625 * 10 ^ 6)
  · sl1 epRtHost_valid epRtHost cl_ls_s1_d0_v₅, 97063 / 10 ^ 13, 44341 / 10 ^ 12
  · sl1 epRtHost_valid epRtHost cl_ls_s1_d0_v₅, 12009 / (2 * 10 ^ 13), 1741 / (625 * 10 ^ 9)
  · sl1 epRtHost_valid epRtHost cl_ls_s1_d0_v₅, 4117 / (5 * 10 ^ 13), 38479 / 10 ^ 14
  · sl1 epRtHost_valid epRtHost cl_ls_s1_d0_v₅, 8773 / (5 * 10 ^ 14), 4117 / (5 * 10 ^ 13)
  · sl1 epRtHost_valid epRtHost cl_ls_s1_d0_v₅, 9897 / (2 * 10 ^ 15), 2911 / (125 * 10 ^ 12)

private theorem cl_ls_s1_d0 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior clusteredWifi.told (mkRegimeMember clusteredWifi) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember clusteredWifi) (D ω) 0
        (clusteredWifi.told.host s) t q (14051 / 9600)} ≤ ENNReal.ofReal (447 / (2 * 10 ^ 5)) := by
  have hne : (0 : Fin 3) ≠ clusteredWifi.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember clusteredWifi).roundTrip 0 (clusteredWifi.told.host s) = 1 / 125 := by
    fin_cases s <;> rfl
  have hsc : (mkRegimeMember clusteredWifi).stormCoupling 0 (clusteredWifi.told.host s) = 1 := by
    fin_cases s <;> norm_num [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
      offDiagonal]
  have hcc :
    (mkRegimeMember clusteredWifi).channelCoupling 0 (clusteredWifi.told.host s) = 1 / 5 := by
    fin_cases s <;> norm_num [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
      offDiagonal]
  have hsf : (mkRegimeMember clusteredWifi).stormJitterFactor 0 (clusteredWifi.told.host s) = 2 :=
    by
    fin_cases s <;> norm_num [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
      offDiagonal]
  have hcf :
    (mkRegimeMember clusteredWifi).channelJitterFactor 0 (clusteredWifi.told.host s) = 2 := by
    fin_cases s <;> norm_num [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
      offDiagonal]
  have hu₁ : ∀ k :
    Fin 7,
    min (clust_delaySpecs s).hostTx.load ((clust_delaySpecs s).hostTx.longer expNegQuad ((k.val :
    ℝ) * (730181 / 3168000))) ≤ cl_ls_s1_d0_u₁ k := by
    dsimp only [clust_delaySpecs]; exact cl_ls_s1_d0_hu₁
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (clust_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (730181 / 3168000)) ≤ cl_ls_s1_d0_v₂ k := by
    dsimp only [clust_delaySpecs]; exact cl_ls_s1_d0_hv₂
  have hv₃ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember clusteredWifi).stormCoupling 0 (clusteredWifi.told.host s))
    (clust_delaySpecs s).mediumStorm expNegQuad ((k.val : ℝ) * (730181 / 3168000)) ≤ cl_ls_s1_d0_v₃ k := by
    rw [hsc]; dsimp only [clust_delaySpecs]; exact cl_ls_s1_d0_hv₃
  have hv₄ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember clusteredWifi).channelCoupling 0 (clusteredWifi.told.host s))
    (clust_delaySpecs s).channelStorm expNegQuad ((k.val : ℝ) * (730181 / 3168000)) ≤ cl_ls_s1_d0_v₄ k := by
    rw [hcc]; dsimp only [clust_delaySpecs]; exact cl_ls_s1_d0_hv₄
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (clust_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (730181 / 3168000)) ≤ cl_ls_s1_d0_v₅ k := by
    dsimp only [clust_delaySpecs]; exact cl_ls_s1_d0_hv₅
  have hstep2 : ∀ k : Fin 7, abelConvAt cl_ls_s1_d0_u₁ cl_ls_s1_d0_v₂ k ≤ cl_ls_s1_d0_u₂ k := by abel7 cl_ls_s1_d0_u₁ cl_ls_s1_d0_v₂ cl_ls_s1_d0_u₂
  have hstep3 : ∀ k : Fin 7, abelConvAt cl_ls_s1_d0_u₂ cl_ls_s1_d0_v₃ k ≤ cl_ls_s1_d0_u₃ k := by abel7 cl_ls_s1_d0_u₂ cl_ls_s1_d0_v₃ cl_ls_s1_d0_u₃
  have hstep4 : ∀ k : Fin 7, abelConvAt cl_ls_s1_d0_u₃ cl_ls_s1_d0_v₄ k ≤ cl_ls_s1_d0_u₄ k := by abel7 cl_ls_s1_d0_u₃ cl_ls_s1_d0_v₄ cl_ls_s1_d0_u₄
  have hstep5 : abelConvAt cl_ls_s1_d0_u₄ cl_ls_s1_d0_v₅ (Fin.last 6) ≤ 2193 / 10 ^ 6 :=
    abelConvAt_last_fin7 (by norm_num [cl_ls_s1_d0_u₄, cl_ls_s1_d0_v₅])
  mkj hj00 clust_jitterRates, clust_jitterRates s, 1, 450, 4 / 55, 65367 / 10 ^ 8,
    1509 / (25 * 10 ^ 12)
  mkj hj10 clust_jitterRates, clust_jitterRates s, 3, 150, 4 / 55, 3293 / 50000, 3721 / 10 ^ 7
  mkj hj01 clust_jitterRates, clust_jitterRates s, 3, 150, 4 / 55, 3293 / 50000, 3721 / 10 ^ 7
  mkj hj11 clust_jitterRates, clust_jitterRates s, 5, 85, 4 / 55, 10663 / 50000, 397 / 20000
  exact obsDelay6_fullStorm_le hD hne (clust_delaySpecs s) (clust_jitterRates s)
    (h := 730181 / 3168000) (B_jit := 4 / 55) (q_ep := 2193 / 10 ^ 6) (q_jit := 4197 / 10 ^ 8)
    (θ₀₀ := 450) (θ₁₀ := 150) (θ₀₁ := 150) (θ₁₁ := 85)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p cl_ls_s1_d0_u₁) (by fin7_p cl_ls_s1_d0_v₂) (by fin7_p cl_ls_s1_d0_v₂) (by fin7_a cl_ls_s1_d0_v₂) (by fin7_p cl_ls_s1_d0_u₂)
    (by fin7_p cl_ls_s1_d0_v₃) (by fin7_p cl_ls_s1_d0_v₃) (by fin7_a cl_ls_s1_d0_v₃) (by fin7_p cl_ls_s1_d0_u₃)
    (by fin7_p cl_ls_s1_d0_v₄) (by fin7_p cl_ls_s1_d0_v₄) (by fin7_a cl_ls_s1_d0_v₄) (by fin7_p cl_ls_s1_d0_u₄)
    (by fin7_p cl_ls_s1_d0_v₅) (by fin7_p cl_ls_s1_d0_v₅) (by fin7_a cl_ls_s1_d0_v₅)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₃ hstep3 hv₄ hstep4 hv₅ hstep5
    (by norm_num [clust_jitterRates]) (by rw [hsf]; norm_num [clust_jitterRates])
    (by rw [hcf]; norm_num [clust_jitterRates]) (by rw [hsf, hcf]; norm_num [clust_jitterRates])
    (by
      rw [hsf, hcf]; norm_num only
      have hlm : (clust_delaySpecs s).mediumStorm.load = 17 / 500 := by
        norm_num [clust_delaySpecs, epClustMed, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      have hlc : (clust_delaySpecs s).channelStorm.load = 7 / 250 := by
        norm_num [clust_delaySpecs, epClustChan, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      rw [hlm, hlc]; linarith [hj00, hj10, hj01, hj11])
    (by norm_num) t q

private def cl_ls_s1_d1_u₁ : Fin 7 → ℝ := ![
    1 / 500, 387 / (2 * 10 ^ 8), 2087 / 10 ^ 12, 29 / (78125 * 10 ^ 8), 701 / (5 * 10 ^ 16),
    221 / (2 * 10 ^ 18), 1623 / 10 ^ 21]

private def cl_ls_s1_d1_v₂ : Fin 7 → ℝ := ![
    1 / 100, 6691 / 10 ^ 7, 109 / (25 * 10 ^ 5), 1481 / (5 * 10 ^ 8), 1077 / (5 * 10 ^ 9),
    1727 / 10 ^ 11, 777 / (5 * 10 ^ 11)]

private def cl_ls_s1_d1_u₂ : Fin 7 → ℝ := ![
    599 / 50000, 6897 / 10 ^ 7, 561 / (125 * 10 ^ 5), 609 / (2 * 10 ^ 8), 221 / 10 ^ 9,
    221 / (125 * 10 ^ 8), 793 / (5 * 10 ^ 11)]

private def cl_ls_s1_d1_v₃ : Fin 7 → ℝ := ![
    17 / 500, 2201 / 10 ^ 5, 1683 / 10 ^ 5, 161 / 12500, 9867 / 10 ^ 6, 1513 / (2 * 10 ^ 5),
    1451 / 250000]

private def cl_ls_s1_d1_u₃ : Fin 7 → ℝ := ![
    2279 / 50000, 1141 / 50000, 339 / 20000, 647 / 50000, 9907 / 10 ^ 6, 1519 / (2 * 10 ^ 5),
    5827 / 10 ^ 6]

private def cl_ls_s1_d1_v₄ : Fin 7 → ℝ := ![
    7 / 250, 143 / 12500, 5843 / 10 ^ 6, 3003 / 10 ^ 6, 97 / 62500, 8071 / 10 ^ 7,
    1057 / (25 * 10 ^ 5)]

private def cl_ls_s1_d1_u₄ : Fin 7 → ℝ := ![
    7231 / 10 ^ 5, 1719 / 50000, 287 / 12500, 403 / 25000, 1163 / 10 ^ 5, 4271 / (5 * 10 ^ 5),
    1591 / 250000]

private def cl_ls_s1_d1_v₅ : Fin 7 → ℝ := ![
    1 / 120000, 431 / 10 ^ 26, 593 / 10 ^ 34, 257 / (25 * 10 ^ 37), 393 / 10 ^ 42, 8477 / 10 ^ 46,
    2763 / (5 * 10 ^ 47)]

private theorem cl_ls_s1_d1_hu₁ : ∀ k : Fin 7,
    min epLapHost.load (epLapHost.longer expNegQuad ((k.val : ℝ) * (1085717 / 7776000)))
      ≤ cl_ls_s1_d1_u₁ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ml0 epLapHost cl_ls_s1_d1_u₁
  · ml1 epLapHost_valid epLapHost cl_ls_s1_d1_u₁, 4367 / 25000, 5383 / 25000
  · ml1 epLapHost_valid epLapHost cl_ls_s1_d1_u₁, 31309 / 10 ^ 6, 46977 / 10 ^ 6
  · ml1 epLapHost_valid epLapHost cl_ls_s1_d1_u₁, 63293 / 10 ^ 7, 1379 / 125000
  · ml1 epLapHost_valid epLapHost cl_ls_s1_d1_u₁, 1931 / 1250000, 14831 / (5 * 10 ^ 6)
  · ml1 epLapHost_valid epLapHost cl_ls_s1_d1_u₁, 45457 / 10 ^ 8, 11591 / (125 * 10 ^ 5)
  · ml1 epLapHost_valid epLapHost cl_ls_s1_d1_u₁, 3919 / (25 * 10 ^ 6), 133 / (4 * 10 ^ 5)

private theorem cl_ls_s1_d1_hv₂ : ∀ k : Fin 7,
    scaledLonger 1 epWifiLink expNegQuad ((k.val : ℝ) * (1085717 / 7776000))
      ≤ cl_ls_s1_d1_v₂ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epWifiLink cl_ls_s1_d1_v₂
  · sl1 epWifiLink_valid epWifiLink cl_ls_s1_d1_v₂, 6219 / 12500, 57207 / 10 ^ 5
  · sl1 epWifiLink_valid epWifiLink cl_ls_s1_d1_v₂, 6189 / 25000, 32727 / 10 ^ 5
  · sl1 epWifiLink_valid epWifiLink cl_ls_s1_d1_v₂, 12333 / 10 ^ 5, 18729 / 10 ^ 5
  · sl1 epWifiLink_valid epWifiLink cl_ls_s1_d1_v₂, 15441 / 250000, 5367 / 50000
  · sl1 epWifiLink_valid epWifiLink cl_ls_s1_d1_v₂, 31309 / 10 ^ 6, 15441 / 250000
  · sl1 epWifiLink_valid epWifiLink cl_ls_s1_d1_v₂, 16189 / 10 ^ 6, 35817 / 10 ^ 6

private theorem cl_ls_s1_d1_hv₃ : ∀ k : Fin 7,
    scaledLonger 1 epClustMed expNegQuad ((k.val : ℝ) * (1085717 / 7776000))
      ≤ cl_ls_s1_d1_v₃ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epClustMed cl_ls_s1_d1_v₃
  · sl2 epClustMed_valid epClustMed cl_ls_s1_d1_v₃, 4367 / 25000, 93257 / 10 ^ 5, 19013 / 20000
  · sl2 epClustMed_valid epClustMed cl_ls_s1_d1_v₃, 31309 / 10 ^ 6, 86969 / 10 ^ 5, 90373 / 10 ^ 5
  · sl2 epClustMed_valid epClustMed cl_ls_s1_d1_v₃, 63293 / 10 ^ 7, 16221 / 20000, 85913 / 10 ^ 5
  · sl2 epClustMed_valid epClustMed cl_ls_s1_d1_v₃, 1931 / 1250000, 18909 / 25000, 81673 / 10 ^ 5
  · sl2 epClustMed_valid epClustMed cl_ls_s1_d1_v₃, 45457 / 10 ^ 8, 8817 / 12500, 38821 / 50000
  · sl2 epClustMed_valid epClustMed cl_ls_s1_d1_v₃, 3919 / (25 * 10 ^ 6), 65779 / 10 ^ 5, 7381 / 10000

private theorem cl_ls_s1_d1_hv₄ : ∀ k : Fin 7,
    scaledLonger (1 / 5 : ℝ) epClustChan expNegQuad ((k.val : ℝ) * (1085717 / 7776000))
      ≤ cl_ls_s1_d1_v₄ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epClustChan cl_ls_s1_d1_v₄
  · sl2 epClustChan_valid epClustChan cl_ls_s1_d1_v₄, 4367 / 25000, 41993 / 50000, 2756 / 3125
  · sl2 epClustChan_valid epClustChan cl_ls_s1_d1_v₄, 31309 / 10 ^ 6, 8817 / 12500, 38889 / 50000
  · sl2 epClustChan_valid epClustChan cl_ls_s1_d1_v₄, 63293 / 10 ^ 7, 59239 / 10 ^ 5, 68593 / 10 ^ 5
  · sl2 epClustChan_valid epClustChan cl_ls_s1_d1_v₄, 1931 / 1250000, 6219 / 12500, 60493 / 10 ^ 5
  · sl2 epClustChan_valid epClustChan cl_ls_s1_d1_v₄, 45457 / 10 ^ 8, 8357 / 20000, 1067 / 2000
  · sl2 epClustChan_valid epClustChan cl_ls_s1_d1_v₄, 3919 / (25 * 10 ^ 6), 17547 / 50000, 941 / 2000

private theorem cl_ls_s1_d1_hv₅ : ∀ k : Fin 7,
    scaledLonger 1 epRtHost expNegQuad ((k.val : ℝ) * (1085717 / 7776000))
      ≤ cl_ls_s1_d1_v₅ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epRtHost cl_ls_s1_d1_v₅
  · sl1 epRtHost_valid epRtHost cl_ls_s1_d1_v₅, 26747 / 10 ^ 9, 10631 / 10 ^ 8
  · sl1 epRtHost_valid epRtHost cl_ls_s1_d1_v₅, 2893 / 10 ^ 10, 639 / (5 * 10 ^ 8)
  · sl1 epRtHost_valid epRtHost cl_ls_s1_d1_v₅, 3731 / (2 * 10 ^ 11), 21201 / (25 * 10 ^ 10)
  · sl1 epRtHost_valid epRtHost cl_ls_s1_d1_v₅, 26083 / 10 ^ 13, 6007 / (5 * 10 ^ 11)
  · sl1 epRtHost_valid epRtHost cl_ls_s1_d1_v₅, 11241 / (2 * 10 ^ 13), 26083 / 10 ^ 13
  · sl1 epRtHost_valid epRtHost cl_ls_s1_d1_v₅, 15969 / 10 ^ 14, 74461 / 10 ^ 14

private theorem cl_ls_s1_d1 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior clusteredWifi.told (mkRegimeMember clusteredWifi) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember clusteredWifi) (D ω) 0
        (clusteredWifi.told.host s) t q (14051 / 9600 - 11 / 20)} ≤ ENNReal.ofReal (6441 / 10 ^ 6) := by
  have hne : (0 : Fin 3) ≠ clusteredWifi.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember clusteredWifi).roundTrip 0 (clusteredWifi.told.host s) = 1 / 125 := by
    fin_cases s <;> rfl
  have hsc : (mkRegimeMember clusteredWifi).stormCoupling 0 (clusteredWifi.told.host s) = 1 := by
    fin_cases s <;> norm_num [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
      offDiagonal]
  have hcc :
    (mkRegimeMember clusteredWifi).channelCoupling 0 (clusteredWifi.told.host s) = 1 / 5 := by
    fin_cases s <;> norm_num [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
      offDiagonal]
  have hsf : (mkRegimeMember clusteredWifi).stormJitterFactor 0 (clusteredWifi.told.host s) = 2 :=
    by
    fin_cases s <;> norm_num [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
      offDiagonal]
  have hcf :
    (mkRegimeMember clusteredWifi).channelJitterFactor 0 (clusteredWifi.told.host s) = 2 := by
    fin_cases s <;> norm_num [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
      offDiagonal]
  have hu₁ : ∀ k :
    Fin 7,
    min (clust_delaySpecs s).hostTx.load ((clust_delaySpecs s).hostTx.longer expNegQuad ((k.val :
    ℝ) * (1085717 / 7776000))) ≤ cl_ls_s1_d1_u₁ k := by
    dsimp only [clust_delaySpecs]; exact cl_ls_s1_d1_hu₁
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (clust_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (1085717 / 7776000)) ≤ cl_ls_s1_d1_v₂ k := by
    dsimp only [clust_delaySpecs]; exact cl_ls_s1_d1_hv₂
  have hv₃ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember clusteredWifi).stormCoupling 0 (clusteredWifi.told.host s))
    (clust_delaySpecs s).mediumStorm expNegQuad ((k.val : ℝ) * (1085717 / 7776000)) ≤ cl_ls_s1_d1_v₃ k := by
    rw [hsc]; dsimp only [clust_delaySpecs]; exact cl_ls_s1_d1_hv₃
  have hv₄ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember clusteredWifi).channelCoupling 0 (clusteredWifi.told.host s))
    (clust_delaySpecs s).channelStorm expNegQuad ((k.val : ℝ) * (1085717 / 7776000)) ≤ cl_ls_s1_d1_v₄ k := by
    rw [hcc]; dsimp only [clust_delaySpecs]; exact cl_ls_s1_d1_hv₄
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (clust_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (1085717 / 7776000)) ≤ cl_ls_s1_d1_v₅ k := by
    dsimp only [clust_delaySpecs]; exact cl_ls_s1_d1_hv₅
  have hstep2 : ∀ k : Fin 7, abelConvAt cl_ls_s1_d1_u₁ cl_ls_s1_d1_v₂ k ≤ cl_ls_s1_d1_u₂ k := by abel7 cl_ls_s1_d1_u₁ cl_ls_s1_d1_v₂ cl_ls_s1_d1_u₂
  have hstep3 : ∀ k : Fin 7, abelConvAt cl_ls_s1_d1_u₂ cl_ls_s1_d1_v₃ k ≤ cl_ls_s1_d1_u₃ k := by abel7 cl_ls_s1_d1_u₂ cl_ls_s1_d1_v₃ cl_ls_s1_d1_u₃
  have hstep4 : ∀ k : Fin 7, abelConvAt cl_ls_s1_d1_u₃ cl_ls_s1_d1_v₄ k ≤ cl_ls_s1_d1_u₄ k := by abel7 cl_ls_s1_d1_u₃ cl_ls_s1_d1_v₄ cl_ls_s1_d1_u₄
  have hstep5 : abelConvAt cl_ls_s1_d1_u₄ cl_ls_s1_d1_v₅ (Fin.last 6) ≤ 1273 / (2 * 10 ^ 5) :=
    abelConvAt_last_fin7 (by norm_num [cl_ls_s1_d1_u₄, cl_ls_s1_d1_v₅])
  mkj hj00 clust_jitterRates, clust_jitterRates s, 1, 450, 11 / 162, 47717 / (5 * 10 ^ 7),
    2743 / 10 ^ 13
  mkj hj10 clust_jitterRates, clust_jitterRates s, 3, 150, 11 / 162, 9843 / 125000, 7603 / 10 ^ 7
  mkj hj01 clust_jitterRates, clust_jitterRates s, 3, 150, 11 / 162, 9843 / 125000, 7603 / 10 ^ 7
  mkj hj11 clust_jitterRates, clust_jitterRates s, 5, 85, 11 / 162, 5907 / 25000, 2991 / 10 ^ 5
  exact obsDelay6_fullStorm_le hD hne (clust_delaySpecs s) (clust_jitterRates s)
    (h := 1085717 / 7776000) (B_jit := 11 / 162) (q_ep := 1273 / (2 * 10 ^ 5)) (q_jit :=
      3781 / (5 * 10 ^ 7))
    (θ₀₀ := 450) (θ₁₀ := 150) (θ₀₁ := 150) (θ₁₁ := 85)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p cl_ls_s1_d1_u₁) (by fin7_p cl_ls_s1_d1_v₂) (by fin7_p cl_ls_s1_d1_v₂) (by fin7_a cl_ls_s1_d1_v₂) (by fin7_p cl_ls_s1_d1_u₂)
    (by fin7_p cl_ls_s1_d1_v₃) (by fin7_p cl_ls_s1_d1_v₃) (by fin7_a cl_ls_s1_d1_v₃) (by fin7_p cl_ls_s1_d1_u₃)
    (by fin7_p cl_ls_s1_d1_v₄) (by fin7_p cl_ls_s1_d1_v₄) (by fin7_a cl_ls_s1_d1_v₄) (by fin7_p cl_ls_s1_d1_u₄)
    (by fin7_p cl_ls_s1_d1_v₅) (by fin7_p cl_ls_s1_d1_v₅) (by fin7_a cl_ls_s1_d1_v₅)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₃ hstep3 hv₄ hstep4 hv₅ hstep5
    (by norm_num [clust_jitterRates]) (by rw [hsf]; norm_num [clust_jitterRates])
    (by rw [hcf]; norm_num [clust_jitterRates]) (by rw [hsf, hcf]; norm_num [clust_jitterRates])
    (by
      rw [hsf, hcf]; norm_num only
      have hlm : (clust_delaySpecs s).mediumStorm.load = 17 / 500 := by
        norm_num [clust_delaySpecs, epClustMed, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      have hlc : (clust_delaySpecs s).channelStorm.load = 7 / 250 := by
        norm_num [clust_delaySpecs, epClustChan, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      rw [hlm, hlc]; linarith [hj00, hj10, hj01, hj11])
    (by norm_num) t q

private def cl_ls_s1_d2_u₁ : Fin 7 → ℝ := ![
    1 / 500, 103 / 625000, 669 / (5 * 10 ^ 7), 273 / (25 * 10 ^ 7), 113 / (125 * 10 ^ 7),
    7741 / 10 ^ 12, 7009 / 10 ^ 13]

private def cl_ls_s1_d2_v₂ : Fin 7 → ℝ := ![
    1 / 100, 1943 / (5 * 10 ^ 5), 719 / (5 * 10 ^ 5), 2667 / (5 * 10 ^ 6), 993 / (5 * 10 ^ 6),
    7421 / 10 ^ 8, 2787 / 10 ^ 8]

private def cl_ls_s1_d2_u₂ : Fin 7 → ℝ := ![
    599 / 50000, 2031 / (5 * 10 ^ 5), 729 / (5 * 10 ^ 5), 671 / 1250000, 499 / (25 * 10 ^ 5),
    3727 / (5 * 10 ^ 7), 2799 / 10 ^ 8]

private def cl_ls_s1_d2_v₃ : Fin 7 → ℝ := ![
    17 / 500, 537 / 20000, 2377 / 10 ^ 5, 2153 / 10 ^ 5, 977 / 50000, 887 / 50000, 161 / 10000]

private def cl_ls_s1_d2_u₃ : Fin 7 → ℝ := ![
    2279 / 50000, 1543 / 50000, 101 / 4000, 221 / 10000, 989 / 50000, 357 / 20000, 101 / 6250]

private def cl_ls_s1_d2_v₄ : Fin 7 → ℝ := ![
    7 / 250, 1823 / 10 ^ 5, 173 / 12500, 541 / 50000, 4241 / (5 * 10 ^ 5), 333 / 50000, 327 / 62500]

private def cl_ls_s1_d2_u₄ : Fin 7 → ℝ := ![
    7231 / 10 ^ 5, 1217 / 25000, 3889 / 10 ^ 5, 3283 / 10 ^ 5, 353 / 12500, 1227 / 50000,
    429 / 20000]

private def cl_ls_s1_d2_v₅ : Fin 7 → ℝ := ![
    1 / 120000, 333 / (125 * 10 ^ 14), 253 / (2 * 10 ^ 22), 289 / (5 * 10 ^ 26), 3393 / 10 ^ 31,
    9287 / 10 ^ 34, 7041 / 10 ^ 36]

private theorem cl_ls_s1_d2_hu₁ : ∀ k : Fin 7,
    min epLapHost.load (epLapHost.longer expNegQuad ((k.val : ℝ) * (4837 / 96000)))
      ≤ cl_ls_s1_d2_u₁ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ml0 epLapHost cl_ls_s1_d2_u₁
  · ml1 epLapHost_valid epLapHost cl_ls_s1_d2_u₁, 53269 / 10 ^ 5, 57451 / 10 ^ 5
  · ml1 epLapHost_valid epLapHost cl_ls_s1_d2_u₁, 14189 / 50000, 33007 / 10 ^ 5
  · ml1 epLapHost_valid epLapHost cl_ls_s1_d2_u₁, 1891 / 12500, 18969 / 10 ^ 5
  · ml1 epLapHost_valid epLapHost cl_ls_s1_d2_u₁, 40439 / (5 * 10 ^ 5), 10917 / 10 ^ 5
  · ml1 epLapHost_valid epLapHost cl_ls_s1_d2_u₁, 8713 / (2 * 10 ^ 5), 63071 / 10 ^ 6
  · ml1 epLapHost_valid epLapHost cl_ls_s1_d2_u₁, 23777 / 10 ^ 6, 36713 / 10 ^ 6

private theorem cl_ls_s1_d2_hv₂ : ∀ k : Fin 7,
    scaledLonger 1 epWifiLink expNegQuad ((k.val : ℝ) * (4837 / 96000))
      ≤ cl_ls_s1_d2_v₂ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epWifiLink cl_ls_s1_d2_v₂
  · sl1 epWifiLink_valid epWifiLink cl_ls_s1_d2_v₂, 77731 / 10 ^ 5, 81747 / 10 ^ 5
  · sl1 epWifiLink_valid epWifiLink cl_ls_s1_d2_v₂, 3021 / 5000, 33413 / 50000
  · sl1 epWifiLink_valid epWifiLink cl_ls_s1_d2_v₂, 9393 / 20000, 13657 / 25000
  · sl1 epWifiLink_valid epWifiLink cl_ls_s1_d2_v₂, 18253 / 50000, 44657 / 10 ^ 5
  · sl1 epWifiLink_valid epWifiLink cl_ls_s1_d2_v₂, 14189 / 50000, 18253 / 50000
  · sl1 epWifiLink_valid epWifiLink cl_ls_s1_d2_v₂, 22061 / 10 ^ 5, 7461 / 25000

private theorem cl_ls_s1_d2_hv₃ : ∀ k : Fin 7,
    scaledLonger 1 epClustMed expNegQuad ((k.val : ℝ) * (4837 / 96000))
      ≤ cl_ls_s1_d2_v₃ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epClustMed cl_ls_s1_d2_v₃
  · sl2 epClustMed_valid epClustMed cl_ls_s1_d2_v₃, 53269 / 10 ^ 5, 97513 / 10 ^ 5, 98191 / 10 ^ 5
  · sl2 epClustMed_valid epClustMed cl_ls_s1_d2_v₃, 14189 / 50000, 95087 / 10 ^ 5, 96413 / 10 ^ 5
  · sl2 epClustMed_valid epClustMed cl_ls_s1_d2_v₃, 1891 / 12500, 92721 / 10 ^ 5, 94669 / 10 ^ 5
  · sl2 epClustMed_valid epClustMed cl_ls_s1_d2_v₃, 40439 / (5 * 10 ^ 5), 18083 / 20000, 18591 / 20000
  · sl2 epClustMed_valid epClustMed cl_ls_s1_d2_v₃, 8713 / (2 * 10 ^ 5), 17633 / 20000, 91273 / 10 ^ 5
  · sl2 epClustMed_valid epClustMed cl_ls_s1_d2_v₃, 23777 / 10 ^ 6, 21493 / 25000, 89621 / 10 ^ 5

private theorem cl_ls_s1_d2_hv₄ : ∀ k : Fin 7,
    scaledLonger (1 / 5 : ℝ) epClustChan expNegQuad ((k.val : ℝ) * (4837 / 96000))
      ≤ cl_ls_s1_d2_v₄ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epClustChan cl_ls_s1_d2_v₄
  · sl2 epClustChan_valid epClustChan cl_ls_s1_d2_v₄, 53269 / 10 ^ 5, 93897 / 10 ^ 5, 95567 / 10 ^ 5
  · sl2 epClustChan_valid epClustChan cl_ls_s1_d2_v₄, 14189 / 50000, 17633 / 20000, 9133 / 10000
  · sl2 epClustChan_valid epClustChan cl_ls_s1_d2_v₄, 1891 / 12500, 2587 / 3125, 87281 / 10 ^ 5
  · sl2 epClustChan_valid epClustChan cl_ls_s1_d2_v₄, 40439 / (5 * 10 ^ 5), 77731 / 10 ^ 5, 20853 / 25000
  · sl2 epClustChan_valid epClustChan cl_ls_s1_d2_v₄, 8713 / (2 * 10 ^ 5), 36493 / 50000, 39857 / 50000
  · sl2 epClustChan_valid epClustChan cl_ls_s1_d2_v₄, 23777 / 10 ^ 6, 68531 / 10 ^ 5, 3809 / 5000

private theorem cl_ls_s1_d2_hv₅ : ∀ k : Fin 7,
    scaledLonger 1 epRtHost expNegQuad ((k.val : ℝ) * (4837 / 96000))
      ≤ cl_ls_s1_d2_v₅ k := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · sl0 epRtHost cl_ls_s1_d2_v₅
  · sl1 epRtHost_valid epRtHost cl_ls_s1_d2_v₅, 37581 / (5 * 10 ^ 6), 9377 / (5 * 10 ^ 5)
  · sl1 epRtHost_valid epRtHost cl_ls_s1_d2_v₅, 19701 / 10 ^ 8, 2839 / (4 * 10 ^ 6)
  · sl1 epRtHost_valid epRtHost cl_ls_s1_d2_v₅, 16183 / 10 ^ 9, 32741 / (5 * 10 ^ 8)
  · sl1 epRtHost_valid epRtHost cl_ls_s1_d2_v₅, 12587 / (5 * 10 ^ 9), 5357 / (5 * 10 ^ 8)
  · sl1 epRtHost_valid epRtHost cl_ls_s1_d2_v₅, 1439 / (25 * 10 ^ 8), 12587 / (5 * 10 ^ 9)
  · sl1 epRtHost_valid epRtHost cl_ls_s1_d2_v₅, 849 / (5 * 10 ^ 9), 18881 / (25 * 10 ^ 9)

private theorem cl_ls_s1_d2 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2}
    (hD : Prior clusteredWifi.told (mkRegimeMember clusteredWifi) P D)
    (s : Fin 2) (t : Time) (q : ℕ) :
    P {ω | observedDelayExceeds (mkRegimeMember clusteredWifi) (D ω) 0
        (clusteredWifi.told.host s) t q (14051 / 9600 - 2 * (11 / 20))} ≤ ENNReal.ofReal (2197 / 10 ^ 5) := by
  have hne : (0 : Fin 3) ≠ clusteredWifi.told.host s := by fin_cases s <;> decide
  have hrtt : (mkRegimeMember clusteredWifi).roundTrip 0 (clusteredWifi.told.host s) = 1 / 125 := by
    fin_cases s <;> rfl
  have hsc : (mkRegimeMember clusteredWifi).stormCoupling 0 (clusteredWifi.told.host s) = 1 := by
    fin_cases s <;> norm_num [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
      offDiagonal]
  have hcc :
    (mkRegimeMember clusteredWifi).channelCoupling 0 (clusteredWifi.told.host s) = 1 / 5 := by
    fin_cases s <;> norm_num [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
      offDiagonal]
  have hsf : (mkRegimeMember clusteredWifi).stormJitterFactor 0 (clusteredWifi.told.host s) = 2 :=
    by
    fin_cases s <;> norm_num [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
      offDiagonal]
  have hcf :
    (mkRegimeMember clusteredWifi).channelJitterFactor 0 (clusteredWifi.told.host s) = 2 := by
    fin_cases s <;> norm_num [mkRegimeMember, clusteredWifi, RegimeLayout.told, mkRegimeTold,
      offDiagonal]
  have hu₁ : ∀ k :
    Fin 7,
    min (clust_delaySpecs s).hostTx.load ((clust_delaySpecs s).hostTx.longer expNegQuad ((k.val :
    ℝ) * (4837 / 96000))) ≤ cl_ls_s1_d2_u₁ k := by
    dsimp only [clust_delaySpecs]; exact cl_ls_s1_d2_hu₁
  have hv₂ : ∀ k : Fin 7, scaledLonger 1 (clust_delaySpecs s).linkPause expNegQuad ((k.val :
    ℝ) * (4837 / 96000)) ≤ cl_ls_s1_d2_v₂ k := by
    dsimp only [clust_delaySpecs]; exact cl_ls_s1_d2_hv₂
  have hv₃ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember clusteredWifi).stormCoupling 0 (clusteredWifi.told.host s))
    (clust_delaySpecs s).mediumStorm expNegQuad ((k.val : ℝ) * (4837 / 96000)) ≤ cl_ls_s1_d2_v₃ k := by
    rw [hsc]; dsimp only [clust_delaySpecs]; exact cl_ls_s1_d2_hv₃
  have hv₄ : ∀ k :
    Fin 7,
    scaledLonger ((mkRegimeMember clusteredWifi).channelCoupling 0 (clusteredWifi.told.host s))
    (clust_delaySpecs s).channelStorm expNegQuad ((k.val : ℝ) * (4837 / 96000)) ≤ cl_ls_s1_d2_v₄ k := by
    rw [hcc]; dsimp only [clust_delaySpecs]; exact cl_ls_s1_d2_hv₄
  have hv₅ : ∀ k : Fin 7, scaledLonger 1 (clust_delaySpecs s).hostRx expNegQuad ((k.val :
    ℝ) * (4837 / 96000)) ≤ cl_ls_s1_d2_v₅ k := by
    dsimp only [clust_delaySpecs]; exact cl_ls_s1_d2_hv₅
  have hstep2 : ∀ k : Fin 7, abelConvAt cl_ls_s1_d2_u₁ cl_ls_s1_d2_v₂ k ≤ cl_ls_s1_d2_u₂ k := by abel7 cl_ls_s1_d2_u₁ cl_ls_s1_d2_v₂ cl_ls_s1_d2_u₂
  have hstep3 : ∀ k : Fin 7, abelConvAt cl_ls_s1_d2_u₂ cl_ls_s1_d2_v₃ k ≤ cl_ls_s1_d2_u₃ k := by abel7 cl_ls_s1_d2_u₂ cl_ls_s1_d2_v₃ cl_ls_s1_d2_u₃
  have hstep4 : ∀ k : Fin 7, abelConvAt cl_ls_s1_d2_u₃ cl_ls_s1_d2_v₄ k ≤ cl_ls_s1_d2_u₄ k := by abel7 cl_ls_s1_d2_u₃ cl_ls_s1_d2_v₄ cl_ls_s1_d2_u₄
  have hstep5 : abelConvAt cl_ls_s1_d2_u₄ cl_ls_s1_d2_v₅ (Fin.last 6) ≤ 1073 / 50000 :=
    abelConvAt_last_fin7 (by norm_num [cl_ls_s1_d2_u₄, cl_ls_s1_d2_v₅])
  mkj hj00 clust_jitterRates, clust_jitterRates s, 1, 450, 4 / 75, 16659 / (5 * 10 ^ 6),
    2037 / (5 * 10 ^ 10)
  mkj hj10 clust_jitterRates, clust_jitterRates s, 3, 425 / 3, 4 / 75, 473 / 3125, 1657 / 250000
  mkj hj01 clust_jitterRates, clust_jitterRates s, 3, 425 / 3, 4 / 75, 473 / 3125, 1657 / 250000
  mkj hj11 clust_jitterRates, clust_jitterRates s, 5, 80, 4 / 75, 2151 / 6250, 9867 / 10 ^ 5
  exact obsDelay6_fullStorm_le hD hne (clust_delaySpecs s) (clust_jitterRates s)
    (h := 4837 / 96000) (B_jit := 4 / 75) (q_ep := 1073 / 50000) (q_jit := 101 / (2 * 10 ^ 5))
    (θ₀₀ := 450) (θ₁₀ := 425 / 3) (θ₀₁ := 425 / 3) (θ₁₁ := 80)
    (by norm_num) (by norm_num) (by rw [hrtt]; norm_num)
    (by fin7_p cl_ls_s1_d2_u₁) (by fin7_p cl_ls_s1_d2_v₂) (by fin7_p cl_ls_s1_d2_v₂) (by fin7_a cl_ls_s1_d2_v₂) (by fin7_p cl_ls_s1_d2_u₂)
    (by fin7_p cl_ls_s1_d2_v₃) (by fin7_p cl_ls_s1_d2_v₃) (by fin7_a cl_ls_s1_d2_v₃) (by fin7_p cl_ls_s1_d2_u₃)
    (by fin7_p cl_ls_s1_d2_v₄) (by fin7_p cl_ls_s1_d2_v₄) (by fin7_a cl_ls_s1_d2_v₄) (by fin7_p cl_ls_s1_d2_u₄)
    (by fin7_p cl_ls_s1_d2_v₅) (by fin7_p cl_ls_s1_d2_v₅) (by fin7_a cl_ls_s1_d2_v₅)
    (by norm_num) (by norm_num) hu₁ hv₂ hstep2 hv₃ hstep3 hv₄ hstep4 hv₅ hstep5
    (by norm_num [clust_jitterRates]) (by rw [hsf]; norm_num [clust_jitterRates])
    (by rw [hcf]; norm_num [clust_jitterRates]) (by rw [hsf, hcf]; norm_num [clust_jitterRates])
    (by
      rw [hsf, hcf]; norm_num only
      have hlm : (clust_delaySpecs s).mediumStorm.load = 17 / 500 := by
        norm_num [clust_delaySpecs, epClustMed, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      have hlc : (clust_delaySpecs s).channelStorm.load = 7 / 250 := by
        norm_num [clust_delaySpecs, epClustChan, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean]
      rw [hlm, hlc]; linarith [hj00, hj10, hj01, hj11])
    (by norm_num) t q

private theorem cl_ls_spk_miss_le_ho_cramer :
    epBusyCramer epClustOut expNegQuad (0) ≤ 7 / 1000 ∧
    epTwiceCramer epClustOut expNegQuad (0) ≤ 7 / 1000 ∧
    epBusyCramer epClustOut expNegQuad (11 / 80) ≤ 20649 / (5 * 10 ^ 6) ∧
    epTwiceCramer epClustOut expNegQuad (11 / 80) ≤ 10447 / (25 * 10 ^ 5) ∧
    epBusyCramer epClustOut expNegQuad (11 / 40) ≤ 3873 / 1250000 ∧
    epTwiceCramer epClustOut expNegQuad (11 / 40) ≤ 15737 / (5 * 10 ^ 6) ∧
    epBusyCramer epClustOut expNegQuad (33 / 80) ≤ 23921 / 10 ^ 7 ∧
    epTwiceCramer epClustOut expNegQuad (33 / 80) ≤ 24411 / 10 ^ 7 ∧
    epBusyCramer epClustOut expNegQuad (11 / 20) ≤ 3711 / (2 * 10 ^ 6) ∧
    epTwiceCramer epClustOut expNegQuad (11 / 20) ≤ 3809 / (2 * 10 ^ 6) ∧
    epBusyCramer epClustOut expNegQuad (11 / 16) ≤ 451 / 312500 ∧
    epTwiceCramer epClustOut expNegQuad (11 / 16) ≤ 7461 / (5 * 10 ^ 6) ∧
    epBusyCramer epClustOut expNegQuad (33 / 40) ≤ 5627 / (5 * 10 ^ 6) ∧
    epTwiceCramer epClustOut expNegQuad (33 / 40) ≤ 367 / 312500 ∧
    epBusyCramer epClustOut expNegQuad (77 / 80) ≤ 43993 / (5 * 10 ^ 7) ∧
    epTwiceCramer epClustOut expNegQuad (77 / 80) ≤ 46443 / (5 * 10 ^ 7) ∧
    epBusyCramer epClustOut expNegQuad (11 / 10) ≤ 68977 / 10 ^ 8 ∧
    epTwiceCramer epClustOut expNegQuad (11 / 10) ≤ 73877 / 10 ^ 8 := by
  mkB0 hoB_0 ho2_0 epClustOut, 0, 7 / 1000, 7 / 1000
  mkB2 hoB_1 ho2_1 epClustOut_valid epClustOut, 11 / 80, 20649 / (5 * 10 ^ 6),
    10447 / (25 * 10 ^ 5), 40829 / 10 ^ 7, 99829 / 10 ^ 5, 94791 / 10 ^ 5, 12571 / 25000,
    93357 / 10 ^ 5, 94649 / 10 ^ 5
  mkB2 hoB_2 ho2_2 epClustOut_valid epClustOut, 11 / 40, 3873 / 1250000, 15737 / (5 * 10 ^ 6),
    3019 / 10 ^ 6, 99657 / 10 ^ 5, 22463 / 25000, 25287 / 10 ^ 5, 43577 / 50000, 5599 / 6250
  mkB2 hoB_3 ho2_3 epClustOut_valid epClustOut, 33 / 80, 23921 / 10 ^ 7, 24411 / 10 ^ 7,
    1433 / 625000, 49743 / 50000, 85171 / 10 ^ 5, 12731 / 10 ^ 5, 81363 / 10 ^ 5, 8479 / 10000
  mkB2 hoB_4 ho2_4 epClustOut_valid epClustOut, 11 / 20, 3711 / (2 * 10 ^ 6), 3809 / (2 * 10 ^ 6),
    1091 / 625000, 19863 / 20000, 40367 / 50000, 32201 / (5 * 10 ^ 5), 37979 / 50000, 20063 / 25000
  mkB2 hoB_5 ho2_5 epClustOut_valid epClustOut, 11 / 16, 451 / 312500, 7461 / (5 * 10 ^ 6),
    6647 / (5 * 10 ^ 6), 19829 / 20000, 76527 / 10 ^ 5, 659 / 20000, 70911 / 10 ^ 5, 37979 / 50000
  mkB2 hoB_6 ho2_6 epClustOut_valid epClustOut, 33 / 40, 5627 / (5 * 10 ^ 6), 367 / 312500,
    5063 / (5 * 10 ^ 6), 3959 / 4000, 3627 / 5000, 2147 / 125000, 331 / 500, 71893 / 10 ^ 5
  mkB2 hoB_7 ho2_7 epClustOut_valid epClustOut, 77 / 80, 43993 / (5 * 10 ^ 7),
    46443 / (5 * 10 ^ 7), 15427 / (2 * 10 ^ 7), 19761 / 20000, 68761 / 10 ^ 5, 91789 / 10 ^ 7,
    30901 / 50000, 34023 / 50000
  mkB2 hoB_8 ho2_8 epClustOut_valid epClustOut, 11 / 10, 68977 / 10 ^ 8, 73877 / 10 ^ 8,
    29383 / (5 * 10 ^ 7), 19727 / 20000, 65179 / 10 ^ 5, 50487 / 10 ^ 7, 11539 / 20000,
    16101 / 25000
  exact ⟨hoB_0, ho2_0, hoB_1, ho2_1, hoB_2, ho2_2, hoB_3, ho2_3, hoB_4, ho2_4, hoB_5, ho2_5, hoB_6, ho2_6, hoB_7, ho2_7, hoB_8, ho2_8⟩

private theorem cl_ls_spk_miss_le_hm_cramer :
    epBusyCramer epClustMed expNegQuad (0) ≤ 17 / 500 ∧
    epTwiceCramer epClustMed expNegQuad (0) ≤ 17 / 500 ∧
    epBusyCramer epClustMed expNegQuad (11 / 80) ≤ 4687 / (2 * 10 ^ 5) ∧
    epTwiceCramer epClustMed expNegQuad (11 / 80) ≤ 24591 / 10 ^ 6 ∧
    epBusyCramer epClustMed expNegQuad (11 / 40) ≤ 1947 / 10 ^ 5 ∧
    epTwiceCramer epClustMed expNegQuad (11 / 40) ≤ 10313 / (5 * 10 ^ 5) ∧
    epBusyCramer epClustMed expNegQuad (33 / 80) ≤ 103 / 6250 ∧
    epTwiceCramer epClustMed expNegQuad (33 / 80) ≤ 4409 / 250000 ∧
    epBusyCramer epClustMed expNegQuad (11 / 20) ≤ 14161 / 10 ^ 6 ∧
    epTwiceCramer epClustMed expNegQuad (11 / 20) ≤ 15317 / 10 ^ 6 ∧
    epBusyCramer epClustMed expNegQuad (11 / 16) ≤ 12309 / 10 ^ 6 ∧
    epTwiceCramer epClustMed expNegQuad (11 / 16) ≤ 2693 / (2 * 10 ^ 5) ∧
    epBusyCramer epClustMed expNegQuad (33 / 40) ≤ 1349 / 125000 ∧
    epTwiceCramer epClustMed expNegQuad (33 / 40) ≤ 2987 / 250000 ∧
    epBusyCramer epClustMed expNegQuad (77 / 80) ≤ 47591 / (5 * 10 ^ 6) ∧
    epTwiceCramer epClustMed expNegQuad (77 / 80) ≤ 427 / 40000 ∧
    epBusyCramer epClustMed expNegQuad (11 / 10) ≤ 16853 / (2 * 10 ^ 6) ∧
    epTwiceCramer epClustMed expNegQuad (11 / 10) ≤ 3833 / (4 * 10 ^ 5) := by
  mkB0 hmB_0 hm2_0 epClustMed, 0, 17 / 500, 17 / 500
  mkB2 hmB_1 hm2_1 epClustMed_valid epClustMed, 11 / 80, 4687 / (2 * 10 ^ 5), 24591 / 10 ^ 6,
    22101 / 10 ^ 6, 12287 / 12500, 19123 / 20000, 17937 / 10 ^ 5, 93357 / 10 ^ 5, 47569 / 50000
  mkB2 hmB_2 hm2_2 epClustMed_valid epClustMed, 11 / 40, 1947 / 10 ^ 5, 10313 / (5 * 10 ^ 5),
    3393 / (2 * 10 ^ 5), 96621 / 10 ^ 5, 91421 / 10 ^ 5, 659 / 20000, 43577 / 50000, 90513 / 10 ^ 5
  mkB2 hmB_3 hm2_3 epClustMed_valid epClustMed, 33 / 80, 103 / 6250, 4409 / 250000,
    6519 / (5 * 10 ^ 5), 3799 / 4000, 87411 / 10 ^ 5, 67819 / 10 ^ 7, 81363 / 10 ^ 5, 2691 / 3125
  mkB2 hmB_4 hm2_4 epClustMed_valid epClustMed, 11 / 20, 14161 / 10 ^ 6, 15317 / 10 ^ 6,
    2507 / 250000, 93357 / 10 ^ 5, 83577 / 10 ^ 5, 16739 / 10 ^ 7, 37979 / 50000, 3277 / 4000
  mkB2 hmB_5 hm2_5 epClustMed_valid epClustMed, 11 / 16, 12309 / 10 ^ 6, 2693 / (2 * 10 ^ 5),
    77181 / 10 ^ 7, 45883 / 50000, 9989 / 12500, 49593 / 10 ^ 8, 70911 / 10 ^ 5, 77941 / 10 ^ 5
  mkB2 hmB_6 hm2_6 epClustMed_valid epClustMed, 33 / 40, 1349 / 125000, 2987 / 250000,
    59459 / 10 ^ 7, 45101 / 50000, 76407 / 10 ^ 5, 17177 / 10 ^ 8, 331 / 500, 9269 / 12500
  mkB2 hmB_7 hm2_7 epClustMed_valid epClustMed, 77 / 80, 47591 / (5 * 10 ^ 6), 427 / 40000,
    45847 / 10 ^ 7, 17733 / 20000, 2283 / 3125, 67559 / 10 ^ 9, 30901 / 50000, 35273 / 50000
  mkB2 hmB_8 hm2_8 epClustMed_valid epClustMed, 11 / 10, 16853 / (2 * 10 ^ 6), 3833 / (4 * 10 ^ 5),
    17691 / (5 * 10 ^ 6), 43577 / 50000, 17463 / 25000, 5891 / (2 * 10 ^ 8), 11539 / 20000,
    16779 / 25000
  exact ⟨hmB_0, hm2_0, hmB_1, hm2_1, hmB_2, hm2_2, hmB_3, hm2_3, hmB_4, hm2_4, hmB_5, hm2_5, hmB_6, hm2_6, hmB_7, hm2_7, hmB_8, hm2_8⟩

private theorem cl_ls_spk_miss_le_hc_cramer :
    epBusyCramer epClustChan expNegQuad (0) ≤ 7 / 250 ∧
    epTwiceCramer epClustChan expNegQuad (0) ≤ 7 / 250 ∧
    epBusyCramer epClustChan expNegQuad (11 / 80) ≤ 1373 / 62500 ∧
    epTwiceCramer epClustChan expNegQuad (11 / 80) ≤ 711 / 31250 ∧
    epBusyCramer epClustChan expNegQuad (11 / 40) ≤ 18323 / 10 ^ 6 ∧
    epTwiceCramer epClustChan expNegQuad (11 / 40) ≤ 19107 / 10 ^ 6 ∧
    epBusyCramer epClustChan expNegQuad (33 / 80) ≤ 8037 / (5 * 10 ^ 5) ∧
    epTwiceCramer epClustChan expNegQuad (33 / 80) ≤ 8429 / (5 * 10 ^ 5) ∧
    epBusyCramer epClustChan expNegQuad (11 / 20) ≤ 14339 / 10 ^ 6 ∧
    epTwiceCramer epClustChan expNegQuad (11 / 20) ≤ 15123 / 10 ^ 6 ∧
    epBusyCramer epClustChan expNegQuad (11 / 16) ≤ 3219 / 250000 ∧
    epTwiceCramer epClustChan expNegQuad (11 / 16) ≤ 683 / 50000 ∧
    epBusyCramer epClustChan expNegQuad (33 / 40) ≤ 2321 / (2 * 10 ^ 5) ∧
    epTwiceCramer epClustChan expNegQuad (33 / 40) ≤ 12389 / 10 ^ 6 ∧
    epBusyCramer epClustChan expNegQuad (77 / 80) ≤ 10487 / 10 ^ 6 ∧
    epTwiceCramer epClustChan expNegQuad (77 / 80) ≤ 11271 / 10 ^ 6 ∧
    epBusyCramer epClustChan expNegQuad (11 / 10) ≤ 95001 / 10 ^ 7 ∧
    epTwiceCramer epClustChan expNegQuad (11 / 10) ≤ 2057 / (2 * 10 ^ 5) := by
  mkB0 hcB_0 hc2_0 epClustChan, 0, 7 / 250, 7 / 250
  mkB2 hcB_1 hc2_1 epClustChan_valid epClustChan, 11 / 80, 1373 / 62500, 711 / 31250,
    21661 / 10 ^ 6, 99657 / 10 ^ 5, 97749 / 10 ^ 5, 70911 / 10 ^ 5, 96621 / 10 ^ 5, 24389 / 25000
  mkB2 hcB_2 hc2_2 epClustChan_valid epClustChan, 11 / 40, 18323 / 10 ^ 6, 19107 / 10 ^ 6,
    17703 / 10 ^ 6, 19863 / 20000, 95549 / 10 ^ 5, 12571 / 25000, 93357 / 10 ^ 5, 95171 / 10 ^ 5
  mkB2 hcB_3 hc2_3 epClustChan_valid epClustChan, 33 / 80, 8037 / (5 * 10 ^ 5),
    8429 / (5 * 10 ^ 5), 759 / 50000, 3959 / 4000, 46699 / 50000, 35657 / 10 ^ 5, 45101 / 50000,
    23211 / 25000
  mkB2 hcB_4 hc2_4 epClustChan_valid epClustChan, 11 / 20, 14339 / 10 ^ 6, 15123 / 10 ^ 6,
    3303 / 250000, 19727 / 20000, 18259 / 20000, 25287 / 10 ^ 5, 43577 / 50000, 3623 / 4000
  mkB2 hcB_5 hc2_5 epClustChan_valid epClustChan, 11 / 16, 3219 / 250000, 683 / 50000,
    11551 / 10 ^ 6, 12287 / 12500, 2231 / 2500, 17937 / 10 ^ 5, 84209 / 10 ^ 5, 88361 / 10 ^ 5
  mkB2 hcB_6 hc2_6 epClustChan_valid epClustChan, 33 / 40, 2321 / (2 * 10 ^ 5), 12389 / 10 ^ 6,
    10113 / 10 ^ 6, 97959 / 10 ^ 5, 87231 / 10 ^ 5, 12731 / 10 ^ 5, 81363 / 10 ^ 5, 86201 / 10 ^ 5
  mkB2 hcB_7 hc2_7 epClustChan_valid epClustChan, 77 / 80, 10487 / 10 ^ 6, 11271 / 10 ^ 6,
    88579 / 10 ^ 7, 97623 / 10 ^ 5, 21317 / 25000, 4523 / 50000, 39307 / 50000, 84093 / 10 ^ 5
  mkB2 hcB_8 hc2_8 epClustChan_valid epClustChan, 11 / 10, 95001 / 10 ^ 7, 2057 / (2 * 10 ^ 5),
    38807 / (5 * 10 ^ 6), 12161 / 12500, 20837 / 25000, 32201 / (5 * 10 ^ 5), 37979 / 50000,
    82037 / 10 ^ 5
  exact ⟨hcB_0, hc2_0, hcB_1, hc2_1, hcB_2, hc2_2, hcB_3, hc2_3, hcB_4, hc2_4, hcB_5, hc2_5, hcB_6, hc2_6, hcB_7, hc2_7, hcB_8, hc2_8⟩

private theorem cl_ls_spk_miss_le_hl_cramer :
    epBusyCramer epClustBurst expNegQuad (0) ≤ 1 / 10 ∧
    epTwiceCramer epClustBurst expNegQuad (0) ≤ 1 / 10 ∧
    epBusyCramer epClustBurst expNegQuad (11 / 80) ≤ 1521 / 125000 ∧
    epTwiceCramer epClustBurst expNegQuad (11 / 80) ≤ 2771 / 125000 ∧
    epBusyCramer epClustBurst expNegQuad (11 / 40) ≤ 96043 / 10 ^ 8 ∧
    epTwiceCramer epClustBurst expNegQuad (11 / 40) ≤ 10961 / 10 ^ 6 ∧
    epBusyCramer epClustBurst expNegQuad (33 / 80) ≤ 40023 / (5 * 10 ^ 8) ∧
    epTwiceCramer epClustBurst expNegQuad (33 / 80) ≤ 10081 / 10 ^ 6 ∧
    epBusyCramer epClustBurst expNegQuad (11 / 20) ≤ 68059 / 10 ^ 10 ∧
    epTwiceCramer epClustBurst expNegQuad (11 / 20) ≤ 10007 / 10 ^ 6 ∧
    epBusyCramer epClustBurst expNegQuad (11 / 16) ≤ 5961 / 10 ^ 10 ∧
    epTwiceCramer epClustBurst expNegQuad (11 / 16) ≤ 10001 / 10 ^ 6 ∧
    epBusyCramer epClustBurst expNegQuad (33 / 40) ≤ 27421 / (5 * 10 ^ 11) ∧
    epTwiceCramer epClustBurst expNegQuad (33 / 40) ≤ 10001 / 10 ^ 6 ∧
    epBusyCramer epClustBurst expNegQuad (77 / 80) ≤ 13523 / (25 * 10 ^ 11) ∧
    epTwiceCramer epClustBurst expNegQuad (77 / 80) ≤ 10001 / 10 ^ 6 ∧
    epBusyCramer epClustBurst expNegQuad (11 / 10) ≤ 227 / (390625 * 10 ^ 6) ∧
    epTwiceCramer epClustBurst expNegQuad (11 / 10) ≤ 10001 / 10 ^ 6 := by
  mkB0 hlB_0 hl2_0 epClustBurst, 0, 1 / 10, 1 / 10
  mkB1 hlB_1 hl2_1 epClustBurst_valid epClustBurst, 11 / 80, 1521 / 125000, 2771 / 125000,
    128 / 78125, 43577 / 50000, 26931 / 50000, 25287 / 10 ^ 5, 2739 / 6250
  mkB1 hlB_2 hl2_2 epClustBurst_valid epClustBurst, 11 / 40, 96043 / 10 ^ 8, 10961 / 10 ^ 6,
    47133 / 10 ^ 9, 37979 / 50000, 29013 / 10 ^ 5, 32201 / (5 * 10 ^ 5), 4803 / 25000
  mkB1 hlB_3 hl2_3 epClustBurst_valid epClustBurst, 33 / 80, 40023 / (5 * 10 ^ 8), 10081 / 10 ^ 6,
    4271 / (25 * 10 ^ 8), 331 / 500, 15637 / 10 ^ 5, 2147 / 125000, 42251 / (5 * 10 ^ 5)
  mkB1 hlB_4 hl2_4 epClustBurst_valid epClustBurst, 11 / 20, 68059 / 10 ^ 10, 10007 / 10 ^ 6,
    8361 / (125 * 10 ^ 9), 11539 / 20000, 42251 / (5 * 10 ^ 5), 50487 / 10 ^ 7, 9407 / 250000
  mkB1 hlB_5 hl2_5 epClustBurst_valid epClustBurst, 11 / 16, 5961 / 10 ^ 10, 10001 / 10 ^ 6,
    1451 / (5 * 10 ^ 11), 12571 / 25000, 45979 / 10 ^ 6, 16739 / 10 ^ 7, 2147 / 125000
  mkB1 hlB_6 hl2_6 epClustBurst_valid epClustBurst, 33 / 40, 27421 / (5 * 10 ^ 11), 10001 / 10 ^ 6,
    1453 / 10 ^ 13, 2739 / 6250, 6331 / 250000, 62407 / 10 ^ 8, 81251 / 10 ^ 7
  mkB1 hlB_7 hl2_7 epClustBurst_valid epClustBurst, 77 / 80, 13523 / (25 * 10 ^ 11),
    10001 / 10 ^ 6, 861 / 10 ^ 14, 19097 / 50000, 887 / 62500, 25813 / 10 ^ 8, 40089 / 10 ^ 7
  mkB1 hlB_8 hl2_8 epClustBurst_valid epClustBurst, 11 / 10, 227 / (390625 * 10 ^ 6),
    10001 / 10 ^ 6, 60873 / 10 ^ 17, 4161 / 12500, 81251 / 10 ^ 7, 729 / 6250000, 323 / 156250
  exact ⟨hlB_0, hl2_0, hlB_1, hl2_1, hlB_2, hl2_2, hlB_3, hl2_3, hlB_4, hl2_4, hlB_5, hl2_5, hlB_6, hl2_6, hlB_7, hl2_7, hlB_8, hl2_8⟩

private abbrev cl_ls_fL012 : Fin 5 → ℝ := ![
    3861 / (5 * 10 ^ 6), 613 / 625000, 157 / 125000, 1671 / 10 ^ 6, 463 / (2 * 10 ^ 5)]

private theorem cl_ls_hfL012_ge : ∀ k :
    Fin 5,
    lossThreeCramer expNegQuad epClustOut epClustMed epClustChan epClustBurst (max 0 (11 / 20 -
    (k.val : ℝ) * ((11 / 20) / 4))) (max 0 (11 / 20 - (k.val :
    ℝ) * ((11 / 20) / 4))) (max 0 (2 * (11 / 20) - (k.val : ℝ) * ((11 / 20) / 4))) ≤ cl_ls_fL012 k := by
  obtain ⟨hoB_0, ho2_0, hoB_1, ho2_1, hoB_2, ho2_2, hoB_3, ho2_3, hoB_4, ho2_4, hoB_5, ho2_5, hoB_6, ho2_6, hoB_7, ho2_7, hoB_8, ho2_8⟩ := cl_ls_spk_miss_le_ho_cramer
  obtain ⟨hmB_0, hm2_0, hmB_1, hm2_1, hmB_2, hm2_2, hmB_3, hm2_3, hmB_4, hm2_4, hmB_5, hm2_5, hmB_6, hm2_6, hmB_7, hm2_7, hmB_8, hm2_8⟩ := cl_ls_spk_miss_le_hm_cramer
  obtain ⟨hcB_0, hc2_0, hcB_1, hc2_1, hcB_2, hc2_2, hcB_3, hc2_3, hcB_4, hc2_4, hcB_5, hc2_5, hcB_6, hc2_6, hcB_7, hc2_7, hcB_8, hc2_8⟩ := cl_ls_spk_miss_le_hc_cramer
  obtain ⟨hlB_0, hl2_0, hlB_1, hl2_1, hlB_2, hl2_2, hlB_3, hl2_3, hlB_4, hl2_4, hlB_5, hl2_5, hlB_6, hl2_6, hlB_7, hl2_7, hlB_8, hl2_8⟩ := cl_ls_spk_miss_le_hl_cramer
  mks2 hst2_0 hm2_0 hc2_0 epClustMed epClustChan, 31 / 500
  mks2 hst2_1 hm2_1 hc2_1 epClustMed epClustChan, 49247 / 10 ^ 6
  mks2 hst2_2 hm2_2 hc2_2 epClustMed epClustChan, 41637 / 10 ^ 6
  mks2 hst2_3 hm2_3 hc2_3 epClustMed epClustChan, 18199 / (5 * 10 ^ 5)
  mks2 hst2_4 hm2_4 hc2_4 epClustMed epClustChan, 4043 / 125000
  mks2 hst2_5 hm2_5 hc2_5 epClustMed epClustChan, 29029 / 10 ^ 6
  mks2 hst2_6 hm2_6 hc2_6 epClustMed epClustChan, 26241 / 10 ^ 6
  mks2 hst2_7 hm2_7 hc2_7 epClustMed epClustChan, 477 / 20000
  mks2 hst2_8 hm2_8 hc2_8 epClustMed epClustChan, 5443 / 250000
  mkl2 hlt2_0 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_0 hst2_0 hl2_0 epClustOut
    epClustMed epClustChan epClustBurst, 33 / 2500
  mkl2 hlt2_1 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_1 hst2_1 hl2_1 epClustOut
    epClustMed epClustChan epClustBurst, 26787 / (5 * 10 ^ 6)
  mkl2 hlt2_2 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_2 hst2_2 hl2_2 epClustOut
    epClustMed epClustChan epClustBurst, 18453 / (5 * 10 ^ 6)
  mkl2 hlt2_3 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_3 hst2_3 hl2_3 epClustOut
    epClustMed epClustChan epClustBurst, 28949 / 10 ^ 7
  mkl2 hlt2_4 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_4 hst2_4 hl2_4 epClustOut
    epClustMed epClustChan epClustBurst, 463 / (2 * 10 ^ 5)
  mkl2 hlt2_5 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_5 hst2_5 hl2_5 epClustOut
    epClustMed epClustChan epClustBurst, 9347 / (5 * 10 ^ 6)
  mkl2 hlt2_6 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_6 hst2_6 hl2_6 epClustOut
    epClustMed epClustChan epClustBurst, 15237 / 10 ^ 7
  mkl2 hlt2_7 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_7 hst2_7 hl2_7 epClustOut
    epClustMed epClustChan epClustBurst, 6271 / (5 * 10 ^ 6)
  mkl2 hlt2_8 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_8 hst2_8 hl2_8 epClustOut
    epClustMed epClustChan epClustBurst, 5217 / (5 * 10 ^ 6)
  let fL012 : Fin 5 → ℝ := cl_ls_fL012
  have hfL012_ge : ∀ k :
    Fin 5,
    lossThreeCramer expNegQuad epClustOut epClustMed epClustChan epClustBurst (max 0 (11 / 20 -
    (k.val : ℝ) * ((11 / 20) / 4))) (max 0 (11 / 20 - (k.val :
    ℝ) * ((11 / 20) / 4))) (max 0 (2 * (11 / 20) - (k.val : ℝ) * ((11 / 20) / 4))) ≤ fL012 k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · have h1e : max 0 (11 / 20 - ((0 : Fin 5).val : ℝ) * ((11 / 20) / 4)) = 11 / 20 := by norm_num
      have h2e : max 0 (2 * (11 / 20) - ((0 : Fin 5).val : ℝ) * ((11 / 20) / 4)) = 11 / 10 := by
        norm_num
      rw [h1e, h2e]
      mk3 ho3 epClustOut_valid ho2_8 hoB_8 hoB_4 epClustOut, 71609 / 10 ^ 8
      mk3 hm3 epClustMed_valid hm2_8 hmB_8 hmB_4 epClustMed, 5893 / 625000
      mk3 hc3 epClustChan_valid hc2_8 hcB_8 hcB_4 epClustChan, 2057 / (2 * 10 ^ 5)
      mk3 hl3 epClustBurst_valid hl2_8 hlB_8 hlB_4 epClustBurst, 5007 / (5 * 10 ^ 6)
      mks3 hs3 epClustMed_valid epClustChan_valid hst2_8 hm3 hc3 hm2_4 hm2_8 hc2_4 hc2_8 epClustMed
        epClustChan, 5443 / 250000
      exact loss_three_le epClustOut_valid epClustMed_valid epClustChan_valid epClustBurst_valid
        (by norm_num) (by norm_num)
        (by norm_num) hlt2_8 ho3 hs3 hl3 ho2_4 ho2_8 ho2_4 hst2_4 hst2_8 hst2_4 hl2_4 hl2_8 hl2_4
        (by norm_num [epClustOut, epClustMed, epClustChan, epClustBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, fL012])
    · have h1e : max 0 (11 / 20 - ((1 : Fin 5).val : ℝ) * ((11 / 20) / 4)) = 33 / 80 := by norm_num
      have h2e : max 0 (2 * (11 / 20) - ((1 : Fin 5).val : ℝ) * ((11 / 20) / 4)) = 77 / 80 := by
        norm_num
      rw [h1e, h2e]
      mk3 ho3 epClustOut_valid ho2_7 hoB_7 hoB_3 epClustOut, 9137 / 10 ^ 7
      mk3 hm3 epClustMed_valid hm2_7 hmB_7 hmB_3 epClustMed, 427 / 40000
      mk3 hc3 epClustChan_valid hc2_7 hcB_7 hcB_3 epClustChan, 11271 / 10 ^ 6
      mk3 hl3 epClustBurst_valid hl2_7 hlB_7 hlB_3 epClustBurst, 10161 / 10 ^ 7
      mks3 hs3 epClustMed_valid epClustChan_valid hst2_7 hm3 hc3 hm2_3 hm2_7 hc2_3 hc2_7 epClustMed
        epClustChan, 477 / 20000
      exact loss_three_le epClustOut_valid epClustMed_valid epClustChan_valid epClustBurst_valid
        (by norm_num) (by norm_num)
        (by norm_num) hlt2_7 ho3 hs3 hl3 ho2_3 ho2_7 ho2_3 hst2_3 hst2_7 hst2_3 hl2_3 hl2_7 hl2_3
        (by norm_num [epClustOut, epClustMed, epClustChan, epClustBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, fL012])
    · have h1e : max 0 (11 / 20 - ((2 : Fin 5).val : ℝ) * ((11 / 20) / 4)) = 11 / 40 := by norm_num
      have h2e : max 0 (2 * (11 / 20) - ((2 : Fin 5).val : ℝ) * ((11 / 20) / 4)) = 33 / 40 := by
        norm_num
      rw [h1e, h2e]
      mk3 ho3 epClustOut_valid ho2_6 hoB_6 hoB_2 epClustOut, 2923 / (25 * 10 ^ 5)
      mk3 hm3 epClustMed_valid hm2_6 hmB_6 hmB_2 epClustMed, 2987 / 250000
      mk3 hc3 epClustChan_valid hc2_6 hcB_6 hcB_2 epClustChan, 12389 / 10 ^ 6
      mk3 hl3 epClustBurst_valid hl2_6 hlB_6 hlB_2 epClustBurst, 5961 / (5 * 10 ^ 6)
      mks3 hs3 epClustMed_valid epClustChan_valid hst2_6 hm3 hc3 hm2_2 hm2_6 hc2_2 hc2_6 epClustMed
        epClustChan, 26241 / 10 ^ 6
      exact loss_three_le epClustOut_valid epClustMed_valid epClustChan_valid epClustBurst_valid
        (by norm_num) (by norm_num)
        (by norm_num) hlt2_6 ho3 hs3 hl3 ho2_2 ho2_6 ho2_2 hst2_2 hst2_6 hst2_2 hl2_2 hl2_6 hl2_2
        (by norm_num [epClustOut, epClustMed, epClustChan, epClustBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, fL012])
    · have h1e : max 0 (11 / 20 - ((3 : Fin 5).val : ℝ) * ((11 / 20) / 4)) = 11 / 80 := by norm_num
      have h2e : max 0 (2 * (11 / 20) - ((3 : Fin 5).val : ℝ) * ((11 / 20) / 4)) = 11 / 16 := by
        norm_num
      rw [h1e, h2e]
      mk3 ho3 epClustOut_valid ho2_5 hoB_5 hoB_1 epClustOut, 7461 / (5 * 10 ^ 6)
      mk3 hm3 epClustMed_valid hm2_5 hmB_5 hmB_1 epClustMed, 2693 / (2 * 10 ^ 5)
      mk3 hc3 epClustChan_valid hc2_5 hcB_5 hcB_1 epClustChan, 683 / 50000
      mk3 hl3 epClustBurst_valid hl2_5 hlB_5 hlB_1 epClustBurst, 17171 / (5 * 10 ^ 6)
      mks3 hs3 epClustMed_valid epClustChan_valid hst2_5 hm3 hc3 hm2_1 hm2_5 hc2_1 hc2_5 epClustMed
        epClustChan, 29029 / 10 ^ 6
      exact loss_three_le epClustOut_valid epClustMed_valid epClustChan_valid epClustBurst_valid
        (by norm_num) (by norm_num)
        (by norm_num) hlt2_5 ho3 hs3 hl3 ho2_1 ho2_5 ho2_1 hst2_1 hst2_5 hst2_1 hl2_1 hl2_5 hl2_1
        (by norm_num [epClustOut, epClustMed, epClustChan, epClustBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, fL012])
    · have h1e : max 0 (11 / 20 - ((4 : Fin 5).val : ℝ) * ((11 / 20) / 4)) = 0 := by norm_num
      have h2e : max 0 (2 * (11 / 20) - ((4 : Fin 5).val : ℝ) * ((11 / 20) / 4)) = 11 / 20 := by
        norm_num
      rw [h1e, h2e]
      mk3 ho3 epClustOut_valid ho2_4 hoB_4 hoB_0 epClustOut, 3809 / (2 * 10 ^ 6)
      mk3 hm3 epClustMed_valid hm2_4 hmB_4 hmB_0 epClustMed, 15317 / 10 ^ 6
      mk3 hc3 epClustChan_valid hc2_4 hcB_4 hcB_0 epClustChan, 15123 / 10 ^ 6
      mk3 hl3 epClustBurst_valid hl2_4 hlB_4 hlB_0 epClustBurst, 10007 / 10 ^ 6
      mks3 hs3 epClustMed_valid epClustChan_valid hst2_4 hm3 hc3 hm2_0 hm2_4 hc2_0 hc2_4 epClustMed
        epClustChan, 4043 / 125000
      exact loss_three_le epClustOut_valid epClustMed_valid epClustChan_valid epClustBurst_valid
        (by norm_num) (by norm_num)
        (by norm_num) hlt2_4 ho3 hs3 hl3 ho2_0 ho2_4 ho2_0 hst2_0 hst2_4 hst2_0 hl2_0 hl2_4 hl2_0
        (by norm_num [epClustOut, epClustMed, epClustChan, epClustBurst, TwoPhaseEpisodes.load,
        TwoPhaseEpisodes.mean, fL012])
  exact hfL012_ge

private abbrev cl_ls_spk_miss_le_uR : Fin 5 → ℝ := ![
    1 / 500, 2151 / 10 ^ 9, 639 / (25 * 10 ^ 10), 4879 / 10 ^ 15, 963 / (5 * 10 ^ 16)]
private abbrev cl_ls_spk_miss_le_vR : Fin 5 → ℝ := ![
    1 / 100, 6977 / 10 ^ 7, 947 / (2 * 10 ^ 7), 209 / (625 * 10 ^ 5), 2521 / 10 ^ 10]
private abbrev cl_ls_spk_miss_le_rR : Fin 5 → ℝ := ![
    599 / 50000, 1437 / (2 * 10 ^ 6), 1217 / (25 * 10 ^ 6), 1717 / (5 * 10 ^ 8),
    323 / (125 * 10 ^ 7)]
private abbrev cl_ls_spk_miss_le_fL01 : Fin 5 → ℝ := ![
    463 / (2 * 10 ^ 5), 579 / (2 * 10 ^ 5), 3691 / 10 ^ 6, 2679 / (5 * 10 ^ 5), 33 / 2500]
private abbrev cl_ls_spk_miss_le_fL02 : Fin 5 → ℝ := ![
    261 / 250000, 251 / (2 * 10 ^ 5), 381 / 250000, 187 / 10 ^ 5, 463 / (2 * 10 ^ 5)]
private abbrev cl_ls_spk_miss_le_fL012 : Fin 5 → ℝ := cl_ls_fL012
private abbrev cl_ls_spk_miss_le_fS01 : Fin 5 → ℝ := ![647 / 20000, 91 / 2500, 1041 / 25000, 197 / 4000, 31 / 500]
private abbrev cl_ls_spk_miss_le_fS02 : Fin 5 → ℝ := ![1089 / 50000, 477 / 20000, 21 / 800, 2903 / 10 ^ 5, 647 / 20000]
private abbrev cl_ls_spk_miss_le_fo1 : Fin 5 → ℝ := ![
    381 / (2 * 10 ^ 5), 1221 / (5 * 10 ^ 5), 787 / 250000, 4179 / 10 ^ 6, 7 / 1000]
private abbrev cl_ls_spk_miss_le_fo2 : Fin 5 → ℝ := ![
    1847 / (25 * 10 ^ 5), 9289 / 10 ^ 7, 47 / 40000, 1493 / 10 ^ 6, 381 / (2 * 10 ^ 5)]
private abbrev cl_ls_spk_miss_le_fl1 : Fin 5 → ℝ := ![1001 / 10 ^ 5, 1009 / 10 ^ 5, 1097 / 10 ^ 5, 2217 / 10 ^ 5, 1 / 10]
private abbrev cl_ls_spk_miss_le_fl2 : Fin 5 → ℝ := ![
    1001 / 10 ^ 5, 1001 / 10 ^ 5, 1001 / 10 ^ 5, 1001 / 10 ^ 5, 1001 / 10 ^ 5]

private theorem cl_ls_spk_miss_le_prep :
    (∀ k : Fin 5, min epLapHost.load (epLapHost.longer expNegQuad ((k.val :
    ℝ) * ((11 / 20) / 4))) ≤ cl_ls_spk_miss_le_uR k) ∧ (∀ k : Fin 5, scaledLonger 1 epWifiLink expNegQuad ((k.val :
    ℝ) * ((11 / 20) / 4)) ≤ cl_ls_spk_miss_le_vR k) ∧ (∀ k : Fin 5, abelConvAt cl_ls_spk_miss_le_uR cl_ls_spk_miss_le_vR k ≤ cl_ls_spk_miss_le_rR k) ∧ (∀ k :
    Fin 5,
    lossTwiceCramer expNegQuad epClustOut epClustMed epClustChan epClustBurst (max 0 (11 / 20 -
    (k.val : ℝ) * ((11 / 20) / 4))) ≤ cl_ls_spk_miss_le_fL01 k) ∧ (∀ k :
    Fin 5,
    lossTwiceCramer expNegQuad epClustOut epClustMed epClustChan epClustBurst (max 0 (2 *
    (11 / 20) - (k.val : ℝ) * ((11 / 20) / 4))) ≤ cl_ls_spk_miss_le_fL02 k) ∧ (∀ k :
    Fin 5, stormTwiceCramer expNegQuad epClustMed epClustChan (max 0 (11 / 20 - (k.val :
    ℝ) * ((11 / 20) / 4))) ≤ cl_ls_spk_miss_le_fS01 k) ∧ (∀ k :
    Fin 5, stormTwiceCramer expNegQuad epClustMed epClustChan (max 0 (2 * (11 / 20) - (k.val :
    ℝ) * ((11 / 20) / 4))) ≤ cl_ls_spk_miss_le_fS02 k) ∧ (∀ k : Fin 5, epTwiceCramer epClustOut expNegQuad (max 0 (11 / 20 - (k.val :
    ℝ) * ((11 / 20) / 4))) ≤ cl_ls_spk_miss_le_fo1 k) ∧ (∀ k : Fin 5, epTwiceCramer epClustOut expNegQuad (max 0 (2 * (11 / 20) - (k.val :
    ℝ) * ((11 / 20) / 4))) ≤ cl_ls_spk_miss_le_fo2 k) ∧ (∀ k : Fin 5, epTwiceCramer epClustBurst expNegQuad (max 0 (11 / 20 - (k.val :
    ℝ) * ((11 / 20) / 4))) ≤ cl_ls_spk_miss_le_fl1 k) ∧ (∀ k :
    Fin 5, epTwiceCramer epClustBurst expNegQuad (max 0 (2 * (11 / 20) - (k.val :
    ℝ) * ((11 / 20) / 4))) ≤ cl_ls_spk_miss_le_fl2 k) := by
  let uR : Fin 5 → ℝ := cl_ls_spk_miss_le_uR
  let vR : Fin 5 → ℝ := cl_ls_spk_miss_le_vR
  let rR : Fin 5 → ℝ := cl_ls_spk_miss_le_rR
  have huR : ∀ k : Fin 5, min epLapHost.load (epLapHost.longer expNegQuad ((k.val :
    ℝ) * ((11 / 20) / 4))) ≤ uR k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · ml0 epLapHost uR
    · ml1 epLapHost_valid epLapHost uR, 17937 / 10 ^ 5, 551 / 2500
    · ml1 epLapHost_valid epLapHost uR, 659 / 20000, 49171 / 10 ^ 6
    · ml1 epLapHost_valid epLapHost uR, 67819 / 10 ^ 7, 2351 / (2 * 10 ^ 5)
    · ml1 epLapHost_valid epLapHost uR, 16739 / 10 ^ 7, 3199 / 10 ^ 6
  have hvR : ∀ k : Fin 5, scaledLonger 1 epWifiLink expNegQuad ((k.val :
    ℝ) * ((11 / 20) / 4)) ≤ vR k := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · sl0 epWifiLink vR
    · sl1 epWifiLink_valid epWifiLink vR, 12571 / 25000, 11539 / 20000
    · sl1 epWifiLink_valid epWifiLink vR, 25287 / 10 ^ 5, 4161 / 12500
    · sl1 epWifiLink_valid epWifiLink vR, 12731 / 10 ^ 5, 4803 / 25000
    · sl1 epWifiLink_valid epWifiLink vR, 32201 / (5 * 10 ^ 5), 11103 / 10 ^ 5
  have hstepR : ∀ k : Fin 5, abelConvAt uR vR k ≤ rR k := by abel5 uR vR rR
  obtain ⟨hoB_0, ho2_0, hoB_1, ho2_1, hoB_2, ho2_2, hoB_3, ho2_3, hoB_4, ho2_4, hoB_5, ho2_5, hoB_6, ho2_6, hoB_7, ho2_7, hoB_8, ho2_8⟩ := cl_ls_spk_miss_le_ho_cramer
  obtain ⟨hmB_0, hm2_0, hmB_1, hm2_1, hmB_2, hm2_2, hmB_3, hm2_3, hmB_4, hm2_4, hmB_5, hm2_5, hmB_6, hm2_6, hmB_7, hm2_7, hmB_8, hm2_8⟩ := cl_ls_spk_miss_le_hm_cramer
  obtain ⟨hcB_0, hc2_0, hcB_1, hc2_1, hcB_2, hc2_2, hcB_3, hc2_3, hcB_4, hc2_4, hcB_5, hc2_5, hcB_6, hc2_6, hcB_7, hc2_7, hcB_8, hc2_8⟩ := cl_ls_spk_miss_le_hc_cramer
  obtain ⟨hlB_0, hl2_0, hlB_1, hl2_1, hlB_2, hl2_2, hlB_3, hl2_3, hlB_4, hl2_4, hlB_5, hl2_5, hlB_6, hl2_6, hlB_7, hl2_7, hlB_8, hl2_8⟩ := cl_ls_spk_miss_le_hl_cramer
  mks2 hst2_0 hm2_0 hc2_0 epClustMed epClustChan, 31 / 500
  mks2 hst2_1 hm2_1 hc2_1 epClustMed epClustChan, 49247 / 10 ^ 6
  mks2 hst2_2 hm2_2 hc2_2 epClustMed epClustChan, 41637 / 10 ^ 6
  mks2 hst2_3 hm2_3 hc2_3 epClustMed epClustChan, 18199 / (5 * 10 ^ 5)
  mks2 hst2_4 hm2_4 hc2_4 epClustMed epClustChan, 4043 / 125000
  mks2 hst2_5 hm2_5 hc2_5 epClustMed epClustChan, 29029 / 10 ^ 6
  mks2 hst2_6 hm2_6 hc2_6 epClustMed epClustChan, 26241 / 10 ^ 6
  mks2 hst2_7 hm2_7 hc2_7 epClustMed epClustChan, 477 / 20000
  mks2 hst2_8 hm2_8 hc2_8 epClustMed epClustChan, 5443 / 250000
  mkl2 hlt2_0 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_0 hst2_0 hl2_0 epClustOut
    epClustMed epClustChan epClustBurst, 33 / 2500
  mkl2 hlt2_1 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_1 hst2_1 hl2_1 epClustOut
    epClustMed epClustChan epClustBurst, 26787 / (5 * 10 ^ 6)
  mkl2 hlt2_2 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_2 hst2_2 hl2_2 epClustOut
    epClustMed epClustChan epClustBurst, 18453 / (5 * 10 ^ 6)
  mkl2 hlt2_3 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_3 hst2_3 hl2_3 epClustOut
    epClustMed epClustChan epClustBurst, 28949 / 10 ^ 7
  mkl2 hlt2_4 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_4 hst2_4 hl2_4 epClustOut
    epClustMed epClustChan epClustBurst, 463 / (2 * 10 ^ 5)
  mkl2 hlt2_5 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_5 hst2_5 hl2_5 epClustOut
    epClustMed epClustChan epClustBurst, 9347 / (5 * 10 ^ 6)
  mkl2 hlt2_6 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_6 hst2_6 hl2_6 epClustOut
    epClustMed epClustChan epClustBurst, 15237 / 10 ^ 7
  mkl2 hlt2_7 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_7 hst2_7 hl2_7 epClustOut
    epClustMed epClustChan epClustBurst, 6271 / (5 * 10 ^ 6)
  mkl2 hlt2_8 epClustMed_valid epClustChan_valid epClustBurst_valid ho2_8 hst2_8 hl2_8 epClustOut
    epClustMed epClustChan epClustBurst, 5217 / (5 * 10 ^ 6)
  let fL01 : Fin 5 → ℝ := cl_ls_spk_miss_le_fL01
  let fL02 : Fin 5 → ℝ := cl_ls_spk_miss_le_fL02
  let fL012 : Fin 5 → ℝ := cl_ls_spk_miss_le_fL012
  let fS01 : Fin 5 → ℝ := cl_ls_spk_miss_le_fS01
  let fS02 : Fin 5 → ℝ := cl_ls_spk_miss_le_fS02
  let fo1 : Fin 5 → ℝ := cl_ls_spk_miss_le_fo1
  let fo2 : Fin 5 → ℝ := cl_ls_spk_miss_le_fo2
  let fl1 : Fin 5 → ℝ := cl_ls_spk_miss_le_fl1
  let fl2 : Fin 5 → ℝ := cl_ls_spk_miss_le_fl2
  have hfL01_ge : ∀ k :
    Fin 5,
    lossTwiceCramer expNegQuad epClustOut epClustMed epClustChan epClustBurst (max 0 (11 / 20 -
    (k.val : ℝ) * ((11 / 20) / 4))) ≤ fL01 k := by
    lk5_all fL01 hlt2_4 hlt2_3 hlt2_2 hlt2_1 hlt2_0
  have hfL02_ge : ∀ k :
    Fin 5,
    lossTwiceCramer expNegQuad epClustOut epClustMed epClustChan epClustBurst (max 0 (2 *
    (11 / 20) - (k.val : ℝ) * ((11 / 20) / 4))) ≤ fL02 k := by
    lk5_all fL02 hlt2_8 hlt2_7 hlt2_6 hlt2_5 hlt2_4
  have hfS01_ge : ∀ k :
    Fin 5, stormTwiceCramer expNegQuad epClustMed epClustChan (max 0 (11 / 20 - (k.val :
    ℝ) * ((11 / 20) / 4))) ≤ fS01 k := by
    lk5_all fS01 hst2_4 hst2_3 hst2_2 hst2_1 hst2_0
  have hfS02_ge : ∀ k :
    Fin 5, stormTwiceCramer expNegQuad epClustMed epClustChan (max 0 (2 * (11 / 20) - (k.val :
    ℝ) * ((11 / 20) / 4))) ≤ fS02 k := by
    lk5_all fS02 hst2_8 hst2_7 hst2_6 hst2_5 hst2_4
  have hfo1_ge : ∀ k : Fin 5, epTwiceCramer epClustOut expNegQuad (max 0 (11 / 20 - (k.val :
    ℝ) * ((11 / 20) / 4))) ≤ fo1 k := by
    lk5_all fo1 ho2_4 ho2_3 ho2_2 ho2_1 ho2_0
  have hfo2_ge : ∀ k : Fin 5, epTwiceCramer epClustOut expNegQuad (max 0 (2 * (11 / 20) - (k.val :
    ℝ) * ((11 / 20) / 4))) ≤ fo2 k := by
    lk5_all fo2 ho2_8 ho2_7 ho2_6 ho2_5 ho2_4
  have hfl1_ge : ∀ k : Fin 5, epTwiceCramer epClustBurst expNegQuad (max 0 (11 / 20 - (k.val :
    ℝ) * ((11 / 20) / 4))) ≤ fl1 k := by
    lk5_all fl1 hl2_4 hl2_3 hl2_2 hl2_1 hl2_0
  have hfl2_ge : ∀ k :
    Fin 5, epTwiceCramer epClustBurst expNegQuad (max 0 (2 * (11 / 20) - (k.val :
    ℝ) * ((11 / 20) / 4))) ≤ fl2 k := by
    lk5_all fl2 hl2_8 hl2_7 hl2_6 hl2_5 hl2_4
  exact ⟨huR, hvR, hstepR, hfL01_ge, hfL02_ge, hfS01_ge, hfS02_ge, hfo1_ge, hfo2_ge, hfl1_ge, hfl2_ge⟩

private theorem cl_ls_spk_miss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD :
      Prior clusteredWifi.told (mkRegimeMember clusteredWifi) P D) (s : Fin 2)
    {ι : Type*} {st : ι → Time} {sq : ι → ℕ} {sym : Fin (4 + 2) → ι}
    {ℓ : Fin (4 + 2)} {att : ℕ → ι} {tCap : Time} {missed : Set Ω}
    (hsch :
      EvalLinkSchedule clusteredWifi s (piecewiseGrid5 ⟨83,
      by decide⟩) 3 (11 / 20) st sq sym ℓ att tCap D missed) :
    P missed ≤ ENNReal.ofReal (2417 / (5 * 10 ^ 5)) := by
  have hov : evalSpeakerOverhead clusteredWifi s ≤ 205 / 9600 := evalSpeakerOverhead_le clusteredWifi s
  let uR := cl_ls_spk_miss_le_uR
  let vR := cl_ls_spk_miss_le_vR
  let rR := cl_ls_spk_miss_le_rR
  let fL01 := cl_ls_spk_miss_le_fL01
  let fL02 := cl_ls_spk_miss_le_fL02
  let fL012 := cl_ls_spk_miss_le_fL012
  let fS01 := cl_ls_spk_miss_le_fS01
  let fS02 := cl_ls_spk_miss_le_fS02
  let fo1 := cl_ls_spk_miss_le_fo1
  let fo2 := cl_ls_spk_miss_le_fo2
  let fl1 := cl_ls_spk_miss_le_fl1
  let fl2 := cl_ls_spk_miss_le_fl2
  obtain ⟨huR, hvR, hstepR, hfL01_ge, hfL02_ge, hfS01_ge, hfS02_ge, hfo1_ge, hfo2_ge, hfl1_ge, hfl2_ge⟩ := cl_ls_spk_miss_le_prep
  have hfL012_ge := cl_ls_hfL012_ge
  exact
    evalK3_full_miss_le hD (clust_delaySpecs s) (clust_linkEpisodes s) hsch (Dnet := 14051 / 9600)
      (by have hL : piecewiseGrid5 ⟨83, by decide⟩ = 297 / 200 := by norm_num [piecewiseGrid5]
          rw [hL]; linarith only [hov]) (by norm_num)
      (hDsym := (fun j' => cl_ls_s1_dsym hD s _ _))
      (hD0 := (cl_ls_s1_d0 hD s _ _))
      (hD1 := (cl_ls_s1_d1 hD s _ _))
      (hD2 := (cl_ls_s1_d2 hD s _ _))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (uR := uR) (vR := vR) (rR := rR) (fL01 := fL01) (fL02 := fL02) (fL012 := fL012)
      (fS01 := fS01) (fS02 := fS02) (fo1 := fo1) (fo2 := fo2) (fl1 := fl1) (fl2 := fl2)
      (by fin5_p uR) (by fin5_p vR) (by fin5_p vR) (by fin5_a vR) (by fin5_p rR)
      (by simpa [clust_delaySpecs] using huR) (by simpa [clust_delaySpecs] using hvR) hstepR
      (by norm_num [fL01]) (by fin5_m fL01) (by norm_num [fL01, clust_linkEpisodes, epClustOut,
        epClustMed, epClustChan, epClustBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [clust_linkEpisodes] using hfL01_ge)
      (by norm_num [fL02]) (by fin5_m fL02) (by norm_num [fL02, clust_linkEpisodes, epClustOut,
        epClustMed, epClustChan, epClustBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [clust_linkEpisodes] using hfL02_ge)
      (by norm_num [fL012]) (by fin5_m fL012) (by norm_num [fL012, clust_linkEpisodes, epClustOut,
        epClustMed, epClustChan, epClustBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [clust_linkEpisodes] using hfL012_ge)
      (by norm_num [fS01]) (by fin5_m fS01) (by norm_num [fS01, clust_linkEpisodes, epClustOut,
        epClustMed, epClustChan, epClustBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [clust_linkEpisodes] using hfS01_ge)
      (by norm_num [fS02]) (by fin5_m fS02) (by norm_num [fS02, clust_linkEpisodes, epClustOut,
        epClustMed, epClustChan, epClustBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [clust_linkEpisodes] using hfS02_ge)
      (by norm_num [fo1]) (by fin5_m fo1) (by norm_num [fo1, clust_linkEpisodes, epClustOut,
        epClustMed, epClustChan, epClustBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [clust_linkEpisodes] using hfo1_ge)
      (by norm_num [fo2]) (by fin5_m fo2) (by norm_num [fo2, clust_linkEpisodes, epClustOut,
        epClustMed, epClustChan, epClustBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [clust_linkEpisodes] using hfo2_ge)
      (by norm_num [fl1]) (by fin5_m fl1) (by norm_num [fl1, clust_linkEpisodes, epClustOut,
        epClustMed, epClustChan, epClustBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [clust_linkEpisodes] using hfl1_ge)
      (by norm_num [fl2]) (by fin5_m fl2) (by norm_num [fl2, clust_linkEpisodes, epClustOut,
        epClustMed, epClustChan, epClustBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean,
        lossOnceBound]) (by simpa [clust_linkEpisodes] using hfl2_ge)
      (pL01 := 2323 / 10 ^ 6) (pL02 := 1047 / 10 ^ 6) (pL012 := 7777 / 10 ^ 7)
      (pS01 := 3241 / 10 ^ 5) (pS02 := 2181 / 10 ^ 5)
      (pL01D2 := 151 / (5 * 10 ^ 5)) (pL02D1 := 797 / 10 ^ 7) (pL12D0 := 33151 / 10 ^ 9)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      (abelRelBound_fin5_le (by norm_num [rR, fL01, clust_linkEpisodes, epClustOut, epClustMed,
        epClustChan, epClustBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound]))
      (abelRelBound_fin5_le (by norm_num [rR, fL02, clust_linkEpisodes, epClustOut, epClustMed,
        epClustChan, epClustBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound]))
      (abelRelBound_fin5_le (by norm_num [rR, fL012, clust_linkEpisodes, epClustOut, epClustMed,
        epClustChan, epClustBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound]))
      (abelRelBound_fin5_le (by norm_num [rR, fS01, clust_linkEpisodes, epClustOut, epClustMed,
        epClustChan, epClustBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound]))
      (abelRelBound_fin5_le (by norm_num [rR, fS02, clust_linkEpisodes, epClustOut, epClustMed,
        epClustChan, epClustBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound]))
      (by
        have h1 := abelRelBound_fin5_le (pE := 2197 / 10 ^ 5) (r := rR) (f := fo1) (fTop :=
          epClustOut.load) (q :=
          24427 / (5 * 10 ^ 8)) (by norm_num [rR, fo1, epClustOut, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        have h2 := abelRelBound_fin5_le (pE := min (2197 / 10 ^ 5) (3241 / 10 ^ 5)) (r := rR) (f :=
          fl1) (fTop := epClustBurst.load) (q :=
          22233 / 10 ^ 8) (by norm_num [rR, fl1, epClustBurst, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        rw [clust_linkEpisodes]; norm_num [epClustOut, epClustMed, epClustChan, epClustBurst,
          TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound] at h1 h2 ⊢; linarith)
      (by
        have h1 := abelRelBound_fin5_le (pE := 6441 / 10 ^ 6) (r := rR) (f := fo2) (fTop :=
          epClustOut.load) (q :=
          61781 / 10 ^ 10) (by norm_num [rR, fo2, epClustOut, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        have h2 := abelRelBound_fin5_le (pE := min (6441 / 10 ^ 6) (2181 / 10 ^ 5)) (r := rR) (f :=
          fl2) (fTop := epClustBurst.load) (q :=
          32249 / (5 * 10 ^ 8)) (by norm_num [rR, fl2, epClustBurst, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        rw [clust_linkEpisodes]; norm_num [epClustOut, epClustMed, epClustChan, epClustBurst,
          TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound] at h1 h2 ⊢; linarith)
      (by
        have h1 := abelRelBound_fin5_le (pE := 447 / (2 * 10 ^ 5)) (r := rR) (f := fo1) (fTop :=
          epClustOut.load) (q :=
          60251 / 10 ^ 10) (by norm_num [rR, fo1, epClustOut, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        have h2 := abelRelBound_fin5_le (pE := min (447 / (2 * 10 ^ 5)) (3241 / 10 ^ 5)) (r :=
          rR) (f := fl1) (fTop := epClustBurst.load) (q :=
          5999 / (25 * 10 ^ 7)) (by norm_num [rR, fl1, epClustBurst, TwoPhaseEpisodes.load,
          TwoPhaseEpisodes.mean])
        rw [clust_linkEpisodes]; norm_num [epClustOut, epClustMed, epClustChan, epClustBurst,
          TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound] at h1 h2 ⊢; linarith)
      (by fin_cases s <;> norm_num [fecArqK3MissBound, clusteredWifi, RegimeLayout.link, pairSelect, RegimeLayout.told,
        mkRegimeTold, wifiLink, clusteredWifiLink, clust_linkEpisodes, epClustOut, epClustMed,
        epClustChan, epClustBurst, TwoPhaseEpisodes.load, TwoPhaseEpisodes.mean, lossOnceBound])

/-- Certified `(4 + 2, 4)` MDS-FEC + `K = 3` ARQ per-speaker miss bounds for `clusteredWifi`
under `lipSyncWeights` at `piecewiseGrid5 ⟨83, _⟩ = 297 / 200` (`δ = 11 / 20`). -/
theorem clusteredWifi_lipSync_evalMiss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior clusteredWifi.told (mkRegimeMember clusteredWifi) P D)
    {ι₀ ι₁ : Type*} {st₀ : ι₀ → Time} {sq₀ : ι₀ → ℕ} {sym₀ : Fin (4 + 2) → ι₀}
    {ℓ₀ : Fin (4 + 2)} {att₀ : ℕ → ι₀} {tCap₀ : Time} {m₀ : Set Ω}
    {st₁ : ι₁ → Time} {sq₁ : ι₁ → ℕ} {sym₁ : Fin (4 + 2) → ι₁}
    {ℓ₁ : Fin (4 + 2)} {att₁ : ℕ → ι₁} {tCap₁ : Time} {m₁ : Set Ω}
    (hsch₀ :
      EvalLinkSchedule clusteredWifi 0 (piecewiseGrid5 ⟨83,
      by decide⟩) 3 (11 / 20) st₀ sq₀ sym₀ ℓ₀ att₀ tCap₀ D m₀)
    (hsch₁ :
      EvalLinkSchedule clusteredWifi 1 (piecewiseGrid5 ⟨83,
      by decide⟩) 3 (11 / 20) st₁ sq₁ sym₁ ℓ₁ att₁ tCap₁ D m₁) :
    P m₀ ≤ ENNReal.ofReal (2417 / (5 * 10 ^ 5)) ∧ P m₁ ≤ ENNReal.ofReal (2417 / (5 * 10 ^ 5)) :=
  ⟨cl_ls_spk_miss_le hD 0 hsch₀, cl_ls_spk_miss_le hD 1 hsch₁⟩

/-- Certified `coupledObj` upper bound for `clusteredWifi` under `lipSyncWeights` on
  `piecewiseGrid5`
at `j = 83` (`L = 297 / 200`, `J ≤ 393370`), for constant-level and `coupledGridOpt`. -/
theorem clusteredWifi_lipSync_evalCoupledObj_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Dw : Ω → Draw (Fin 3) 2} (hD : Prior clusteredWifi.told (mkRegimeMember clusteredWifi) P Dw)
    {ι₀ ι₁ : Type*} {st₀ : ι₀ → Time} {sq₀ : ι₀ → ℕ} {sym₀ : Fin (4 + 2) → ι₀}
    {ℓ₀ : Fin (4 + 2)} {att₀ : ℕ → ι₀} {tCap₀ : Time} {m₀ : Set Ω}
    {st₁ : ι₁ → Time} {sq₁ : ι₁ → ℕ} {sym₁ : Fin (4 + 2) → ι₁}
    {ℓ₁ : Fin (4 + 2)} {att₁ : ℕ → ι₁} {tCap₁ : Time} {m₁ : Set Ω}
    (hsch₀ :
      EvalLinkSchedule clusteredWifi 0 (piecewiseGrid5 ⟨83,
      by decide⟩) 3 (11 / 20) st₀ sq₀ sym₀ ℓ₀ att₀ tCap₀ Dw m₀)
    (hsch₁ :
      EvalLinkSchedule clusteredWifi 1 (piecewiseGrid5 ⟨83,
      by decide⟩) 3 (11 / 20) st₁ sq₁ sym₁ ℓ₁ att₁ tCap₁ Dw m₁)
    {D : Fin 2 → ℝ → ℝ}
    (hD₀ : D 0 (piecewiseGrid5 ⟨83,
      by decide⟩) ≤ evalMissWeight clusteredWifi lipSyncWeights * (P m₀).toReal)
    (hD₁ : D 1 (piecewiseGrid5 ⟨83,
      by decide⟩) ≤ evalMissWeight clusteredWifi lipSyncWeights * (P m₁).toReal) :
    coupledObj 2 lipSyncWeights (1 / 20) D (fun _ => piecewiseGrid5 ⟨83, by decide⟩) ≤ 393370
    ∧ coupledObj 2 lipSyncWeights (1 / 20) D (coupledGridOpt lipSyncWeights
      (1 / 20) piecewiseGrid5 D) ≤ 393370 := by
  have _ := hD.prob
  obtain ⟨hm₀, hm₁⟩ := clusteredWifi_lipSync_evalMiss_le hD hsch₀ hsch₁
  exact evalCoupledObj_of_miss_le clusteredWifi lipSyncWeights ⟨83,
    by decide⟩ (by norm_num) (by norm_num) hm₀ hm₁ hD₀ hD₁
    (by rw [evalMissWeight_lipSync]; norm_num [Optimal.V2.levelPenalty, lipSyncWeights,
    piecewiseGrid5])

/-! ### Comparisons against `RegimeFloors` universal, star, and no-ARQ floors -/

/-- Certified ratio and baseline-beating comparisons against the 12 `RegimeFloors` rows:
- beats `asymmetricLan` `starEndToEnd` (`544.9`) by `> 1.90×` (`286.79`),
- beats `noArq` on all four Wi-Fi low-latency deployments (`17.9×`, `17.9×`, `10.8×`, `4.5×`),
- certifies tight ratios to every universal lower bound across all 12 `(regime, weights)` rows. -/
theorem evalRegimeFloors_comparisons :
    (∃ t, CertifiedFloors wiredLan lowLatencyWeights t ∧ (25177 / 100 :
      ℝ) ≤ (29 / 25) * t.universal) ∧
    (∃ t, CertifiedFloors wiredLan lipSyncWeights t ∧ (2087 / 2 : ℝ) ≤ (79 / 50) * t.universal) ∧
    (∃ t, CertifiedFloors asymmetricLan lowLatencyWeights t ∧ (28679 / 100 :
      ℝ) ≤ (13 / 10) * t.universal ∧ (28679 / 100 : ℝ) < t.starEndToEnd) ∧
    (∃ t, CertifiedFloors asymmetricLan lipSyncWeights t ∧ (1517 : ℝ) ≤ (213 / 100) * t.universal) ∧
    (∃ t, CertifiedFloors wifi lowLatencyWeights t ∧ (13292 / 5 :
      ℝ) ≤ (171 / 100) * t.universal ∧ (13292 / 5 : ℝ) < t.noArq) ∧
    (∃ t, CertifiedFloors wifi lipSyncWeights t ∧ (56854 : ℝ) ≤ (207 / 100) * t.universal) ∧
    (∃ t, CertifiedFloors hybridWiredWifi lowLatencyWeights t ∧ (13292 / 5 :
      ℝ) ≤ (93 / 50) * t.universal ∧ (13292 / 5 : ℝ) < t.noArq) ∧
    (∃ t, CertifiedFloors hybridWiredWifi lipSyncWeights t ∧ (56854 :
      ℝ) ≤ (207 / 100) * t.universal) ∧
    (∃ t, CertifiedFloors mixedSpeakerWifi lowLatencyWeights t ∧ (10972 / 5 :
      ℝ) ≤ (39 / 25) * t.universal ∧ (10972 / 5 : ℝ) < t.noArq) ∧
    (∃ t, CertifiedFloors mixedSpeakerWifi lipSyncWeights t ∧ (39428 :
      ℝ) ≤ (197 / 100) * t.universal) ∧
    (∃ t, CertifiedFloors clusteredWifi lowLatencyWeights t ∧ (48372 / 5 :
      ℝ) ≤ (137 / 50) * t.universal ∧ (48372 / 5 : ℝ) < t.noArq) ∧
    (∃ t, CertifiedFloors clusteredWifi lipSyncWeights t ∧ (393370 :
      ℝ) ≤ (117 / 20) * t.universal) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨_, wiredLan_lowLatency_floors, by norm_num⟩
  · exact ⟨_, wiredLan_lipSync_floors, by norm_num⟩
  · exact ⟨_, asymmetricLan_lowLatency_floors, by norm_num, by norm_num⟩
  · exact ⟨_, asymmetricLan_lipSync_floors, by norm_num⟩
  · exact ⟨_, wifi_lowLatency_floors, by norm_num, by norm_num⟩
  · exact ⟨_, wifi_lipSync_floors, by norm_num⟩
  · exact ⟨_, hybridWiredWifi_lowLatency_floors, by norm_num, by norm_num⟩
  · exact ⟨_, hybridWiredWifi_lipSync_floors, by norm_num⟩
  · exact ⟨_, mixedSpeakerWifi_lowLatency_floors, by norm_num, by norm_num⟩
  · exact ⟨_, mixedSpeakerWifi_lipSync_floors, by norm_num⟩
  · exact ⟨_, clusteredWifi_lowLatency_floors, by norm_num, by norm_num⟩
  · exact ⟨_, clusteredWifi_lipSync_floors, by norm_num⟩

end WifiAndClusteredCerts

end Unisono.Solutions.Adaptive
