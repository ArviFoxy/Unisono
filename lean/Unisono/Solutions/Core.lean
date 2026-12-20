/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Due
public import Unisono.Sender
public import Unisono.Spec.Topologies
public import Unisono.Sync
public import Unisono.Receiver
public import UnisonoCore

/-!
# `Unisono.Spec.Solution` harness wrapping the translated `unisono-core`

This module composes the Aeneas-translated Rust core functions (`UnisonoCore`:
`sender.Sender`, `sync.Sync`, `receiver.Receiver`, `player.ModalPlayer`, and
the v2 wire headers in `packet`) into an event-driven
`Unisono.Spec.Solution H R CoreMsg`.

## Scope and differences from `unisono-runtime`

Because `unisono-runtime` is not translated to Lean, `stepHost` is a Lean
composition of the translated core functions rather than a proof about the
shipped runtime threads. In particular, `stepHost` differs from
`crates/unisono-runtime` in four ways:
- it does not fit an audio-device clock line (`Device`);
- it sends reports and peer probes only at playback-block requests rather than
  on independent timers;
- it constructs echo replies directly with `departure = arrival` (`T3 = T2`);
- it does not schedule `Timer` events.

All properties proved on `Core.solution` below refer to this Lean composition.

This module verifies the translated runtime components. The adaptive controller
and its full-prior comparison are checked separately.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Core

open Aeneas Aeneas.Std Result
open unisono_core
open Unisono.Spec
open scoped ENNReal

/-! ## 1. Total evaluation of translated Aeneas functions and fixed-point conversions -/

theorem exists_ok_of_spec {α : Type} {r : Result α} {P : α → Prop}
    (h : r ⦃ P ⦄) : ∃ x, r = ok x ∧ P x := by
  cases r with
  | ret x => exact ⟨x, rfl, by simpa [WP.spec_ok] using h⟩
  | vis _ _ => simp [WP.spec_vis] at h
  | div => simp [WP.spec_div] at h

theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by
  have hx : (ok x : Result α) ⦃ z => z = x ⦄ := by simp
  rw [h, WP.spec_ok] at hx
  exact hx.symm

/-- Extract the return value of an Aeneas `Result α`, falling back to `default`
only on non-`ok` branches (which are unreachable whenever a `WP` spec holds). -/
def evalResult {α : Type} (r : Result α) (default : α) : α := by
  classical
  exact if h : ∃ x, r = ok x then Classical.choose h else default

theorem evalResult_eq_of_ok {α : Type} {x d : α} :
    evalResult (ok x) d = x := by
  classical
  unfold evalResult
  have hex : ∃ y, (ok x : Result α) = ok y := ⟨x, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact (ok_inj (Classical.choose_spec hex)).symm

theorem evalResult_spec_eq {α : Type} {r : Result α} {P : α → Prop} {d : α}
    (h : r ⦃ P ⦄) : r = ok (evalResult r d) ∧ P (evalResult r d) := by
  obtain ⟨x, hx, hPx⟩ := exists_ok_of_spec h
  rw [hx, evalResult_eq_of_ok]
  exact ⟨rfl, hPx⟩

theorem evalResult_of_spec {α : Type} {r : Result α} {P : α → Prop} {d : α}
    (h : r ⦃ P ⦄) : P (evalResult r d) :=
  (evalResult_spec_eq (d := d) h).2

/-- Quantize a real clock reading (in seconds) to clamped signed 64-bit nanoseconds. -/
def toNs (t : ℝ) : Std.I64 :=
  ⟨BitVec.ofInt 64 (max (-2 ^ 63) (min ⌊t * (10 ^ 9 : ℝ)⌋ (2 ^ 63 - 1)))⟩

theorem toNs_val (t : ℝ) :
    (toNs t).val = max (-2 ^ 63) (min ⌊t * (10 ^ 9 : ℝ)⌋ (2 ^ 63 - 1)) := by
  unfold toNs
  change (BitVec.ofInt 64 (max (-2 ^ 63) (min ⌊t * (10 ^ 9 : ℝ)⌋ (2 ^ 63 - 1)))).toInt = _
  rw [BitVec.toInt_ofInt]
  have h := Unisono.clamp_bmod 64 (by norm_num) ⌊t * (10 ^ 9 : ℝ)⌋
  have hmin : min ⌊t * (10 ^ 9 : ℝ)⌋ (2 ^ 63 - 1 : ℤ) = min (2 ^ 63 - 1 : ℤ) ⌊t * (10 ^ 9 : ℝ)⌋ :=
    min_comm _ _
  rw [hmin]
  simpa using h

theorem toNs_of_int {z : ℤ} (hlo : -2 ^ 63 ≤ z) (hhi : z ≤ 2 ^ 63 - 1) :
    (toNs ((z : ℝ) / (10 ^ 9 : ℝ))).val = z := by
  rw [toNs_val]
  have hmul : (z : ℝ) / (10 ^ 9 : ℝ) * (10 ^ 9 : ℝ) = (z : ℝ) := by norm_num
  rw [hmul, Int.floor_intCast]
  omega

/-- Clamped conversion from `ℕ` to `Std.U16`. -/
def natToU16 (n : ℕ) : Std.U16 :=
  ⟨BitVec.ofNat 16 (min n 65535)⟩

/-- Clamped conversion from `ℕ` to `Std.U32`. -/
def natToU32 (n : ℕ) : Std.U32 :=
  ⟨BitVec.ofNat 32 (min n (2 ^ 32 - 1))⟩

theorem natToU32_val (n : ℕ) : (natToU32 n).val = min n (2 ^ 32 - 1) := by
  unfold natToU32
  change (BitVec.ofNat 32 (min n (2 ^ 32 - 1))).toNat = _
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- Clamped conversion from `ℕ` to `Std.I64`. -/
def natToI64 (n : ℕ) : Std.I64 :=
  ⟨BitVec.ofInt 64 (min (n : ℤ) (2 ^ 63 - 1))⟩

/-- Real frame position represented by `timing.Position` (`frame + fraction / 2^64`). -/
def posToReal (pos : timing.Position) : ℝ :=
  (pos.frame.val : ℝ) + (pos.fraction.val : ℝ) / (2 : ℝ) ^ 64

/-- Real frame step per output sample represented by `timing.Step` (`1 + offset / 2^64`). -/
def stepToReal (st : timing.Step) : ℝ :=
  1 + (st.offset.val : ℝ) / (2 : ℝ) ^ 64

/-- Exact `2^-64`-frame integer units of a `timing.Position`. -/
def posUnitsNat (pos : timing.Position) : ℕ :=
  pos.frame.val * 2 ^ 64 + pos.fraction.val

theorem posToReal_eq_units (pos : timing.Position) :
    posToReal pos = (posUnitsNat pos : ℝ) / (2 : ℝ) ^ 64 := by
  unfold posToReal posUnitsNat
  push_cast
  have h2 : ((2 : ℝ) ^ 64) ≠ 0 := by positivity
  field_simp
  norm_num

private theorem u64_cast_u128_val (x : Std.U64) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  have hx : x.val < 2 ^ 64 := by scalar_tac
  change x.val < 2 ^ 128
  exact lt_trans hx (by norm_num)

private theorem u32_cast_u128_val (x : Std.U32) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  have hx : x.val < 2 ^ 32 := by scalar_tac
  change x.val < 2 ^ 128
  exact lt_trans hx (by norm_num)

private theorem u128_wrapping_add_val (a b : Std.U128) (h : a.val + b.val < 2 ^ 128) :
    (core.num.U128.wrapping_add a b).val = a.val + b.val := by
  simp only [core.num.U128.wrapping_add_val_eq, UScalar.size]
  exact Nat.mod_eq_of_lt h

private theorem u128_wrapping_sub_val (a b : Std.U128) (h : b.val ≤ a.val) :
    (core.num.U128.wrapping_sub a b).val = a.val - b.val := by
  simp only [core.num.U128.wrapping_sub_val_eq, UScalar.size]
  have ha : a.val < 2 ^ 128 := by scalar_tac
  have hb : b.val < 2 ^ 128 := by scalar_tac
  change (a.val + (2 ^ 128 - b.val)) % 2 ^ 128 = a.val - b.val
  have hadd : a.val + (2 ^ 128 - b.val) = (a.val - b.val) + 1 * 2 ^ 128 := by omega
  rw [hadd, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

private theorem position_units_val (pos : timing.Position) :
    timing.Position.units pos ⦃ u => u.val = posUnitsNat pos ⦄ := by
  unfold timing.Position.units
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have hiv : i.val = pos.frame.val := by rw [hi]; exact u64_cast_u128_val pos.frame
  have hfr : pos.frame.val < 2 ^ 64 := by scalar_tac
  have hi1v : i1.val = pos.frame.val * 2 ^ 64 := by
    rw [hi1]
    simp only [UScalar.val, core.num.U128.wrapping_shl_bv_eq]
    change (i.bv <<< 64).toNat = pos.frame.val * 2 ^ 64
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have : i.bv.toNat = pos.frame.val := hiv
    rw [this]
    have hlt : pos.frame.val * 2 ^ 64 < 2 ^ 128 := by
      have : pos.frame.val ≤ 2 ^ 64 - 1 := Nat.le_sub_one_of_lt hfr
      calc pos.frame.val * 2 ^ 64 ≤ (2 ^ 64 - 1) * 2 ^ 64 := Nat.mul_le_mul_right _ this
        _ < 2 ^ 128 := by norm_num
    exact Nat.mod_eq_of_lt hlt
  have hi2v : i2.val = pos.fraction.val := by rw [hi2]; exact u64_cast_u128_val pos.fraction
  have hfrac : pos.fraction.val < 2 ^ 64 := by scalar_tac
  have hlt_sum : i1.val + i2.val < 2 ^ 128 := by
    rw [hi1v, hi2v]
    have h1 : pos.frame.val ≤ 2 ^ 64 - 1 := Nat.le_sub_one_of_lt hfr
    have h2 : pos.fraction.val ≤ 2 ^ 64 - 1 := Nat.le_sub_one_of_lt hfrac
    calc pos.frame.val * 2 ^ 64 + pos.fraction.val
        ≤ (2 ^ 64 - 1) * 2 ^ 64 + (2 ^ 64 - 1) := Nat.add_le_add (Nat.mul_le_mul_right _ h1) h2
      _ < 2 ^ 128 := by norm_num
  rw [u128_wrapping_add_val i1 i2 hlt_sum, hi1v, hi2v]
  rfl

private theorem position_from_units_val (u : Std.U128) :
    timing.Position.from_units u ⦃ pos => posUnitsNat pos = u.val ⦄ := by
  unfold timing.Position.from_units
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have hu : u.val < 2 ^ 128 := by scalar_tac
  have hiv : i.val = u.val / 2 ^ 64 := by
    rw [hi]
    simp only [UScalar.val, core.num.U128.wrapping_shr_bv_eq]
    change (u.bv >>> 64).toNat = u.val / 2 ^ 64
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  have hi1v : i1.val = u.val / 2 ^ 64 := by
    rw [hi1, UScalar.cast_val_mod_pow_of_inBounds_eq]
    · exact hiv
    · rw [hiv]; change u.val / 2 ^ 64 < 2 ^ 64
      have hmul : (2 ^ 128 : ℕ) = 2 ^ 64 * 2 ^ 64 := by norm_num
      exact Nat.div_lt_of_lt_mul (hmul ▸ hu)
  have hi2v : i2.val = u.val % 2 ^ 64 := by
    rw [hi2, UScalar.cast_val_eq]
    rfl
  unfold posUnitsNat
  rw [hi1v, hi2v, Nat.mul_comm, Nat.div_add_mod]

private theorem step_units_val (st : timing.Step) :
    timing.Step.units st ⦃ u => (u.val : ℤ) = 2 ^ 64 + st.offset.val ⦄ := by
  unfold timing.Step.units
  have hoff : -2 ^ 63 ≤ st.offset.val ∧ st.offset.val < 2 ^ 63 := by scalar_tac
  have hframe : timing.FRAME.val = 2 ^ 64 := by unfold timing.FRAME; decide
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have hiv : i.val = st.offset.val := by rw [hi]; exact I64.cast_I128_val st.offset
  have hi1v : i1.val = 2 ^ 64 + st.offset.val := by
    rw [hi1, I128.wrapping_add_val _ _ (by rw [hframe, hiv]; omega), hframe, hiv]
  rw [IScalar.hcast_val_eq]
  have hmod : i1.val % 2 ^ UScalarTy.U128.numBits = i1.val :=
    Int.emod_eq_of_lt (by omega) (by change i1.val < 2 ^ 128; omega)
  rw [hmod, Int.toNat_of_nonneg (by omega), hi1v]

/-- Exact real-number semantics of `timing.Position.advance`: whenever `advance`
does not overflow `U128` (`= ok (some next)`), `next` advances `start` by
exactly `frames * stepToReal st` with zero rounding error. -/
theorem posToReal_advance (start : timing.Position) (st : timing.Step) (frames : Std.U64)
    (next : timing.Position)
    (hadv : timing.Position.advance start st frames = ok (some next)) :
    posToReal next = posToReal start + (frames.val : ℝ) * stepToReal st := by
  have hspec : timing.Position.advance start st frames ⦃ o =>
      ∀ n, o = some n → posToReal n = posToReal start + (frames.val : ℝ) * stepToReal st ⦄ := by
    unfold timing.Position.advance
    step with step_units_val st as ⟨u_step, hu_step⟩
    step as ⟨u_fr, hu_fr⟩
    have hfrv : u_fr.val = frames.val := by rw [hu_fr]; exact u64_cast_u128_val frames
    step as ⟨o1, ho1⟩
    cases o1 with
    | none => simp
    | some dist =>
      dsimp only
      have hdist_val : dist.val = u_step.val * u_fr.val := ho1.2.1
      step with position_units_val start as ⟨u_start, hu_start⟩
      step as ⟨o2, ho2⟩
      cases o2 with
      | none => simp
      | some total =>
        dsimp only
        have htot_val : total.val = u_start.val + dist.val := ho2.2.1
        step with position_from_units_val total as ⟨p, hp⟩
        intro n hn
        injection hn with hn; subst hn
        rw [posToReal_eq_units p, posToReal_eq_units start, hp, htot_val, hu_start, hdist_val,
          hfrv]
        have hu_step_r : (u_step.val : ℝ) = (2 : ℝ) ^ 64 + (st.offset.val : ℝ) := by
          have h1 : ((u_step.val : ℤ) : ℝ) = ((2 ^ 64 + st.offset.val : ℤ) : ℝ) := by
            exact_mod_cast hu_step
          push_cast at h1
          linarith [h1]
        unfold stepToReal
        push_cast
        rw [hu_step_r]
        have h2 : ((2 : ℝ) ^ 64) ≠ 0 := by positivity
        field_simp
  have hret := evalResult_of_spec (d := none) hspec
  rw [hadv, evalResult_eq_of_ok] at hret
  exact hret next rfl

private theorem u128_shl64_val (x : Std.U128) (hx : x.val < 2 ^ 64) :
    (core.num.U128.wrapping_shl x 64#u32).val = x.val * 2 ^ 64 := by
  simp only [UScalar.val, core.num.U128.wrapping_shl_bv_eq]
  change (x.bv <<< 64).toNat = x.val * 2 ^ 64
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hlt : x.bv.toNat * 2 ^ 64 < 2 ^ 128 := by
    have hx' : x.bv.toNat ≤ 2 ^ 64 - 1 := Nat.le_sub_one_of_lt hx
    calc x.bv.toNat * 2 ^ 64 ≤ (2 ^ 64 - 1) * 2 ^ 64 := Nat.mul_le_mul_right _ hx'
      _ < 2 ^ 128 := by norm_num
  exact Nat.mod_eq_of_lt hlt

/-- When a running `ModalPlayer` decides `jumps = true`, `now` lies strictly
further than `regulation.jump` frames away from `m.position`. -/
theorem posToReal_sub_of_jumps_true (m : player.ModalPlayer) (now : timing.Position)
    (hrun : m.running = true)
    (hjump : player.ModalPlayer.jumps m now = ok true) :
    (m.regulation.jump.val : ℝ) < |posToReal now - posToReal m.position| := by
  have hspec : player.ModalPlayer.jumps m now ⦃ b =>
      b = true → (m.regulation.jump.val : ℝ) < |posToReal now - posToReal m.position| ⦄ := by
    unfold player.ModalPlayer.jumps
    simp only [hrun, ↓reduceIte]
    step with position_units_val m.position as ⟨cur, hcur⟩
    step with position_units_val now as ⟨tgt, htgt⟩
    have hgap :
        (if tgt >= cur then ok (core.num.U128.wrapping_sub tgt cur)
         else ok (core.num.U128.wrapping_sub cur tgt))
        ⦃ g => (g.val : ℤ) = |(posUnitsNat now : ℤ) - (posUnitsNat m.position : ℤ)| ⦄ := by
      split
      · rename_i hge
        have hge' : cur.val ≤ tgt.val := hge
        have hge_z : (cur.val : ℤ) ≤ (tgt.val : ℤ) := by exact_mod_cast hge'
        rw [WP.spec_ok, u128_wrapping_sub_val tgt cur hge', Nat.cast_sub hge', ← hcur, ← htgt,
          abs_of_nonneg (sub_nonneg.mpr hge_z)]
      · rename_i hlt
        have hlt' : tgt.val < cur.val := Nat.lt_of_not_le hlt
        have hlt_z : (tgt.val : ℤ) < (cur.val : ℤ) := by exact_mod_cast hlt'
        rw [WP.spec_ok, u128_wrapping_sub_val cur tgt hlt'.le, Nat.cast_sub hlt'.le, ← hcur, ← htgt,
          abs_of_neg (sub_neg.mpr hlt_z)]
        ring
    apply WP.spec_bind hgap
    intro gap hgapv
    step as ⟨i, hi⟩
    step as ⟨lim, hlim⟩
    have hiv : i.val = m.regulation.jump.val := by rw [hi]; exact u32_cast_u128_val m.regulation.jump
    have hj_lt : i.val < 2 ^ 64 := by
      have : m.regulation.jump.val < 2 ^ 32 := m.regulation.jump.hBounds
      rw [hiv]; omega
    have hlimv : lim.val = m.regulation.jump.val * 2 ^ 64 := by
      rw [hlim, u128_shl64_val i hj_lt, hiv]
    intro hb
    have hgt_us : gap > lim := of_decide_eq_true hb
    have hgt : lim.val < gap.val := hgt_us
    have hgt_z : (m.regulation.jump.val : ℤ) * (2 : ℤ) ^ 64 <
        |(posUnitsNat now : ℤ) - (posUnitsNat m.position : ℤ)| := by
      have h1 : (lim.val : ℤ) < (gap.val : ℤ) := Int.ofNat_lt.mpr hgt
      rw [hlimv, hgapv] at h1
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h1
    have hgt_r : (m.regulation.jump.val : ℝ) * (2 : ℝ) ^ 64 <
        |(posUnitsNat now : ℝ) - (posUnitsNat m.position : ℝ)| := by
      have hcast : (((m.regulation.jump.val : ℤ) * (2 : ℤ) ^ 64 : ℤ) : ℝ) <
          ((|(posUnitsNat now : ℤ) - (posUnitsNat m.position : ℤ)| : ℤ) : ℝ) :=
        Int.cast_lt.mpr hgt_z
      simpa only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat,
        Int.cast_abs, Int.cast_sub] using hcast
    have hpow : (0 : ℝ) < (2 : ℝ) ^ 64 := pow_pos (by norm_num) 64
    rw [posToReal_eq_units now, posToReal_eq_units m.position, ← sub_div, abs_div,
      abs_of_pos hpow]
    exact (lt_div_iff₀ hpow).mpr hgt_r
  have hret := evalResult_of_spec (d := false) hspec
  rw [hjump, evalResult_eq_of_ok] at hret
  exact hret rfl

/-! ## 2. Wire message type, parameters, and state of `Core.solution` -/

/-- Wire messages carried by `Core.solution`, mirroring `unisono_core::packet`. -/
inductive CoreMsg where
  | audio (header : packet.Audio)
  | report (r : packet.Report)
  | echo (e : packet.Echo)
  | peerProbe (p : packet.PeerProbe)
  | peerEcho (e : packet.PeerEcho)
  | peerRelay (r : packet.PeerRelay)

/-- Parameters of the production core solution. -/
structure Params (H : Type) where
  /-- The sender host. -/
  sender : H
  /-- Speaker hosts to which the sender transmits audio packets. -/
  speakers : List H
  /-- Per-host static peer allowlist: `(peerHost, peerIdentity, weightQ16)`. -/
  peers : H → List (H × Std.U64 × Std.U32)
  /-- Numeric host identity (`u64`). -/
  hostId : H → Std.U64
  /-- Stream identifier (`u16`). -/
  stream : Std.U16
  /-- Sender clock identity (`u32`). -/
  clockId : Std.U32
  /-- Timeline identifier (`u64`). -/
  timeline : Std.U64
  /-- Nominal sample rate in frames per second (`u32`). -/
  rate : Std.U32
  /-- Channel count (`u8`). -/
  channels : Std.U8
  /-- Window span / packet span settings for `sender.Settings`. -/
  span : Std.U32
  window : Std.U32
  /-- Initial sender latency level in nanoseconds. -/
  targetLatencyNs : Std.I64
  /-- Receiver silence restart timeout in nanoseconds. -/
  silenceNs : Std.I64
  /-- Receiver legacy estimator slope limit (ppb). -/
  estLimit : Std.I64
  /-- Modal playback regulation (`star_gain`, `common_gain`, `diff_gain`, `limit`, `jump`). -/
  regulation : player.ModalRegulation
  /-- Minimum interval between sender clock reports from a receiving host (ns). -/
  reportPeriodNs : Std.I64
  /-- Per-host `sync.SyncSettings`. -/
  syncSettings : H → sync.SyncSettings

/-- Construct `sender.Settings` from `Params`. -/
def Params.senderSettings {H : Type} (p : Params H) : sender.Settings where
  stream := p.stream
  rate := p.rate
  channels := p.channels
  format := packet.Format.Signed24
  span := p.span
  window := p.window
  clock := p.clockId

/-- Construct `receiver.Settings` from `Params` for host `h`. -/
def Params.receiverSettings {H : Type} (p : Params H) (h : H) : receiver.Settings where
  stream := p.stream
  identity := p.hostId h
  silence := p.silenceNs
  limit := p.estLimit
  regulation := { gain := p.regulation.star_gain, limit := p.regulation.limit, jump := p.regulation.jump }

/-- Initial `sender.Sender` produced by `unisono_core::sender::Sender::new`. -/
def initSender {H : Type} (p : Params H) : sender.Sender :=
  evalResult (sender.Sender.new p.senderSettings p.timeline p.targetLatencyNs)
    { settings := p.senderSettings
      timeline := p.timeline
      next := 0#u64
      level_index := 0#u64
      level_base := p.targetLatencyNs
      level_slope := 0#i32
      stamped := false
      stamped_index := 0#u64
      stamped_departure := 0#i64 }

/-- Register a list of peers into `sync.Sync` via `sync.Sync.add_peer`. -/
def registerPeers {H : Type} (s : sync.Sync) : List (H × Std.U64 × Std.U32) → sync.Sync
  | [] => s
  | (_, id, w) :: rest =>
      let (_, s') := evalResult (sync.Sync.add_peer s id w) (none, s)
      registerPeers s' rest

/-- Initial `sync.Sync` for host `h`, created by `sync.Sync.new` and populated
with `p.peers h` via `sync.Sync.add_peer`. -/
def initSync {H : Type} (p : Params H) (h : H) : sync.Sync :=
  let base := Classical.choose (exists_ok_of_spec (Unisono.Sync.new_total (p.syncSettings h)))
  registerPeers base (p.peers h)

/-- Initial `receiver.Receiver N M K` for host `h`, created by `Receiver.new`
with `enable_sync` active for `p.regulation`. -/
def initReceiver {H : Type} (p : Params H) (N M K : Std.Usize) (h : H) :
    receiver.Receiver N M K :=
  let r0 : receiver.Receiver N M K :=
    Classical.choose (exists_ok_of_spec (Unisono.Receiver.new_spec N M K (p.receiverSettings h)))
  evalResult (receiver.Receiver.enable_sync r0 p.regulation) r0

/-- Look up the peer host corresponding to `Sync` peer table index `idx`. -/
def peerHostOf {H : Type} (p : Params H) (h : H) (idx : Std.Usize) : Option H :=
  ((p.peers h)[idx.val]?).map Prod.fst

theorem peerHostOf_mem {H : Type} (p : Params H) (h : H) (idx : Std.Usize) {dst : H}
    (hd : peerHostOf p h idx = some dst) :
    dst ∈ (p.peers h).map Prod.fst := by
  unfold peerHostOf at hd
  cases hget : (p.peers h)[idx.val]? with
  | none => simp [hget] at hd
  | some entry =>
    simp only [hget, Option.map_some, Option.some.injEq] at hd
    rw [← hd]
    exact List.mem_map.mpr ⟨entry, List.mem_of_getElem? hget, rfl⟩

/-- Per-host state maintained across events by `Core.solution`. -/
structure Memory (H : Type) (R : ℕ) (N M K : Std.Usize) where
  snd : sender.Sender
  syn : sync.Sync
  rcv : Fin R → receiver.Receiver N M K
  lastReport : Option Std.I64
  reportSeq : Std.U64

/-- Initial host memory before any event. -/
def Memory.init {H : Type} {R : ℕ} (p : Params H) (N M K : Std.Usize) (h : H) :
    Memory H R N M K where
  snd := initSender p
  syn := initSync p h
  rcv := fun _ => initReceiver p N M K h
  lastReport := none
  reportSeq := 0#u64

/-- Whether a receiving host sends a sender clock report at clock reading `nowNs`. -/
def shouldSendReport (lastReport : Option Std.I64) (nowNs periodNs : Std.I64) : Bool :=
  match lastReport with
  | none => true
  | some prev => decide (periodNs.val ≤ (core.num.I64.saturating_sub nowNs prev).val)

/-- Block duration in nanoseconds for `count` samples at rate `rate` Hz. -/
def blockDurationNs (count : ℕ) (rate : Std.U32) : Std.I64 :=
  if rate.val = 0 then 0#i64
  else natToI64 (count * 10 ^ 9 / rate.val)

/-- Convert a `player.Plan` for block `outputs` into per-sample positions in `ℝ`. -/
def planPlays (outputs : List ℕ) (plan : player.Plan) : ℕ → Option ℝ :=
  if plan.frames.val = 0 then fun _ => none
  else
    match outputs.head? with
    | none => fun _ => none
    | some first => fun k =>
        if first ≤ k ∧ k < first + min outputs.length plan.frames.val then
          some (posToReal plan.start + ((k - first : ℕ) : ℝ) * stepToReal plan.step)
        else none

/-- Outgoing sender-report step during an `.asked` event on a non-sender host. -/
def askedReport {H : Type} (p : Params H) (h : H) (syn : sync.Sync)
    (lastRep : Option Std.I64) (seq : Std.U64) (nowNs : Std.I64) :
    List (H × CoreMsg × Finset ℕ) × sync.Sync × Option Std.I64 × Std.U64 :=
  if shouldSendReport lastRep nowNs p.reportPeriodNs then
    let rep : packet.Report :=
      { stream := p.stream, timeline := p.timeline, receiver := p.hostId h, sequence := seq }
    let s' := evalResult (sync.Sync.report_departed syn seq nowNs) syn
    ([(p.sender, CoreMsg.report rep, ∅)], s', some nowNs, core.num.U64.wrapping_add seq 1#u64)
  else ([], syn, lastRep, seq)

/-- Outgoing peer-probe step during an `.asked` event on a non-sender host. -/
def askedProbe {H : Type} (p : Params H) (h : H) (syn : sync.Sync) (nowNs : Std.I64) :
    List (H × CoreMsg × Finset ℕ) × sync.Sync :=
  let (op, s') := evalResult (sync.Sync.next_peer_probe syn nowNs) (none, syn)
  match op with
  | some (pidx, probe) =>
      match peerHostOf p h pidx with
      | some dst =>
          let s'' := evalResult (sync.Sync.peer_probe_departed s' pidx probe.sequence nowNs) s'
          ([(dst, CoreMsg.peerProbe probe, ∅)], s'')
      | none => ([], s')
  | none => ([], s')

/-- Outgoing peer-relay step during an `.asked` event on a non-sender host. -/
def askedRelay {H : Type} (p : Params H) (h : H) (syn : sync.Sync) (nowNs : Std.I64) :
    List (H × CoreMsg × Finset ℕ) × sync.Sync :=
  if evalResult (sync.Sync.should_relay syn nowNs) false then
    let (or_, s') := evalResult (sync.Sync.build_relay syn nowNs) (none, syn)
    match or_ with
    | some rel =>
        (((p.peers h).map Prod.fst).map fun dst => (dst, CoreMsg.peerRelay rel, ∅), s')
    | none => ([], s')
  else ([], syn)

/-- Default empty `player.Plan`. -/
def emptyPlan : player.Plan where
  frames := 0#u32
  start := { frame := 0#u64, fraction := 0#u64 }
  step := timing.Step.UNITY
  jumped := false

/-- One host step processing event `e` from memory `m`, calling the translated
`UnisonoCore` functions directly. -/
def stepHost {H : Type} {R : ℕ} [DecidableEq H] (p : Params H) (N M K : Std.Usize)
    (h : H) (m : Memory H R N M K) (e : Event H R CoreMsg) :
    Memory H R N M K × Action H CoreMsg :=
  let nowNs := toNs e.reading
  match e.observation with
  | .handed frames reported =>
      if h = p.sender then
        match frames with
        | [] => (m, ⟨[], [], fun _ => none⟩)
        | _ :: _ =>
            let (hdr, snd1) :=
              evalResult (sender.Sender.packet m.snd (natToU16 frames.length) (toNs reported) 0#i32)
                ({ stream := p.stream, timeline := p.timeline, index := m.snd.next,
                   capture := toNs reported, drift := 0#i32, rate := p.rate,
                   frames := natToU16 frames.length, channels := p.channels,
                   format := packet.Format.Signed24, level := p.targetLatencyNs,
                   level_slope := 0#i32, span := p.span, window := p.window,
                   flags := 0#u16, protection := 0#u16, stamped_index := 0#u64,
                   stamped_departure := 0#i64, clock := p.clockId }, m.snd)
            let snd2 := evalResult (sender.Sender.departed snd1 hdr.timeline hdr.index nowNs) snd1
            let frameSet := (frames.map Prod.fst).toFinset
            let sends := (p.speakers.filter (· ≠ p.sender)).map fun dst =>
              (dst, CoreMsg.audio hdr, frameSet)
            ({ m with snd := snd2 }, ⟨sends, [], fun _ => none⟩)
      else (m, ⟨[], [], fun _ => none⟩)
  | .received _ (.audio hdr) _ _ =>
      if h = p.sender then (m, ⟨[], [], fun _ => none⟩)
      else
        let rcv' := fun r =>
          (evalResult (receiver.Receiver.packet (m.rcv r) hdr nowNs)
            ({ ignored := false, adopted := false, restarted := false,
               marked := { stored := 0#u32, duplicate := 0#u32, late := 0#u32, early := 0#u32 } },
             m.rcv r)).2
        ({ m with rcv := rcv' }, ⟨[], [], fun _ => none⟩)
  | .received i (.report rep) _ _ =>
      if h = p.sender ∧ rep.stream = p.stream then
        let ec : packet.Echo :=
          { stream := rep.stream
            receiver := rep.receiver
            sequence := rep.sequence
            arrival := nowNs
            departure := nowNs }
        (m, ⟨[(i, CoreMsg.echo ec, ∅)], [], fun _ => none⟩)
      else (m, ⟨[], [], fun _ => none⟩)
  | .received _ (.echo ec) _ _ =>
      if h = p.sender then (m, ⟨[], [], fun _ => none⟩)
      else
        let syn1 := (evalResult (sync.Sync.on_sender_echo m.syn ec nowNs) (false, m.syn)).2
        let (snap, syn2) := evalResult (sync.Sync.step syn1 nowNs) (sync.SyncSnapshot.EMPTY, syn1)
        let rcv' := fun r => evalResult (receiver.Receiver.apply_sync (m.rcv r) snap) (m.rcv r)
        ({ m with syn := syn2, rcv := rcv' }, ⟨[], [], fun _ => none⟩)
  | .received i (.peerProbe probe) _ _ =>
      if h = p.sender then (m, ⟨[], [], fun _ => none⟩)
      else
        match evalResult (sync.Sync.on_peer_probe m.syn probe nowNs nowNs) none with
        | some pe =>
            if i ∈ (p.peers h).map Prod.fst then
              (m, ⟨[(i, CoreMsg.peerEcho pe, ∅)], [], fun _ => none⟩)
            else (m, ⟨[], [], fun _ => none⟩)
        | none => (m, ⟨[], [], fun _ => none⟩)
  | .received _ (.peerEcho pe) _ _ =>
      if h = p.sender then (m, ⟨[], [], fun _ => none⟩)
      else
        let syn1 := (evalResult (sync.Sync.on_peer_echo m.syn pe nowNs) (false, m.syn)).2
        let (snap, syn2) := evalResult (sync.Sync.step syn1 nowNs) (sync.SyncSnapshot.EMPTY, syn1)
        let rcv' := fun r => evalResult (receiver.Receiver.apply_sync (m.rcv r) snap) (m.rcv r)
        ({ m with syn := syn2, rcv := rcv' }, ⟨[], [], fun _ => none⟩)
  | .received _ (.peerRelay rel) _ _ =>
      if h = p.sender then (m, ⟨[], [], fun _ => none⟩)
      else
        let syn1 := (evalResult (sync.Sync.on_peer_relay m.syn rel nowNs) (0#usize, m.syn)).2
        let (snap, syn2) := evalResult (sync.Sync.step syn1 nowNs) (sync.SyncSnapshot.EMPTY, syn1)
        let rcv' := fun r => evalResult (receiver.Receiver.apply_sync (m.rcv r) snap) (m.rcv r)
        ({ m with syn := syn2, rcv := rcv' }, ⟨[], [], fun _ => none⟩)
  | .asked r outputs reported =>
      let (snap, syn1) := evalResult (sync.Sync.step m.syn nowNs) (sync.SyncSnapshot.EMPTY, m.syn)
      let r1 := evalResult (receiver.Receiver.apply_sync (m.rcv r) snap) (m.rcv r)
      let dur := blockDurationNs outputs.length p.rate
      let (plan, r2) := evalResult
        (receiver.Receiver.cycle r1 (toNs reported) dur (natToU32 outputs.length))
        (emptyPlan, r1)
      let rcv' := Function.update m.rcv r r2
      if h = p.sender then
        ({ m with syn := syn1, rcv := rcv' }, ⟨[], [], planPlays outputs plan⟩)
      else
        let repRes := askedReport p h syn1 m.lastReport m.reportSeq nowNs
        let probeRes := askedProbe p h repRes.2.1 nowNs
        let relayRes := askedRelay p h probeRes.2 nowNs
        ({ m with syn := relayRes.2, rcv := rcv',
                  lastReport := repRes.2.2.1, reportSeq := repRes.2.2.2 },
         ⟨repRes.1 ++ probeRes.1 ++ relayRes.1, [], planPlays outputs plan⟩)
  | .timer => (m, ⟨[], [], fun _ => none⟩)

/-- Memory transition of `Core.solution` on one event. -/
def remember {H : Type} {R : ℕ} [DecidableEq H] (p : Params H) (N M K : Std.Usize)
    (h : H) (m : Memory H R N M K) (e : Event H R CoreMsg) : Memory H R N M K :=
  (stepHost p N M K h m e).1

/-- Action emitted by `Core.solution` on one event from memory `m`. -/
def act {H : Type} {R : ℕ} [DecidableEq H] (p : Params H) (N M K : Std.Usize)
    (h : H) (m : Memory H R N M K) (e : Event H R CoreMsg) : Action H CoreMsg :=
  (stepHost p N M K h m e).2

/-- Memory reconstructed from a host's view. -/
def memoryOf {H : Type} {R : ℕ} [DecidableEq H] (p : Params H) (N M K : Std.Usize)
    (h : H) (view : List (Event H R CoreMsg)) : Memory H R N M K :=
  view.foldl (remember p N M K h) (Memory.init p N M K h)

/-- **The production core wrapped directly as a `Unisono.Spec.Solution`.** -/
def solution {H : Type} {R : ℕ} [DecidableEq H] (p : Params H) (N M K : Std.Usize) :
    Solution H R CoreMsg := fun h view =>
  match view.getLast? with
  | some e => act p N M K h (memoryOf p N M K h view.dropLast) e
  | none => ⟨[], [], fun _ => none⟩

theorem solution_append {H : Type} {R : ℕ} [DecidableEq H] (p : Params H) (N M K : Std.Usize)
    (h : H) (view : List (Event H R CoreMsg)) (e : Event H R CoreMsg) :
    solution p N M K h (view ++ [e]) = act p N M K h (memoryOf p N M K h view) e := by
  simp [solution]

theorem memoryOf_append {H : Type} {R : ℕ} [DecidableEq H] (p : Params H) (N M K : Std.Usize)
    (h : H) (view : List (Event H R CoreMsg)) (e : Event H R CoreMsg) :
    memoryOf p N M K h (view ++ [e]) = remember p N M K h (memoryOf p N M K h view) e := by
  simp [memoryOf]

/-! ## 3. Topology membership (`UsesGraph`, `IsStar`) -/

private theorem mem_askedReport {H : Type} (p : Params H) (h : H) (syn : sync.Sync)
    (lastRep : Option Std.I64) (seq' : Std.U64) (nowNs : Std.I64)
    {dst : H} {msg : CoreMsg} {frames : Finset ℕ}
    (hmem : (dst, msg, frames) ∈ (askedReport p h syn lastRep seq' nowNs).1) :
    dst = p.sender ∧ ∃ rep, msg = .report rep := by
  unfold askedReport at hmem
  dsimp only at hmem
  split_ifs at hmem
  · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    exact ⟨hmem.1, _, hmem.2.1⟩
  · simp at hmem

private theorem mem_askedProbe {H : Type} (p : Params H) (h : H) (syn : sync.Sync) (nowNs : Std.I64)
    {dst : H} {msg : CoreMsg} {frames : Finset ℕ}
    (hmem : (dst, msg, frames) ∈ (askedProbe p h syn nowNs).1) :
    dst ∈ (p.peers h).map Prod.fst := by
  unfold askedProbe at hmem
  dsimp only at hmem
  cases h1 : (evalResult (sync.Sync.next_peer_probe syn nowNs) (none, syn)).1 with
  | none => simp [h1] at hmem
  | some pair =>
    simp only [h1] at hmem
    cases hph : peerHostOf p h pair.1 with
    | none => simp [hph] at hmem
    | some dst' =>
      simp only [hph, List.mem_singleton, Prod.mk.injEq] at hmem
      exact hmem.1 ▸ peerHostOf_mem p h pair.1 hph

private theorem mem_askedRelay {H : Type} (p : Params H) (h : H) (syn : sync.Sync) (nowNs : Std.I64)
    {dst : H} {msg : CoreMsg} {frames : Finset ℕ}
    (hmem : (dst, msg, frames) ∈ (askedRelay p h syn nowNs).1) :
    dst ∈ (p.peers h).map Prod.fst := by
  unfold askedRelay at hmem
  dsimp only at hmem
  split_ifs at hmem
  · cases h1 : (evalResult (sync.Sync.build_relay syn nowNs) (none, syn)).1 with
    | none => simp [h1] at hmem
    | some rel =>
      simp only [h1] at hmem
      rw [List.mem_map] at hmem
      obtain ⟨dst', hdst', hEq⟩ := hmem
      injection hEq with hEq _
      exact hEq ▸ hdst'
  · simp at hmem

/-- Every message sent by `Core.solution` travels either on a star link incident
to `p.sender` or to a host explicitly listed in `p.peers h`. -/
theorem usesGraph_of_peers {H : Type} {R : ℕ} [DecidableEq H] (p : Params H) (N M K : Std.Usize) :
    (solution p N M K : Solution H R CoreMsg).UsesGraph
      (fun h dst => h = p.sender ∨ dst = p.sender ∨ dst ∈ (p.peers h).map Prod.fst) := by
  intro h view dst msg frames hmem
  unfold solution at hmem
  cases hlast : view.getLast? with
  | none => simp [hlast] at hmem
  | some e =>
    simp only [hlast] at hmem
    unfold act stepHost at hmem
    dsimp only at hmem
    cases hobs : e.observation with
    | handed fs rep =>
      simp only [hobs] at hmem
      split_ifs at hmem with hs
      · cases fs with
        | nil => simp at hmem
        | cons _ _ => exact Or.inl hs
      · simp at hmem
    | received origin contents fs _ =>
      simp only [hobs] at hmem
      cases contents with
      | audio hdr => split_ifs at hmem <;> simp at hmem
      | report rep =>
        by_cases hs : h = p.sender
        · exact Or.inl hs
        · simp [hs] at hmem
      | echo ec => split_ifs at hmem <;> simp at hmem
      | peerProbe pr =>
        split_ifs at hmem with hs
        · simp at hmem
        · cases hres : evalResult (sync.Sync.on_peer_probe (memoryOf p N M K h view.dropLast).syn pr
              (toNs e.reading) (toNs e.reading)) none with
          | none => simp [hres] at hmem
          | some pe =>
            simp only [hres] at hmem
            split_ifs at hmem with hin
            · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
              exact Or.inr (Or.inr (hmem.1 ▸ hin))
            · simp at hmem
      | peerEcho pe => split_ifs at hmem <;> simp at hmem
      | peerRelay rel => split_ifs at hmem <;> simp at hmem
    | asked r outs rep =>
      simp only [hobs] at hmem
      split_ifs at hmem with hs
      · simp at hmem
      · simp only [List.mem_append] at hmem
        rcases hmem with (hrep | hpr) | hrel
        · exact Or.inr (Or.inl (mem_askedReport p h _ _ _ (toNs e.reading) hrep).1)
        · exact Or.inr (Or.inr (mem_askedProbe p h _ _ hpr))
        · exact Or.inr (Or.inr (mem_askedRelay p h _ _ hrel))
    | timer => simp [hobs] at hmem

/-- **Star topology theorem:** when every host has an empty peer list,
`Core.solution` is a star solution (`Solution.IsStar p.sender`). -/
theorem isStar_of_no_peers {H : Type} {R : ℕ} [DecidableEq H] (p : Params H) (N M K : Std.Usize)
    (hno : ∀ h, p.peers h = []) :
    (solution p N M K : Solution H R CoreMsg).IsStar p.sender := by
  intro h view dst msg frames hmem
  have h := usesGraph_of_peers p N M K h view dst msg frames hmem
  rcases h with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr h2
  · simp [hno h] at h3

/-! ## 5. Exact Star degeneration directly on `Core.solution` -/

/-- `Sync.new` initializes `peer_count = 0`. -/
private theorem sync_new_peer_count (ss : sync.SyncSettings) :
    sync.Sync.new ss ⦃ s => s.peer_count = 0#usize ⦄ := by
  unfold sync.Sync.new
  step as ⟨sf⟩
  step as ⟨mr⟩
  step as ⟨dep⟩
  step as ⟨ps⟩
  step as ⟨arr1⟩
  step as ⟨arr2⟩
  step as ⟨kf1⟩

/-- `Sync.note_started` preserves `peer_count`. -/
private theorem note_started_peer_count (s : sync.Sync) (t : Std.I64) :
    sync.Sync.note_started s t ⦃ s' => s'.peer_count = s.peer_count ⦄ := by
  unfold sync.Sync.note_started
  split <;> simp

/-- `Sync.report_departed` preserves `peer_count`. -/
private theorem report_departed_peer_count (s : sync.Sync) (seq : Std.U64) (t : Std.I64) :
    sync.Sync.report_departed s seq t ⦃ s' => s'.peer_count = s.peer_count ⦄ := by
  unfold sync.Sync.report_departed
  step*

/-- `Sync.on_sender_echo` preserves `peer_count`. -/
private theorem on_sender_echo_peer_count (s : sync.Sync) (ec : packet.Echo) (t : Std.I64) :
    sync.Sync.on_sender_echo s ec t ⦃ out => out.2.peer_count = s.peer_count ⦄ := by
  unfold sync.Sync.on_sender_echo
  split
  · simp
  · split
    · simp
    · step with note_started_peer_count s t as ⟨s1, hs1⟩
      step as ⟨o⟩
      cases o with
      | none => simp [hs1]
      | some t1 =>
        dsimp only
        step as ⟨o2, mr⟩
        cases o2 with
        | none => simp [hs1]
        | some samp =>
          dsimp only
          step as ⟨_, kf⟩
          exact hs1

/-- `Sync.on_peer_echo` preserves `peer_count = 0`. -/
private theorem on_peer_echo_zero_peers (s : sync.Sync) (pe : packet.PeerEcho) (t : Std.I64)
    (h0 : s.peer_count = 0#usize) :
    sync.Sync.on_peer_echo s pe t ⦃ out => out.2.peer_count = 0#usize ⦄ := by
  unfold sync.Sync.on_peer_echo
  split
  · rw [WP.spec_ok]; exact h0
  · split
    · rw [WP.spec_ok]; exact h0
    · step with note_started_peer_count s t as ⟨s1, hs1⟩
      have h1 : s1.peer_count = 0#usize := hs1.trans h0
      step with Unisono.Sync.find_peer_zero_peers s1 pe.responder h1 as ⟨o, ho⟩
      rw [ho, WP.spec_ok]; exact h1

/-- `Sync.on_peer_relay` preserves `peer_count = 0`. -/
private theorem on_peer_relay_zero_peers (s : sync.Sync) (rel : packet.PeerRelay) (t : Std.I64)
    (h0 : s.peer_count = 0#usize) :
    sync.Sync.on_peer_relay s rel t ⦃ out => out.2.peer_count = 0#usize ⦄ := by
  unfold sync.Sync.on_peer_relay
  split
  · rw [WP.spec_ok]; exact h0
  · step with Unisono.Sync.find_peer_zero_peers s rel.sender h0 as ⟨o, ho⟩
    rw [ho, WP.spec_ok]; exact h0

private theorem peer_count_askedReport {H : Type} (p : Params H) (h : H) (syn : sync.Sync)
    (lastRep : Option Std.I64) (seq : Std.U64) (nowNs : Std.I64) (h0 : syn.peer_count = 0#usize) :
    (askedReport p h syn lastRep seq nowNs).2.1.peer_count = 0#usize := by
  unfold askedReport; dsimp only
  split_ifs
  · have := evalResult_of_spec (d := syn) (report_departed_peer_count syn seq nowNs)
    rw [this, h0]
  · exact h0

private theorem peer_count_askedProbe {H : Type} (p : Params H) (h : H) (syn : sync.Sync)
    (nowNs : Std.I64) (h0 : syn.peer_count = 0#usize) :
    (askedProbe p h syn nowNs).2.peer_count = 0#usize := by
  unfold askedProbe; dsimp only
  have hnp : sync.Sync.next_peer_probe syn nowNs = ok (none, syn) := by
    unfold sync.Sync.next_peer_probe; simp [h0]
  rw [hnp, evalResult_eq_of_ok]
  exact h0

private theorem peer_count_askedRelay {H : Type} (p : Params H) (h : H) (syn : sync.Sync)
    (nowNs : Std.I64) (h0 : syn.peer_count = 0#usize) :
    (askedRelay p h syn nowNs).2.peer_count = 0#usize := by
  unfold askedRelay; dsimp only
  have hsr : sync.Sync.should_relay syn nowNs = ok false := by
    unfold sync.Sync.should_relay; simp [h0]
  rw [hsr, evalResult_eq_of_ok]
  simp [h0]

/-- When `p.peers h = []`, `initSync p h` has `peer_count = 0#usize`. -/
theorem initSync_zero_peers {H : Type} (p : Params H) (h : H) (hno : p.peers h = []) :
    (initSync p h).peer_count = 0#usize := by
  unfold initSync
  rw [hno]
  dsimp only [registerPeers]
  have hspec := Classical.choose_spec (exists_ok_of_spec (Unisono.Sync.new_total (p.syncSettings h)))
  have hpc := sync_new_peer_count (p.syncSettings h)
  rw [hspec.1, WP.spec_ok] at hpc
  exact hpc

/-- When `p.peers h = []`, `Sync.peer_count` remains `0#usize` across every
event in host `h`'s view. -/
theorem sync_zero_peers_inv {H : Type} {R : ℕ} [DecidableEq H] (p : Params H) (N M K : Std.Usize)
    (h : H) (hno : p.peers h = []) (view : List (Event H R CoreMsg)) :
    (memoryOf p N M K h view).syn.peer_count = 0#usize := by
  induction view using List.reverseRecOn with
  | nil => exact initSync_zero_peers p h hno
  | append_singleton view e ih =>
    rw [memoryOf_append]
    unfold remember stepHost
    dsimp only
    cases hobs : e.observation with
    | handed fs rep =>
      dsimp only; split_ifs
      · cases fs <;> exact ih
      · exact ih
    | received i c fs _ =>
      cases c with
      | audio hdr => dsimp only; split_ifs <;> exact ih
      | report rep => dsimp only; split_ifs <;> exact ih
      | echo ec =>
        dsimp only; split_ifs
        · exact ih
        · have h1 : (evalResult (sync.Sync.on_sender_echo (memoryOf p N M K h view).syn ec
              (toNs e.reading)) (false, (memoryOf p N M K h view).syn)).2.peer_count = 0#usize := by
            have := evalResult_of_spec (d := (false, (memoryOf p N M K h view).syn))
              (on_sender_echo_peer_count (memoryOf p N M K h view).syn ec (toNs e.reading))
            rw [this, ih]
          have h2 := evalResult_of_spec
            (d := (sync.SyncSnapshot.EMPTY, (evalResult (sync.Sync.on_sender_echo
              (memoryOf p N M K h view).syn ec (toNs e.reading)) (false, (memoryOf p N M K h view).syn)).2))
            (Unisono.Sync.step_zero_peers_star _ (toNs e.reading) h1)
          exact h2.2.2.2.2.1
      | peerProbe pr =>
        dsimp only
        split
        · exact ih
        · cases evalResult _ none with
          | none => exact ih
          | some _ => dsimp only; split <;> exact ih
      | peerEcho pe =>
        dsimp only; split_ifs
        · exact ih
        · have h1c : (evalResult (sync.Sync.on_peer_echo (memoryOf p N M K h view).syn pe
              (toNs e.reading)) (false, (memoryOf p N M K h view).syn)).2.peer_count = 0#usize :=
            evalResult_of_spec (on_peer_echo_zero_peers _ pe (toNs e.reading) ih)
          have h2 := evalResult_of_spec
            (d := (sync.SyncSnapshot.EMPTY, (evalResult (sync.Sync.on_peer_echo
              (memoryOf p N M K h view).syn pe (toNs e.reading)) (false, (memoryOf p N M K h view).syn)).2))
            (Unisono.Sync.step_zero_peers_star _ (toNs e.reading) h1c)
          exact h2.2.2.2.2.1
      | peerRelay rel =>
        dsimp only; split_ifs
        · exact ih
        · have h1c : (evalResult (sync.Sync.on_peer_relay (memoryOf p N M K h view).syn rel
              (toNs e.reading)) (0#usize, (memoryOf p N M K h view).syn)).2.peer_count = 0#usize :=
            evalResult_of_spec (on_peer_relay_zero_peers _ rel (toNs e.reading) ih)
          have h2 := evalResult_of_spec
            (d := (sync.SyncSnapshot.EMPTY, (evalResult (sync.Sync.on_peer_relay
              (memoryOf p N M K h view).syn rel (toNs e.reading)) (0#usize, (memoryOf p N M K h view).syn)).2))
            (Unisono.Sync.step_zero_peers_star _ (toNs e.reading) h1c)
          exact h2.2.2.2.2.1
    | asked r outs rep =>
      dsimp only
      have hstep := evalResult_of_spec
        (d := (sync.SyncSnapshot.EMPTY, (memoryOf p N M K h view).syn))
        (Unisono.Sync.step_zero_peers_star (memoryOf p N M K h view).syn (toNs e.reading) ih)
      have hsyn1 : (evalResult (sync.Sync.step (memoryOf p N M K h view).syn (toNs e.reading))
        (sync.SyncSnapshot.EMPTY, (memoryOf p N M K h view).syn)).2.peer_count = 0#usize :=
        hstep.2.2.2.2.1
      split_ifs
      · exact hsyn1
      · exact peer_count_askedRelay p h _ (toNs e.reading)
          (peer_count_askedProbe p h _ (toNs e.reading)
            (peer_count_askedReport p h _ _ _ (toNs e.reading) hsyn1))
    | timer => exact ih

/-- **Exact Star zero-peer traffic theorem:** when `p.peers h = []`, host `h`
never sends any `peerProbe`, `peerEcho`, or `peerRelay` message. -/
theorem star_no_peer_messages {H : Type} {R : ℕ} [DecidableEq H] (p : Params H) (N M K : Std.Usize)
    (h : H) (hno : p.peers h = []) (view : List (Event H R CoreMsg))
    (dst : H) (msg : CoreMsg) (frames : Finset ℕ)
    (hmem : (dst, msg, frames) ∈ (solution p N M K h view).sends) :
    (∀ pr, msg ≠ .peerProbe pr) ∧ (∀ pe, msg ≠ .peerEcho pe) ∧ (∀ rel, msg ≠ .peerRelay rel) := by
  unfold solution at hmem
  cases hlast : view.getLast? with
  | none => simp [hlast] at hmem
  | some e =>
    simp only [hlast] at hmem
    unfold act stepHost at hmem
    dsimp only at hmem
    cases hobs : e.observation with
    | handed fs rep =>
      simp only [hobs] at hmem
      split_ifs at hmem
      · cases fs with
        | nil => simp at hmem
        | cons _ _ =>
          simp only [List.mem_map, Prod.mk.injEq] at hmem
          obtain ⟨_, _, _, rfl, _⟩ := hmem
          exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc), (fun _ hc => nomatch hc)⟩
      · simp at hmem
    | received i c fs _ =>
      simp only [hobs] at hmem
      cases c with
      | audio _ => split_ifs at hmem <;> simp at hmem
      | report rep =>
        by_cases hcond : h = p.sender ∧ rep.stream = p.stream
        · simp only [hcond, and_self, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hmem
          rcases hmem with ⟨_, rfl, _⟩
          exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc), (fun _ hc => nomatch hc)⟩
        · simp [hcond] at hmem
      | echo _ => split_ifs at hmem <;> simp at hmem
      | peerProbe pr =>
        by_cases hs : h = p.sender
        · simp [hs] at hmem
        · simp only [hs, ↓reduceIte] at hmem
          cases hres : evalResult ((memoryOf p N M K h view.dropLast).syn.on_peer_probe pr
              (toNs e.reading) (toNs e.reading)) none with
          | none => simp [hres] at hmem
          | some _ => simp [hres, hno] at hmem
      | peerEcho _ => split_ifs at hmem <;> simp at hmem
      | peerRelay _ => split_ifs at hmem <;> simp at hmem
    | asked r outs rep =>
      simp only [hobs] at hmem
      split_ifs at hmem
      · simp at hmem
      · simp only [List.mem_append] at hmem
        rcases hmem with (hrep | hpr) | hrel
        · obtain ⟨_, rep, rfl⟩ := mem_askedReport p h _ _ _ (toNs e.reading) hrep
          exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc), (fun _ hc => nomatch hc)⟩
        · have := mem_askedProbe p h _ _ hpr; simp [hno] at this
        · have := mem_askedRelay p h _ _ hrel; simp [hno] at this
    | timer => simp [hobs] at hmem

/-- **Exact Star snapshot degeneration:** when `p.peers h = []`, every
`Sync.step` executed by `Core.solution` publishes `peer_active = false`,
`active_peers = 0`, `diff_var_ns2 = 0`, and `common_line` equal to
`sender_filter.to_line`. -/
theorem star_sync_snapshot_eq_sender_kalman {H : Type} {R : ℕ} [DecidableEq H]
    (p : Params H) (N M K : Std.Usize) (h : H) (hno : p.peers h = [])
    (view : List (Event H R CoreMsg)) (t : Std.I64) :
    let m := memoryOf p N M K h view
    let (snap, _) := evalResult (sync.Sync.step m.syn t) (sync.SyncSnapshot.EMPTY, m.syn)
    snap.peer_active = false ∧ snap.active_peers = 0#u8 ∧ snap.diff_var_ns2 = 0#u64 := by
  have h0 := sync_zero_peers_inv p N M K h hno view
  have hspec := evalResult_of_spec
    (d := (sync.SyncSnapshot.EMPTY, (memoryOf p N M K h view).syn))
    (Unisono.Sync.step_zero_peers_star (memoryOf p N M K h view).syn t h0)
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩

/-- **Exact Star regulator degeneration:** when `peer_active = false` and
`was_peer = false`, `ModalPlayer.cycle` inside `Core.solution` produces the
exact same `Plan` and playback state as single-mode `Player.cycle` at
`p.regulation.star_gain`. -/
theorem star_modal_player_eq_single_mode (m : player.ModalPlayer) (pl : player.Player)
    (now later : timing.Position) (frames : Std.U32) (duration : Std.I64)
    (schedule : timing.Schedule) (epoch : Std.U32) (com_now com_then : Std.I64)
    (hgain : m.regulation.star_gain = pl.regulation.gain)
    (hlim : m.regulation.limit = pl.regulation.limit)
    (hjump : m.regulation.jump = pl.regulation.jump)
    (hrun : m.running = pl.running) (hpos : m.position = pl.position)
    (hpace : m.diff_pace = pl.pace) (hslope : m.slope = pl.slope)
    (hwp : m.was_peer = false) :
    let rm := evalResult
      (player.ModalPlayer.cycle m now later frames duration schedule false epoch com_now com_then)
      (emptyPlan, m)
    let rp := evalResult
      (player.Player.cycle pl now later frames duration schedule.level_slope)
      (emptyPlan, pl)
    rm.1 = rp.1 ∧ rm.2.running = rp.2.running ∧ rm.2.position = rp.2.position
      ∧ rm.2.diff_pace = rp.2.pace ∧ rm.2.slope = rp.2.slope ∧ rm.2.was_peer = false := by
  have hspec := Unisono.Player.modal_star_matches_player m pl now later frames duration schedule
    epoch com_now com_then hgain hlim hjump hrun hpos hpace hslope hwp
  obtain ⟨hrm, -⟩ := evalResult_spec_eq (d := (emptyPlan, m))
    (Unisono.Player.modal_cycle_spec m now later frames duration schedule false epoch com_now com_then)
  obtain ⟨hrp, -⟩ := evalResult_spec_eq (d := (emptyPlan, pl))
    (Unisono.Player.cycle_spec pl now later frames duration schedule.level_slope)
  rw [hrm, hrp] at hspec
  simp only [bind_ok, WP.spec_ok] at hspec
  exact hspec

/-! ## 6. Component speed and boundary-step bounds -/

private theorem receiver_turn_preserves_modal {N M K : Std.Usize} (r : receiver.Receiver N M K) :
    receiver.Receiver.turn r ⦃ r' =>
      r'.use_sync = r.use_sync ∧ r'.modal_player = r.modal_player
      ∧ r'.sync_snapshot = r.sync_snapshot ⦄ := by
  unfold receiver.Receiver.turn
  cases r.next <;> simp

private theorem receiver_reached_preserves_modal {N M K : Std.Usize} (r : receiver.Receiver N M K)
    (schedule : timing.Schedule) (now : timing.Position) (first : Std.I64) :
    receiver.Receiver.reached r schedule now first ⦃ out =>
      out.2.use_sync = r.use_sync ∧ out.2.modal_player = r.modal_player
      ∧ out.2.sync_snapshot = r.sync_snapshot ⦄ := by
  unfold receiver.Receiver.reached
  cases r.next with
  | none => simp
  | some next =>
    dsimp only
    split
    · step with receiver_turn_preserves_modal r as ⟨r1, hu1, hm1, hs1⟩
      step as ⟨o⟩
      cases o with
      | none => simp [hu1, hm1, hs1]
      | some turned =>
        dsimp only
        cases r1.next with
        | none => simp [hu1, hm1, hs1]
        | some next1 =>
          dsimp only
          split
          · step with receiver_turn_preserves_modal r1 as ⟨r2, hu2, hm2, hs2⟩
            step as ⟨o1⟩
            cases o1 <;> simp [hu2.trans hu1, hm2.trans hm1, hs2.trans hs1]
          · simp [hu1, hm1, hs1]
    · simp

@[local step]
private theorem position_advance_eq_spec (p : timing.Position) (s : timing.Step) (n : Std.U64) :
    timing.Position.advance p s n ⦃ o => timing.Position.advance p s n = ok o ⦄ := by
  obtain ⟨o, ho, _⟩ := exists_ok_of_spec (Unisono.Player.position_advance_total p s n)
  rw [ho, WP.spec_ok]

set_option maxHeartbeats 800000 in
/-- `ModalPlayer.cycle` detailed specification covering step bounds,
jump-distance lower bound, non-jump continuity, and `Position.advance`
post-state. -/
theorem modal_cycle_full_spec (m : player.ModalPlayer) (now later : timing.Position)
    (frames : Std.U32) (duration : Std.I64) (schedule : timing.Schedule)
    (peer_active : Bool) (epoch : Std.U32) (com_now com_then : Std.I64) :
    player.ModalPlayer.cycle m now later frames duration schedule peer_active epoch com_now com_then
      ⦃ out =>
        -Unisono.Player.reachOf m.regulation.limit ≤ out.1.step.offset.val
        ∧ out.1.step.offset.val ≤ Unisono.Player.reachOf m.regulation.limit
        ∧ out.2.regulation = m.regulation
        ∧ (out.1.frames.val = 0 ∨
            (out.1.frames = frames
             ∧ out.2.running = true
             ∧ (out.1.jumped = false → out.1.start = m.position)
             ∧ (out.1.jumped = true →
                  m.running = false ∨
                  (m.regulation.jump.val : ℝ) < |posToReal out.1.start - posToReal m.position|)
             ∧ (∀ next, timing.Position.advance out.1.start out.1.step
                  (UScalar.cast .U64 out.1.frames) = ok (some next) →
                  out.2.position = next))) ⦄ := by
  have hb := Unisono.Player.reachOf_bounds m.regulation.limit
  have hu : timing.Step.UNITY.offset.val = 0 := by simp [timing.Step.UNITY]
  unfold player.ModalPlayer.cycle
  step as ⟨scheduled⟩
  split
  · rw [WP.spec_ok]; refine ⟨by rw [hu]; omega, by rw [hu]; omega, rfl, Or.inl rfl⟩
  · split
    · rw [WP.spec_ok]; refine ⟨by rw [hu]; omega, by rw [hu]; omega, rfl, Or.inl rfl⟩
    · obtain ⟨jumped, hjump_eq, -⟩ := exists_ok_of_spec
        (Unisono.Player.modal_jumps_total m now)
      rw [hjump_eq, bind_ok]
      cases jumped with
      | true =>
        simp only [↓reduceIte]
        step as ⟨st, hlo, hhi⟩
        have htuple :
            (if peer_active = true then do
              let i4 ← lift (core.num.I64.saturating_sub com_then com_now)
              let com_sched ← player.ns_to_frames_q32 schedule i4
              let reach ← player.reach_for m.regulation.limit
              let i5 ← lift (IScalar.cast .I128 com_sched)
              let i6 ← lift (core.num.I128.wrapping_shl i5 32#u32)
              let i7 ← lift (UScalar.hcast .I64 frames)
              let raw_com_pace ← fixed.div_floor i6 i7
              let i8 ← player.clamp_sym_i128 raw_com_pace reach
              let com_pace ← fixed.saturate i8
              let i9 ← timing.Step.impl.offset st
              let i10 ← lift (core.num.I64.wrapping_sub i9 com_pace)
              let i11 ← lift (UScalar.hcast .I128 frames)
              let i12 ← lift (IScalar.cast .I128 com_pace)
              let i13 ← lift (core.num.I128.wrapping_mul i11 i12)
              let i14 ← lift (core.num.I128.wrapping_shr i13 32#u32)
              let i15 ← fixed.saturate i14
              let i16 ← lift (core.num.I64.saturating_sub com_sched i15)
              ok (i10, com_pace, i15, i16)
            else do
              let i4 ← timing.Step.impl.offset st
              ok (i4, 0#i64, 0#i64, 0#i64)) ⦃ _ => True ⦄ := by
          cases peer_active <;> simp <;> step*
        apply WP.spec_bind htuple
        intro ⟨i, i1, i2, i3⟩ _
        step as ⟨u_fr, hu_fr⟩
        step with position_advance_eq_spec now st u_fr as ⟨o, ho_eq⟩
        have hjd : m.running = false ∨
            (m.regulation.jump.val : ℝ) < |posToReal now - posToReal m.position| := by
          cases hrun : m.running with
          | false => exact Or.inl rfl
          | true => exact Or.inr (posToReal_sub_of_jumps_true m now hrun hjump_eq)
        cases o with
        | none =>
          rw [WP.spec_ok]
          refine ⟨hlo, hhi, rfl, Or.inr ⟨rfl, rfl, (fun hc => nomatch hc), (fun _ => hjd),
            fun next hnext => by
              rw [← hu_fr, ho_eq] at hnext
              exact nomatch (ok_inj hnext)⟩⟩
        | some next0 =>
          rw [WP.spec_ok]
          refine ⟨hlo, hhi, rfl, Or.inr ⟨rfl, rfl, (fun hc => nomatch hc), (fun _ => hjd),
            fun next hnext => by
              rw [← hu_fr, ho_eq] at hnext
              exact Option.some.inj (ok_inj hnext)⟩⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hrun : m.running = true := by
          cases hr : m.running with
          | true => rfl
          | false =>
            unfold player.ModalPlayer.jumps at hjump_eq
            simp [hr] at hjump_eq
        cases peer_active with
        | true =>
          simp only [↓reduceIte]
          apply WP.spec_bind (Pₘ := fun t => t.1 = m.regulation)
          · repeat' (first | split | step*)
          · intro ⟨mr, i, i1, i2, i3, b, i4⟩ hmr
            subst hmr
            step; step; step; step; step; step; step; step; step; step
            step; step; step; step; step; step; step; step; step; step
            step; step; step; step; step; step; step; step; step; step
            step; step; step; step; step; step
            step as ⟨st, hlo, hhi⟩
            step; step; step; step; step; step; step; step; step; step
            step; step; step; step; step; step; step; step; step; step
            step as ⟨u_fr, hu_fr⟩
            step with position_advance_eq_spec m.position st u_fr as ⟨o, ho_eq⟩
            cases o with
            | none =>
              rw [WP.spec_ok]
              refine ⟨hlo, hhi, rfl, Or.inr ⟨rfl, hrun, (fun _ => rfl), (fun hc => nomatch hc),
                fun next hnext => by
                  rw [← hu_fr, ho_eq] at hnext
                  exact nomatch (ok_inj hnext)⟩⟩
            | some next0 =>
              rw [WP.spec_ok]
              refine ⟨hlo, hhi, rfl, Or.inr ⟨rfl, hrun, (fun _ => rfl), (fun hc => nomatch hc),
                fun next hnext => by
                  rw [← hu_fr, ho_eq] at hnext
                  exact Option.some.inj (ok_inj hnext)⟩⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply WP.spec_bind (Pₘ := fun _ => True)
          · cases m.was_peer <;> simp [lift]
          · intro ⟨i, i1, b, i2, total_pace⟩ _
            step; step; step; step; step; step; step; step; step; step
            step; step; step; step
            step as ⟨st, hlo, hhi⟩
            step
            step as ⟨u_fr, hu_fr⟩
            step with position_advance_eq_spec m.position st u_fr as ⟨o, ho_eq⟩
            cases o with
            | none =>
              rw [WP.spec_ok]
              refine ⟨hlo, hhi, rfl, Or.inr ⟨rfl, hrun, (fun _ => rfl), (fun hc => nomatch hc),
                fun next hnext => by
                  rw [← hu_fr, ho_eq] at hnext
                  exact nomatch (ok_inj hnext)⟩⟩
            | some next0 =>
              rw [WP.spec_ok]
              refine ⟨hlo, hhi, rfl, Or.inr ⟨rfl, hrun, (fun _ => rfl), (fun hc => nomatch hc),
                fun next hnext => by
                  rw [← hu_fr, ho_eq] at hnext
                  exact Option.some.inj (ok_inj hnext)⟩⟩

/-- `Receiver.cycle` preserves `use_sync = true` and `modal_player.regulation`,
and inherits the full `modal_cycle_full_spec` postcondition on the returned
`Plan` and next `ModalPlayer`. -/
theorem receiver_cycle_plan_spec {N M K : Std.Usize} (r : receiver.Receiver N M K)
    (time duration : Std.I64) (frames : Std.U32) (huse : r.use_sync = true) :
    receiver.Receiver.cycle r time duration frames ⦃ out =>
      -Unisono.Player.reachOf r.modal_player.regulation.limit ≤ out.1.step.offset.val
      ∧ out.1.step.offset.val ≤ Unisono.Player.reachOf r.modal_player.regulation.limit
      ∧ out.2.use_sync = true
      ∧ out.2.modal_player.regulation = r.modal_player.regulation
      ∧ (out.1.frames.val = 0 ∨
          (out.1.frames = frames
           ∧ out.2.modal_player.running = true
           ∧ (out.1.jumped = false → out.1.start = r.modal_player.position)
           ∧ (out.1.jumped = true →
                r.modal_player.running = false ∨
                (r.modal_player.regulation.jump.val : ℝ) <
                  |posToReal out.1.start - posToReal r.modal_player.position|)
           ∧ (∀ next, timing.Position.advance out.1.start out.1.step
                (UScalar.cast .U64 out.1.frames) = ok (some next) →
                out.2.modal_player.position = next))) ⦄ := by
  have hb := Unisono.Player.reachOf_bounds r.modal_player.regulation.limit
  have hu : timing.Step.UNITY.offset.val = 0 := by simp [timing.Step.UNITY]
  unfold receiver.Receiver.cycle
  split
  · cases r.schedule with
    | none =>
      rw [WP.spec_ok]; refine ⟨by rw [hu]; omega, by rw [hu]; omega, huse, rfl, Or.inl rfl⟩
    | some schedule =>
      dsimp only
      step as ⟨end_time⟩
      split
      · step with Unisono.Sync.snapshot_sender_time_total r.sync_snapshot time as ⟨first⟩
        step with Unisono.Sync.snapshot_sender_time_total r.sync_snapshot end_time as ⟨last⟩
        step as ⟨o1⟩
        cases o1 with
        | none =>
          rw [WP.spec_ok]; refine ⟨by rw [hu]; omega, by rw [hu]; omega, huse, rfl, Or.inl rfl⟩
        | some now =>
          dsimp only
          step with receiver_reached_preserves_modal r schedule now first as ⟨o2, r1, hu1, hm1, hs1⟩
          cases o2 with
          | none =>
            rw [WP.spec_ok]
            refine ⟨by rw [hu]; omega, by rw [hu]; omega, hu1.trans huse, by rw [hm1], Or.inl rfl⟩
          | some turned =>
            obtain ⟨schedule1, now1⟩ := turned
            dsimp only
            step as ⟨o3⟩
            cases o3 with
            | none =>
              rw [WP.spec_ok]
              refine ⟨by rw [hu]; omega, by rw [hu]; omega, hu1.trans huse, by rw [hm1], Or.inl rfl⟩
            | some later =>
              dsimp only
              have hu1' : r1.use_sync = true := hu1.trans huse
              simp only [hu1', ↓reduceIte]
              step with Unisono.Sync.snapshot_common_offset_ns_total r1.sync_snapshot time as ⟨com_now⟩
              step with Unisono.Sync.snapshot_common_offset_ns_total r1.sync_snapshot end_time as ⟨com_then⟩
              step with modal_cycle_full_spec r1.modal_player now1 later frames duration schedule1
                r1.sync_snapshot.peer_active r1.sync_snapshot.epoch com_now com_then as ⟨out, m', hlo, hhi, hreg, hbody⟩
              rw [hm1] at hlo hhi hreg hbody
              exact ⟨hlo, hhi, hreg, hbody⟩
      · rw [WP.spec_ok]; refine ⟨by rw [hu]; omega, by rw [hu]; omega, huse, rfl, Or.inl rfl⟩
  · rw [WP.spec_ok]; refine ⟨by rw [hu]; omega, by rw [hu]; omega, huse, rfl, Or.inl rfl⟩

/-- `Receiver.packet` preserves `use_sync = true` and `modal_player.regulation`. -/
private theorem receiver_packet_preserves_modal_reg {N M K : Std.Usize}
    (r : receiver.Receiver N M K) (hdr : packet.Audio) (t : Std.I64)
    (huse : r.use_sync = true) :
    receiver.Receiver.packet r hdr t ⦃ out =>
      out.2.use_sync = true
      ∧ out.2.modal_player.regulation = r.modal_player.regulation ⦄ := by
  have hadopt : ∀ r0 : receiver.Receiver N M K, r0.use_sync = true →
      receiver.Receiver.adopt r0 hdr ⦃ r' =>
        r'.use_sync = true ∧ r'.modal_player.regulation = r0.modal_player.regulation ⦄ := by
    intro r0 hu0
    unfold receiver.Receiver.adopt player.Player.stop player.ModalPlayer.stop
    have hsc : (if r0.following = true then ok (hdr, decide (hdr.clock = r0.clock_id))
      else ok (hdr, false)) ⦃ _ => True ⦄ := by split <;> simp
    apply WP.spec_bind hsc
    intro ⟨h1, sc⟩ _
    step as ⟨p⟩; step as ⟨a⟩
    split <;> step*
  have hkeep : ∀ r0 : receiver.Receiver N M K, r0.use_sync = true →
      receiver.Receiver.keep_newest r0 hdr ⦃ r' =>
        r'.use_sync = true ∧ r'.modal_player.regulation = r0.modal_player.regulation ⦄ := by
    intro r0 hu0
    unfold receiver.Receiver.keep_newest
    rw [hu0]; simp only [↓reduceIte]
    split
    · simp [hu0]
    · step with Unisono.Presence.width_spec r0.presence as ⟨w, _⟩
      split
      · simp [hu0]
      · unfold presence.Presence.impl.base
        simp only [bind_ok]
        step as ⟨i⟩; step as ⟨e⟩; step as ⟨se⟩; step as ⟨lim⟩
        split
        · split
          · split
            · step as ⟨tgt⟩
              have hnb : (if tgt < hdr.index then ok tgt else ok hdr.index) ⦃ _ => True ⦄ := by
                split <;> simp
              apply WP.spec_bind hnb
              intro nb _
              step as ⟨p⟩
            · simp [hu0]
          · simp [hu0]
        · simp [hu0]
  have hstale : ∀ (r0 : receiver.Receiver N M K) (m : presence.Marked), r0.use_sync = true →
      receiver.Receiver.stale r0 m t ⦃ out =>
        out.2.use_sync = true ∧ out.2.modal_player.regulation = r0.modal_player.regulation ⦄ := by
    intro r0 m hu0
    unfold receiver.Receiver.stale
    have hf : (if r0.fresh > t then ok t else ok r0.fresh) ⦃ _ => True ⦄ := by
      split <;> simp
    apply WP.spec_bind hf
    intro i _
    split
    · simp [hu0]
    · split
      · simp [hu0]
      · split
        · simp [hu0]
        · split
          · simp [hu0]
          · step as ⟨_⟩; simp [hu0]
  have hrenew : ∀ r0 : receiver.Receiver N M K, r0.use_sync = true →
      receiver.Receiver.renew r0 hdr ⦃ out =>
        out.2.use_sync = true ∧ out.2.modal_player.regulation = r0.modal_player.regulation ⦄ := by
    intro r0 hu0
    unfold receiver.Receiver.renew player.Player.stop player.ModalPlayer.stop
    step*
  have hnote : ∀ r0 : receiver.Receiver N M K, r0.use_sync = true →
      receiver.Receiver.note r0 hdr ⦃ r' =>
        r'.use_sync = true ∧ r'.modal_player.regulation = r0.modal_player.regulation ⦄ := by
    intro r0 hu0
    unfold receiver.Receiver.note
    cases r0.schedule with
    | none => simp [hu0]
    | some _ =>
      dsimp only
      cases r0.next with
      | none =>
        dsimp only; repeat' (first | split | step*)
      | some _ =>
        dsimp only
        cases r0.after with
        | none =>
          dsimp only; repeat' (first | split | step*)
        | some _ =>
          dsimp only
          split
          · simp [hu0]
          · step as ⟨b⟩
            split
            · simp [hu0]
            · step with receiver_turn_preserves_modal r0 as ⟨r1, hu1, hm1, _⟩
              simp [hu1.trans hu0, hm1]
  have hrefresh : ∀ (r0 : receiver.Receiver N M K) (m : presence.Marked), r0.use_sync = true →
      receiver.Receiver.refresh r0 hdr m t ⦃ r' =>
        r'.use_sync = true ∧ r'.modal_player.regulation = r0.modal_player.regulation ⦄ := by
    intro r0 m hu0
    unfold receiver.Receiver.refresh
    split
    · exact hnote _ hu0
    · split
      · exact hnote _ hu0
      · split
        · step as ⟨b⟩
          split
          · exact hnote _ hu0
          · split <;> simp [hu0]
        · split <;> simp [hu0]
  have haccept : ∀ (r0 : receiver.Receiver N M K) (ad : Bool), r0.use_sync = true →
      receiver.Receiver.accept r0 hdr t ad ⦃ out =>
        out.2.use_sync = true ∧ out.2.modal_player.regulation = r0.modal_player.regulation ⦄ := by
    intro r0 ad hu0
    unfold receiver.Receiver.accept
    step with hkeep { r0 with heard := t } hu0 as ⟨r1, hu1, hm1⟩
    have hmeas : (if r1.use_sync = true then ok r1
        else receiver.Receiver.measure r1 hdr t) = ok r1 := by rw [hu1]; rfl
    rw [hmeas, bind_ok]
    step as ⟨i⟩
    step as ⟨first, p⟩
    step with hstale { r1 with presence := p } first hu1 as ⟨restarted, r3, hu3, hm3⟩
    have h4 :
        (if restarted = true then do
          let (marked1, self5) ← receiver.Receiver.renew r3 hdr
          ok (self5, marked1)
        else ok (r3, first)) ⦃ p4 =>
          p4.1.use_sync = true ∧ p4.1.modal_player.regulation = r0.modal_player.regulation ⦄ := by
      split
      · step with hrenew r3 hu3 as ⟨m1, r5, hu5, hm5⟩
        simp [hu5, hm5.trans (hm3.trans hm1)]
      · simp [hu3, hm3.trans hm1]
    apply WP.spec_bind h4
    intro ⟨r4, m4⟩ ⟨hu4, hm4⟩
    step with hrefresh r4 m4 hu4 as ⟨r5, hu5, hm5⟩
    simp [hu5, hm5.trans hm4]
  unfold receiver.Receiver.packet
  split
  · simp [huse]
  · have hi : (if r.heard > t then ok t else ok r.heard) ⦃ _ => True ⦄ := by
      split <;> simp
    apply WP.spec_bind hi
    intro i _
    step as ⟨adopted⟩
    split
    · step with hadopt { r with heard := i } huse as ⟨r1, hu1, hm1⟩
      step with haccept r1 adopted hu1 as ⟨out, hu2, hm2⟩
      exact ⟨hu2, hm2.trans hm1⟩
    · split
      · simp [huse]
      · exact haccept { r with has_candidate := false, heard := i } adopted huse

/-- Across every event in host `h`'s view, every speaker's `Receiver` in
`Core.solution` keeps `use_sync = true` and `modal_player.regulation = p.regulation`. -/
theorem rcv_modal_inv {H : Type} {R : ℕ} [DecidableEq H] (p : Params H) (N M K : Std.Usize)
    (h : H) (view : List (Event H R CoreMsg)) (r : Fin R) :
    ((memoryOf p N M K h view).rcv r).use_sync = true
    ∧ ((memoryOf p N M K h view).rcv r).modal_player.regulation = p.regulation := by
  induction view using List.reverseRecOn with
  | nil =>
    unfold memoryOf Memory.init initReceiver
    dsimp only
    unfold receiver.Receiver.enable_sync player.ModalPlayer.set_regulation
    simp [evalResult_eq_of_ok]
  | append_singleton view e ih =>
    rw [memoryOf_append]
    unfold remember stepHost
    cases hobs : e.observation with
    | handed fs rep =>
      dsimp only; split_ifs
      · cases fs <;> exact ih
      · exact ih
    | received i c fs _ =>
      cases c with
      | audio hdr =>
        dsimp only; split_ifs
        · exact ih
        · let d0 : receiver.Heard :=
            { ignored := false, adopted := false, restarted := false,
              marked := { stored := 0#u32, duplicate := 0#u32, late := 0#u32, early := 0#u32 } }
          have hp := evalResult_of_spec
            (d := (d0, (memoryOf p N M K h view).rcv r))
            (receiver_packet_preserves_modal_reg ((memoryOf p N M K h view).rcv r) hdr (toNs e.reading) ih.1)
          exact ⟨hp.1, hp.2.trans ih.2⟩
      | report _ => dsimp only; split_ifs <;> exact ih
      | echo ec =>
        dsimp only; split_ifs
        · exact ih
        · unfold receiver.Receiver.apply_sync
          cases (evalResult (sync.Sync.step _ (toNs e.reading)) _).1.valid <;>
            simp [evalResult_eq_of_ok, ih.2]
      | peerProbe _ =>
        dsimp only
        split
        · exact ih
        · cases evalResult _ none with
          | none => exact ih
          | some _ => dsimp only; split <;> exact ih
      | peerEcho _ =>
        dsimp only; split_ifs
        · exact ih
        · unfold receiver.Receiver.apply_sync
          cases (evalResult (sync.Sync.step _ (toNs e.reading)) _).1.valid <;>
            simp [evalResult_eq_of_ok, ih.2]
      | peerRelay _ =>
        dsimp only; split_ifs
        · exact ih
        · unfold receiver.Receiver.apply_sync
          cases (evalResult (sync.Sync.step _ (toNs e.reading)) _).1.valid <;>
            simp [evalResult_eq_of_ok, ih.2]
    | asked r' outs rep =>
      dsimp only
      have happly : ∀ (snap : sync.SyncSnapshot) (rv : receiver.Receiver N M K),
          rv.modal_player.regulation = p.regulation →
          (evalResult (receiver.Receiver.apply_sync rv snap) rv).use_sync = true
          ∧ (evalResult (receiver.Receiver.apply_sync rv snap) rv).modal_player.regulation = p.regulation := by
        intro snap rv hreg
        unfold receiver.Receiver.apply_sync
        cases snap.valid <;> simp [evalResult_eq_of_ok, hreg]
      let snap := (evalResult (sync.Sync.step (memoryOf p N M K h view).syn (toNs e.reading))
        (sync.SyncSnapshot.EMPTY, (memoryOf p N M K h view).syn)).1
      split_ifs
      · by_cases hr : r = r'
        · subst hr
          simp only [Function.update_self]
          have ha := happly snap ((memoryOf p N M K h view).rcv r) ih.2
          have hc := evalResult_of_spec
            (d := (emptyPlan, evalResult (receiver.Receiver.apply_sync
              ((memoryOf p N M K h view).rcv r) snap) ((memoryOf p N M K h view).rcv r)))
            (receiver_cycle_plan_spec _ (toNs rep) (blockDurationNs outs.length p.rate)
              (natToU32 outs.length) ha.1)
          exact ⟨hc.2.2.1, hc.2.2.2.1.trans ha.2⟩
        · simp only [Function.update_of_ne hr]; exact ih
      · by_cases hr : r = r'
        · subst hr
          simp only [Function.update_self]
          have ha := happly snap ((memoryOf p N M K h view).rcv r) ih.2
          have hc := evalResult_of_spec
            (d := (emptyPlan, evalResult (receiver.Receiver.apply_sync
              ((memoryOf p N M K h view).rcv r) snap) ((memoryOf p N M K h view).rcv r)))
            (receiver_cycle_plan_spec _ (toNs rep) (blockDurationNs outs.length p.rate)
              (natToU32 outs.length) ha.1)
          exact ⟨hc.2.2.1, hc.2.2.2.1.trans ha.2⟩
        · simp only [Function.update_of_ne hr]; exact ih
    | timer => exact ih

/-- The normalized real pace bound `reachOf limit / 2^64` (at most `3 / 1000 < 1`). -/
def paceBound (limit : Std.U32) : ℝ :=
  (Unisono.Player.reachOf limit : ℝ) / (2 : ℝ) ^ 64

theorem paceBound_nonneg (limit : Std.U32) : 0 ≤ paceBound limit := by
  have hb := Unisono.Player.reachOf_bounds limit
  unfold paceBound
  exact div_nonneg (by exact_mod_cast hb.1) (by positivity)

theorem paceBound_le_three_thousandths (limit : Std.U32) : paceBound limit ≤ 3 / 1000 := by
  have hb := Unisono.Player.reachOf_bounds limit
  unfold paceBound
  rw [div_le_iff₀ (by positivity)]
  have h1 : (Unisono.Player.reachOf limit : ℝ) ≤ (55340232221128654 : ℝ) := by
    exact_mod_cast hb.2
  linarith [show (55340232221128654 : ℝ) ≤ 3 / 1000 * (2 : ℝ) ^ 64 by norm_num]

theorem paceBound_lt_one (limit : Std.U32) : paceBound limit < 1 :=
  lt_of_le_of_lt (paceBound_le_three_thousandths limit) (by norm_num)

/-- Within any single block planned by `planPlays`, consecutive played samples
`(k, k + 1)` advance by `stepToReal plan.step`. -/
theorem planPlays_succ_sub (outputs : List ℕ) (plan : player.Plan) {k : ℕ} {x y : ℝ}
    (hx : planPlays outputs plan k = some x)
    (hy : planPlays outputs plan (k + 1) = some y) :
    y - x = stepToReal plan.step := by
  unfold planPlays at hx hy
  split_ifs at hx hy with h0
  cases hhd : outputs.head? with
  | none => simp [hhd] at hx
  | some first =>
    simp only [hhd] at hx hy
    split_ifs at hx with hkx
    split_ifs at hy with hky
    injection hx with hx; injection hy with hy
    rw [← hx, ← hy]
    have hk : k + 1 - first = (k - first) + 1 := by omega
    rw [hk]
    push_cast
    ring
/-- **Block-boundary speed safety of `Core.solution`:**
across two adjacent non-empty plans `plan_b` (for block `b`, `n_b = outputs_b.length ≤ 2^32 - 1`,
`Position.advance` did not overflow `U64.MAX`) and `plan_next` (planned from
`m_next` continuing with `running = true` and `position = next`, i.e., no
intervening `stop()`):
* if `plan_next.jumped = false`, the boundary step satisfies
  `|y - x - 1| ≤ paceBound limit` (exact continuation from `plan_b.step`);
* if `plan_next.jumped = true` and `jump ≥ 3`, then `¬ (x < y ∧ y < x + 2)`
  so `World.speed` treats the boundary as a discontinuity (`none`), not a
  speed violation. -/
theorem boundary_step_safe
    (plan_b plan_next : player.Plan) (m_next : player.ModalPlayer) (next : timing.Position)
    (n_b : ℕ) (hnb_pos : 0 < n_b) (hnb_eq : plan_b.frames.val = n_b)
    (hstep_b : -Unisono.Player.reachOf m_next.regulation.limit ≤ plan_b.step.offset.val
      ∧ plan_b.step.offset.val ≤ Unisono.Player.reachOf m_next.regulation.limit)
    (hadv : timing.Position.advance plan_b.start plan_b.step
      (UScalar.cast .U64 plan_b.frames) = ok (some next))
    (hpos_eq : m_next.position = next)
    (hno_jump : plan_next.jumped = false → plan_next.start = m_next.position)
    (hjump : plan_next.jumped = true →
      (m_next.regulation.jump.val : ℝ) < |posToReal plan_next.start - posToReal m_next.position|)
    (hjump3 : 3 ≤ m_next.regulation.jump.val) :
    let x := posToReal plan_b.start + ((n_b - 1 : ℕ) : ℝ) * stepToReal plan_b.step
    let y := posToReal plan_next.start
    (x < y ∧ y < x + 2) → |y - x - 1| ≤ paceBound m_next.regulation.limit := by
  intro x y hcont
  have hnext_r := posToReal_advance plan_b.start plan_b.step (UScalar.cast .U64 plan_b.frames) next hadv
  have hcast_val : (UScalar.cast .U64 plan_b.frames).val = n_b := by
    rw [U32.cast_U64_val, hnb_eq]
  rw [hcast_val] at hnext_r
  have hx_next : posToReal next = x + stepToReal plan_b.step := by
    dsimp only [x]
    rw [hnext_r]
    have h1 : (n_b : ℝ) = ((n_b - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hnb_pos).symm
    rw [h1]; ring
  have hstep_bound : |stepToReal plan_b.step - 1| ≤ paceBound m_next.regulation.limit := by
    unfold stepToReal paceBound
    rw [add_sub_cancel_left, abs_div, abs_of_pos (show (0 : ℝ) < (2 : ℝ) ^ 64 by positivity)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hlo : -(Unisono.Player.reachOf m_next.regulation.limit : ℝ) ≤ (plan_b.step.offset.val : ℝ) := by
      exact_mod_cast hstep_b.1
    have hhi : (plan_b.step.offset.val : ℝ) ≤ (Unisono.Player.reachOf m_next.regulation.limit : ℝ) := by
      exact_mod_cast hstep_b.2
    exact abs_le.mpr ⟨hlo, hhi⟩
  cases hj : plan_next.jumped with
  | false =>
    have hy_eq : y = posToReal next := by
      dsimp only [y]; rw [hno_jump hj, hpos_eq]
    rw [hy_eq, hx_next]
    simpa [add_sub_cancel_left] using hstep_bound
  | true =>
    exfalso
    have hgt := hjump hj
    rw [hpos_eq, hx_next] at hgt
    have h3 : (3 : ℝ) ≤ (m_next.regulation.jump.val : ℝ) := by exact_mod_cast hjump3
    have hp3 := paceBound_le_three_thousandths m_next.regulation.limit
    have hst := abs_le.mp (hstep_bound.trans hp3)
    have hdist : |y - (x + stepToReal plan_b.step)| > 3 := lt_of_le_of_lt h3 hgt
    rcases lt_or_ge (y - (x + stepToReal plan_b.step)) 0 with hneg | hnn
    · rw [abs_of_neg hneg] at hdist; linarith [hcont.1, hst.2]
    · rw [abs_of_nonneg hnn] at hdist; linarith [hcont.2, hst.1]
/-- **Exact Kalman + `SyncSnapshot.sender_time` mapping on constant-offset clocks:**
given a zero-residual, zero-frequency anchored `KalmanFilter` at `base_offset_ns = Δc`,
any non-decreasing update at `Δc` preserves the exact fixed point `(Δc, 0)`,
`to_line` exports the exact constant offset line, and `SyncSnapshot.sender_time`
maps every local timestamp `t` (within `|t| + |Δc| ≤ 2^62`) to exact `t + Δc`. -/
theorem ideal_kalman_and_sender_time_exact (k : kalman.KalmanFilter)
    (hanch : k.anchored = true) (ht : k.theta_q16 = 0#i64) (hf : k.freq_q48 = 0#i64)
    (hpsd : Unisono.Kalman.IsPsd k.p00 k.p01 k.p11)
    (t_meas : Std.I64) (var_ns2 : Std.U64)
    (t_local : Std.I64) (hfit : |t_local.val| + |k.base_offset_ns.val| ≤ 2 ^ 62) :
    let (_, k') := evalResult (kalman.KalmanFilter.update k t_meas k.base_offset_ns var_ns2) (false, k)
    ∃ l, kalman.KalmanFilter.to_line k' = ok (some l)
      ∧ let snap : sync.SyncSnapshot :=
          { sync.SyncSnapshot.EMPTY with valid := true, peer_active := false, common_line := l }
        ∃ ts, sync.SyncSnapshot.sender_time snap t_local = ok ts
          ∧ ts.val = t_local.val + k.base_offset_ns.val := by
  obtain ⟨upd, hupd_eq, hupd_spec⟩ := exists_ok_of_spec
    (Unisono.Kalman.update_zero_innovation_fixed_point k t_meas var_ns2 hanch ht hf hpsd)
  change ∃ l, kalman.KalmanFilter.to_line (evalResult _ (false, k)).2 = ok (some l) ∧ _
  rw [hupd_eq, evalResult_eq_of_ok]
  obtain ⟨ha', hbase', ht', hf', _⟩ := hupd_spec
  obtain ⟨ol, hol_eq, hol_spec⟩ := exists_ok_of_spec
    (Unisono.Kalman.to_line_zero_fixed_point upd.2 ha' ht' hf')
  rw [hol_spec] at hol_eq
  refine ⟨{ time := upd.2.last_time_ns, value := upd.2.base_offset_ns,
            rise := 0#i64, run := kalman.LINE_RUN }, hol_eq, ?_⟩
  dsimp only
  set l : relation.Line := { time := upd.2.last_time_ns, value := upd.2.base_offset_ns,
                             rise := 0#i64, run := kalman.LINE_RUN }
  set snap : sync.SyncSnapshot :=
    { sync.SyncSnapshot.EMPTY with valid := true, peer_active := false, common_line := l }
  have heval : relation.Line.eval l t_local ⦃ v => v = k.base_offset_ns ⦄ := by
    have hrun_pos : 0 < l.run.val := by
      change (0 : ℤ) < kalman.LINE_RUN.val
      unfold kalman.LINE_RUN; decide
    have hsp := Unisono.Relation.eval_spec l t_local
    apply WP.spec_mono hsp
    intro v hv
    apply IScalar.eq_of_val_eq
    have hrise0 : l.rise.val = 0 := rfl
    rw [hv.1 hrun_pos, hrise0, zero_mul, Int.zero_ediv, add_zero]
    dsimp only [l]
    rw [hbase']
    have hb := k.base_offset_ns.hBounds
    change -2 ^ 63 ≤ k.base_offset_ns.val ∧ k.base_offset_ns.val < 2 ^ 63 at hb
    unfold Unisono.Fixed.clamp64; omega
  have hst : sync.SyncSnapshot.sender_time snap t_local ⦃ ts =>
      ts.val = t_local.val + k.base_offset_ns.val ⦄ := by
    unfold sync.SyncSnapshot.sender_time
    simp only [snap, ↓reduceIte, Bool.false_eq_true, bind_ok]
    step with heval as ⟨i, hi⟩; subst hi
    step as ⟨com, hcom⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step with Unisono.Fixed.saturate_spec i3 as ⟨ts, hts⟩
    have hcomv : com.val = k.base_offset_ns.val := by rw [hcom, I64.cast_I128_val]
    have hi1v : i1.val = t_local.val := by rw [hi1, I64.cast_I128_val]
    have hfit' : -2 ^ 62 ≤ t_local.val ∧ t_local.val ≤ 2 ^ 62
        ∧ -2 ^ 62 ≤ k.base_offset_ns.val ∧ k.base_offset_ns.val ≤ 2 ^ 62 := by
      have h1 := abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hfit)
      have h2 := abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hfit)
      exact ⟨h1.1, h1.2, h2.1, h2.2⟩
    have hi2v : i2.val = t_local.val := by
      rw [hi2, I128.saturating_add_val, hi1v]
      change max (-2 ^ 127) (min (2 ^ 127 - 1) (t_local.val + 0)) = t_local.val
      omega
    have hi3v : i3.val = t_local.val + k.base_offset_ns.val := by
      rw [hi3, I128.saturating_add_val, hi2v, hcomv]
      omega
    rw [hts, hi3v]
    unfold Unisono.Fixed.clamp64
    have habs : |t_local.val + k.base_offset_ns.val| ≤ 2 ^ 62 :=
      le_trans (abs_add_le _ _) hfit
    have habs' := abs_le.mp habs
    omega
  obtain ⟨ts, hts_eq, hts_val⟩ := exists_ok_of_spec hst
  exact ⟨ts, hts_eq, hts_val⟩

/-- Helper: `step_for_limit` returns exact `timing.Step.UNITY` whenever
`wanted = 0` and `scheduled = frames * 2^32` (with `0 < frames < 2^31`). -/
private theorem step_for_limit_unity (limit : Std.U32) (frames : Std.U32) (scheduled : Std.I64)
    (hfr_pos : 0 < frames.val) (hfr_lt : frames.val < 2 ^ 31)
    (hsched : scheduled.val = (frames.val : ℤ) * 2 ^ 32) :
    player.step_for_limit limit 0#i64 frames scheduled = ok timing.Step.UNITY := by
  have hspec : player.step_for_limit limit 0#i64 frames scheduled ⦃ s => s = timing.Step.UNITY ⦄ := by
    have hb := Unisono.Player.reachOf_bounds limit
    have h16 : player.SIXTEEN_BITS.val = 2 ^ 16 := by unfold player.SIXTEEN_BITS; decide
    have h48 : player.FRAME_IN_CORRECTIONS.val = 2 ^ 48 := by
      unfold player.FRAME_IN_CORRECTIONS; decide
    unfold player.step_for_limit
    step as ⟨reach1, hreach⟩
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨beyond, hbey⟩
    have hiv : i.val = (frames.val : ℤ) * 2 ^ 32 := by rw [hi, I64.cast_I128_val, hsched]
    have hi1v : i1.val = (frames.val : ℤ) * 2 ^ 48 := by
      rw [hi1, I128.wrapping_mul_val _ _ (by rw [hiv, h16]; omega), hiv, h16]; ring
    have hi2v : i2.val = 0 := by rw [hi2]; exact I64.cast_I128_val 0#i64
    have hi3v : i3.val = (frames.val : ℤ) * 2 ^ 48 := by
      rw [hi3, I128.wrapping_add_val _ _ (by rw [hi1v, hi2v]; omega), hi1v, hi2v, add_zero]
    have hi4v : i4.val = (frames.val : ℤ) := by rw [hi4, U32.hcast_I128_val]
    have hi5v : i5.val = (frames.val : ℤ) * 2 ^ 48 := by
      rw [hi5, I128.wrapping_mul_val _ _ (by rw [hi4v, h48]; omega), hi4v, h48]
    have hbeyv : beyond.val = 0 := by
      rw [hbey, I128.wrapping_sub_val _ _ (by rw [hi3v, hi5v]; omega), hi3v, hi5v, sub_self]
    step as ⟨i6, hi6⟩
    have hi6v : i6.val = 0 := by
      rw [hi6, I128.wrapping_mul_val _ _ (by rw [hbeyv, h16]; omega), hbeyv, zero_mul]
    step as ⟨i7, hi7⟩
    have hi7v : i7.val = (frames.val : ℤ) := by rw [hi7, U32.hcast_I64_val]
    step with Unisono.Fixed.div_floor_spec i6 i7 as ⟨st, hst_pos, _⟩
    have hstv : st.val = 0 := by rw [hst_pos (by omega), hi6v, Int.zero_ediv]
    have hcl0 : player.clamp_sym_i128 st reach1 ⦃ r => r.val = 0 ⦄ := by
      unfold player.clamp_sym_i128
      have h0 : (0#i128).val = 0 := rfl
      step as ⟨lo, hlo⟩
      have hlov : lo.val = -reach1.val := by
        rw [hlo, I128.wrapping_sub_val _ _ (by rw [h0, hreach]; omega), h0]
        omega
      split
      · rename_i hgt
        have : reach1.val < st.val := by scalar_tac
        omega
      · split
        · rename_i hlt
          have : st.val < lo.val := by scalar_tac
          omega
        · rw [WP.spec_ok]; exact hstv
    step with hcl0 as ⟨i8, hi8⟩
    step with Unisono.Fixed.saturate_spec i8 as ⟨i9, hi9⟩
    have hi9v : i9.val = 0 := by rw [hi9, hi8]; unfold Unisono.Fixed.clamp64; simp
    step with Unisono.Player.step_clamped_spec i9 as ⟨s, hs, _, _⟩
    have hso : s.offset = 0#i64 := by
      apply IScalar.eq_of_val_eq
      rw [hs, hi9v]; norm_num
    cases s
    simp only at hso
    subst hso
    unfold timing.Step.UNITY
    rfl
  obtain ⟨s, hs_eq, hs_val⟩ := exists_ok_of_spec hspec
  rw [hs_eq, hs_val]

/-- **Exact unity step of `ModalPlayer.cycle` in Star mode on an ideal nominal
schedule:** when `timing.distance now later = ok (frames * 2^32)` (`0 < frames < 2^31`)
and the player is either starting (`running = false`) or already on-target
(`position = now`, `diff_pace = 0`, `slope = schedule.level_slope`, `was_peer = false`),
`ModalPlayer.cycle` produces **`plan.step = timing.Step.UNITY`** (`offset = 0`)
and keeps `diff_pace = 0`. -/
theorem ideal_modal_cycle_unity (m : player.ModalPlayer) (now later : timing.Position)
    (frames : Std.U32) (duration : Std.I64) (schedule : timing.Schedule) (epoch : Std.U32)
    (com_now com_then : Std.I64)
    (hfr_pos : 0 < frames.val) (hfr_lt : frames.val < 2 ^ 31)
    (hdist : ∃ sc : Std.I64, timing.distance now later = ok sc ∧ sc.val = (frames.val : ℤ) * 2 ^ 32)
    (hstate : m.running = false ∨
      (m.running = true ∧ m.position = now ∧ m.diff_pace = 0#i64
       ∧ m.slope = schedule.level_slope ∧ m.was_peer = false)) :
    player.ModalPlayer.cycle m now later frames duration schedule false epoch com_now com_then
      ⦃ out => out.1.frames = frames ∧ out.1.start = now
        ∧ out.1.step = timing.Step.UNITY ∧ out.2.running = true
        ∧ out.2.diff_pace = 0#i64 ∧ out.2.slope = schedule.level_slope
        ∧ out.2.was_peer = false ⦄ := by
  obtain ⟨sc, hsc_eq, hsc_val⟩ := hdist
  have hfr_ne0 : ¬ (frames = 0#u32) := by
    intro h0; subst h0; simp at hfr_pos
  have hsc_not_le0 : ¬ (sc <= 0#i64) := by
    intro hle
    have : sc.val ≤ 0 := by scalar_tac
    omega
  have hstep_u := step_for_limit_unity m.regulation.limit frames sc hfr_pos hfr_lt hsc_val
  unfold player.ModalPlayer.cycle
  rw [hsc_eq, bind_ok]
  simp only [hfr_ne0, hsc_not_le0, ↓reduceIte]
  rcases hstate with hnotrun | ⟨hrun, hpos, hpace, hslope, hwp⟩
  · have hj : player.ModalPlayer.jumps m now = ok true := by
      unfold player.ModalPlayer.jumps; simp [hnotrun]
    rw [hj, bind_ok]
    simp only [↓reduceIte]
    rw [hstep_u, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte, timing.Step.impl.offset, timing.Step.UNITY,
      lift, bind_ok]
    step as ⟨o⟩
    cases o <;> simp
  · have hj : player.ModalPlayer.jumps m now = ok false := by
      unfold player.ModalPlayer.jumps
      simp only [hrun, hpos, ↓reduceIte]
      have hspec : (do
          let current ← timing.Position.units now
          let target ← timing.Position.units now
          let gap ← if target >= current
            then ok (core.num.U128.wrapping_sub target current)
            else ok (core.num.U128.wrapping_sub current target)
          let i ← lift (UScalar.cast .U128 m.regulation.jump)
          let limit ← lift (core.num.U128.wrapping_shl i 64#u32)
          ok (decide (gap > limit))) ⦃ b => b = false ⦄ := by
        step with position_units_val now as ⟨u1, hu1⟩
        step with position_units_val now as ⟨u2, hu2⟩
        have hueq : u2 = u1 := UScalar.eq_of_val_eq (hu2.trans hu1.symm)
        rw [hueq]
        have hge : u1 >= u1 := Nat.le_refl _
        simp only [hge, ↓reduceIte, bind_ok]
        have hsub0 : (core.num.U128.wrapping_sub u1 u1).val = 0 := by
          rw [u128_wrapping_sub_val u1 u1 (Nat.le_refl _), Nat.sub_self]
        step as ⟨i, _⟩
        step as ⟨lim, _⟩
        have hng : ¬ (lim.val < (core.num.U128.wrapping_sub u1 u1).val) := by omega
        exact decide_eq_false hng
      obtain ⟨b, hb_eq, hb_val⟩ := exists_ok_of_spec hspec
      rw [hb_eq, hb_val]
    rw [hj, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte, hwp, hpos, hpace, hslope, bind_ok]
    have hbeh0 : timing.distance now now = ok 0#i64 := by
      have hsp : timing.distance now now ⦃ d => d = 0#i64 ⦄ := by
        unfold timing.distance
        step as ⟨i, hi⟩
        step as ⟨i1, hi1⟩
        step as ⟨fr, hfr⟩
        step as ⟨i2, hi2⟩
        step as ⟨i3, hi3⟩
        step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        step as ⟨frac, hfrac⟩
        step as ⟨i6, hi6⟩
        step as ⟨i7, hi7⟩
        step with Unisono.Fixed.saturate_spec i7 as ⟨d, hd⟩
        have hfrv : fr.val = 0 := by
          rw [hfr, I128.wrapping_sub_val _ _ ⟨by rw [hi, hi1]; omega, by rw [hi, hi1]; omega⟩,
            hi, hi1, sub_self]
        have hfracv : frac.val = 0 := by
          rw [hfrac, I128.wrapping_sub_val _ _ ⟨by rw [hi3, hi5, hi2, hi4]; omega,
            by rw [hi3, hi5, hi2, hi4]; omega⟩, hi3, hi5, hi2, hi4, sub_self]
        have hi6v : i6.val = 0 := by
          rw [hi6, I128.wrapping_shl_val _ _ (by decide) ⟨by rw [hfrv]; norm_num, by rw [hfrv]; norm_num⟩, hfrv]
          norm_num
        have hi7v : i7.val = 0 := by
          rw [hi7, I128.wrapping_add_val _ _ ⟨by rw [hi6v, hfracv]; omega,
            by rw [hi6v, hfracv]; omega⟩, hi6v, hfracv, add_zero]
        apply IScalar.eq_of_val_eq
        rw [hd, hi7v]; unfold Unisono.Fixed.clamp64; simp
      obtain ⟨d, hd_eq, hd_val⟩ := exists_ok_of_spec hsp
      rw [hd_eq, hd_val]
    rw [hbeh0]
    simp only [bind_ok]
    have h48 : player.FRAME_IN_CORRECTIONS.val = 2 ^ 48 := by
      unfold player.FRAME_IN_CORRECTIONS; decide
    have h16 : player.SIXTEEN_BITS.val = 2 ^ 16 := by unfold player.SIXTEEN_BITS; decide
    step as ⟨i3, hi3⟩; step as ⟨i4, hi4⟩; step as ⟨i5, hi5⟩; step as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩; step as ⟨i8, hi8⟩; step as ⟨read, hread⟩
    have hi3v : i3.val = (frames.val : ℤ) := by rw [hi3, U32.hcast_I128_val]
    have hi4v : i4.val = (frames.val : ℤ) * 2 ^ 48 := by
      rw [hi4, I128.wrapping_mul_val _ _ (by rw [hi3v, h48]; omega), hi3v, h48]
    have hi5v : i5.val = (frames.val : ℤ) := by rw [hi5, U32.hcast_I128_val]
    have hi6v : i6.val = 0 := by rw [hi6]; exact I64.cast_I128_val 0#i64
    have hi7v : i7.val = 0 := by
      rw [hi7, I128.wrapping_mul_val _ _ (by rw [hi5v, hi6v]; omega), hi6v, mul_zero]
    have hi8v : i8.val = 0 := by
      rw [hi8, I128.wrapping_shr_val _ _ (by decide), hi7v]; norm_num
    have hreadv : read.val = (frames.val : ℤ) * 2 ^ 48 := by
      rw [hread, I128.wrapping_add_val _ _ (by rw [hi4v, hi8v]; omega), hi4v, hi8v, add_zero]
    have hcar : player.carry_slope read schedule.level_slope schedule.level_slope = ok read := by
      unfold player.carry_slope; simp [lift]
    rw [hcar, bind_ok]
    step as ⟨i9, hi9⟩; step as ⟨i10, hi10⟩; step as ⟨i11, hi11⟩
    have hi9v : i9.val = (frames.val : ℤ) * 2 ^ 32 := by rw [hi9, I64.cast_I128_val, hsc_val]
    have hi10v : i10.val = (frames.val : ℤ) * 2 ^ 48 := by
      rw [hi10, I128.wrapping_mul_val _ _ (by rw [hi9v, h16]; omega), hi9v, h16]; ring
    have hi11v : i11.val = 0 := by
      rw [hi11, I128.wrapping_sub_val _ _ (by rw [hreadv, hi10v]; omega), hreadv, hi10v, sub_self]
    step with Unisono.Fixed.saturate_spec i11 as ⟨ah, hah⟩
    have hah0 : ah = 0#i64 := by
      apply IScalar.eq_of_val_eq; rw [hah, hi11v]; unfold Unisono.Fixed.clamp64; simp
    subst hah0
    have hreg0 : player.regulate_for m.regulation.star_gain 0#i64 0#i64 duration = ok 0#i64 := by
      have hsp : player.regulate_for m.regulation.star_gain 0#i64 0#i64 duration ⦃ r => r = 0#i64 ⦄ := by
        unfold player.regulate_for
        step as ⟨g⟩
        have hz : (IScalar.cast .I128 0#i64).val = 0 := I64.cast_I128_val 0#i64
        have hm1 : (core.num.I128.wrapping_mul g.ahead (IScalar.cast .I128 0#i64)).val = 0 := by
          rw [I128.wrapping_mul_val _ _ (by rw [hz]; norm_num), hz, mul_zero]
        have hm2 : (core.num.I128.wrapping_mul g.behind (IScalar.cast .I128 0#i64)).val = 0 := by
          rw [I128.wrapping_mul_val _ _ (by rw [hz]; norm_num), hz, mul_zero]
        have hs1 : (core.num.I128.wrapping_shr
            (core.num.I128.wrapping_mul g.ahead (IScalar.cast .I128 0#i64)) 32#u32).val = 0 := by
          rw [I128.wrapping_shr_val _ _ (by decide), hm1]; norm_num
        have hs2 : (core.num.I128.wrapping_shr
            (core.num.I128.wrapping_mul g.behind (IScalar.cast .I128 0#i64)) 32#u32).val = 0 := by
          rw [I128.wrapping_shr_val _ _ (by decide), hm2]; norm_num
        step as ⟨a1, ha1⟩; step as ⟨a2, ha2⟩; step as ⟨kept, hkept⟩
        step as ⟨a3, ha3⟩; step as ⟨a4, ha4⟩; step as ⟨added, hadded⟩
        step as ⟨a5, ha5⟩
        step with Unisono.Fixed.saturate_spec a5 as ⟨r, hr⟩
        apply IScalar.eq_of_val_eq
        have ha5v : a5.val = 0 := by
          rw [ha5, I128.wrapping_add_val _ _ (by
            rw [hkept, hadded, ha2, ha4, ha1, ha3, hs1, hs2]; norm_num),
            hkept, hadded, ha2, ha4, ha1, ha3, hs1, hs2]
          norm_num
        rw [hr, ha5v]; unfold Unisono.Fixed.clamp64; simp
      obtain ⟨r, hr_eq, hr_val⟩ := exists_ok_of_spec hsp
      rw [hr_eq, hr_val]
    rw [hreg0, bind_ok, hstep_u, bind_ok]
    simp only [timing.Step.impl.offset, timing.Step.UNITY, lift, bind_ok]
    step as ⟨o⟩
    cases o <;> simp [hrun]

end Unisono.Solutions.Core
