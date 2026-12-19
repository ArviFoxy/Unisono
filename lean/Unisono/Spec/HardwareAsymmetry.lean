/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.World
public import Unisono.Spec.CodedTransport
public import Unisono.Spec.ShiftedPlayback

/-!
# Constant transmit and receive delays of the hosts

The network hardware and the driver of host `h` delay every message that the host sends by `tx h`
and every message that it receives by `rx h`. With the mean `b h = (tx h + rx h) / 2` and the bias
`a h = (tx h - rx h) / 2` of each host, a message from `i` to `j` takes
`(b i + b j) + (a i - a j)` longer (`hardware_delay_eq`). This file states what the two parts do to
every solution and every coded solution, on every graph of links.

* **The means only lengthen round trips.** They add `2 (b i + b j)` to the round trip of an
  exchange of two messages between `i` and `j`, and nothing to the error of the clock offset that
  the exchange measures (`World.symmetric_hardware_delay_cancels`).
* **The biases change nothing that a host observes.** Move the timeline of each host `h`, its clock
  and its playback devices, by `a s - a h`, where `s` is the sender's host
  (`World.hardwareAsymShift`). Every message from `i` to `j` then takes `a i - a j` longer, as with
  the biases `a` (`World.hardwareAsymShift_transit`). Round trips stay as they are, and so do the
  readings of the hosts' clocks and the devices' timestamps. Every solution and every coded solution
  whose runs pass every true time plays the same (`Solution.plays_hardwareAsymShift`,
  `CodedTransport.CodedSolution.plays_hardwareAsymShift`), and speaker `r` plays it
  `a s - a (host r)` later (`World.playTime_hardwareAsymShift`).
* **So no solution is synchronized under two opposite biases.** Averaged over the biases `a` and
  `-a`, the synchronization cost of a frame that every speaker plays is at least
  `(1 / R²) ∑_{r < r'} (a (host r) - a (host r'))²`, the variance of the biases over the `R`
  speakers (`Solution.hardwareAsym_unidentifiable_sync_lower`,
  `CodedTransport.CodedSolution.hardwareAsym_unidentifiable_sync_lower`).

Messages between the receivers do not help: the bias of a link is the difference of one number per
host, so the biases of the links around a cycle of hosts add up to zero. The worlds with the biases
`a` and `-a` differ in the timelines of the hosts as well, which no host observes. The bound is
therefore about a prior that gives both worlds the same probability, as a flat prior of the hosts'
timelines does.
-/

@[expose] public noncomputable section

namespace Unisono.Spec

variable {H : Type} {R : ℕ}

/-! ## The delays of the hosts' network hardware -/

/-- The mean of the transmit delay and the receive delay of host `h`. -/
def hardwareMean (tx rx : H → ℝ) (h : H) : ℝ := (tx h + rx h) / 2

/-- The bias of host `h`: half of the difference of its transmit delay and its receive delay. -/
def hardwareBias (tx rx : H → ℝ) (h : H) : ℝ := (tx h - rx h) / 2

/-- **The two parts of what the hosts add to the delay of a message** from `i` to `j`: the sum of
their means, the same in both directions of the link, and the difference of their biases, opposite
in the two directions. -/
theorem hardware_delay_eq (tx rx : H → ℝ) (i j : H) :
    tx i + rx j = (hardwareMean tx rx i + hardwareMean tx rx j)
      + (hardwareBias tx rx i - hardwareBias tx rx j) := by
  unfold hardwareMean hardwareBias
  ring

/-- The bias of delays that are not negative is at most their mean. -/
theorem abs_hardwareBias_le {tx rx : H → ℝ} (htx : ∀ h, 0 ≤ tx h) (hrx : ∀ h, 0 ≤ rx h) (h : H) :
    |hardwareBias tx rx h| ≤ hardwareMean tx rx h := by
  unfold hardwareBias hardwareMean
  rw [abs_le]
  constructor <;> linarith [htx h, hrx h]

/-- The world `w` with constant delays of the hosts' network hardware: a message from `i` to `j`
reaches `j`, and is handled there, `tx i + rx j` later than in `w`. -/
def World.withHardwareDelay (w : World H R) (tx rx : H → ℝ) (htx : ∀ h, 0 ≤ tx h)
    (hrx : ∀ h, 0 ≤ rx h) : World H R :=
  { w with
    network :=
      { deliver := fun i j s q => (w.network.deliver i j s q).map (· + (tx i + rx j))
        reach := fun i j s q => w.network.reach i j s q + (tx i + rx j)
        reach_mem := fun i j s q t ht => by
          obtain ⟨t₀, ht₀, rfl⟩ := Option.map_eq_some_iff.mp ht
          obtain ⟨h1, h2⟩ := w.network.reach_mem i j s q t₀ ht₀
          exact ⟨by linarith [htx i, hrx j], by linarith⟩ } }

/-- **What the hosts' delays do to an exchange**: `i` sends a message to `j` at the true time `s₁`
and `j` sends one to `i` at `s₃`. The round trip, which is the time between the two events at `i`
less the time between the two events at `j`, grows by twice the sum of the means. The midpoint
`((t₂ - t₁) + (t₃ - t₄)) / 2` of the four times, which is the error of the clock offset that the
exchange measures (for clocks that run at rate one), grows by the difference of the biases. -/
theorem World.withHardwareDelay_exchange (w : World H R) {tx rx : H → ℝ} (htx : ∀ h, 0 ≤ tx h)
    (hrx : ∀ h, 0 ≤ rx h) (i j : H) (s₁ s₃ : Time) (q₁ q₃ : ℕ) :
    ((w.withHardwareDelay tx rx htx hrx).network.reach j i s₃ q₃ - s₁)
        - (s₃ - (w.withHardwareDelay tx rx htx hrx).network.reach i j s₁ q₁)
      = (w.network.reach j i s₃ q₃ - s₁) - (s₃ - w.network.reach i j s₁ q₁)
        + 2 * (hardwareMean tx rx i + hardwareMean tx rx j)
    ∧ (((w.withHardwareDelay tx rx htx hrx).network.reach i j s₁ q₁ - s₁)
        + (s₃ - (w.withHardwareDelay tx rx htx hrx).network.reach j i s₃ q₃)) / 2
      = ((w.network.reach i j s₁ q₁ - s₁) + (s₃ - w.network.reach j i s₃ q₃)) / 2
        + (hardwareBias tx rx i - hardwareBias tx rx j) := by
  simp only [World.withHardwareDelay, hardwareMean, hardwareBias]
  constructor <;> ring

/-- **Symmetric delays cancel** (`World.withHardwareDelay_exchange` without biases): when each host
`h` delays what it sends and what it receives by the same `b h`, the round trip of an exchange
grows by `2 (b i + b j)` and its midpoint stays exactly as it is. -/
theorem World.symmetric_hardware_delay_cancels (w : World H R) {b : H → ℝ} (hb : ∀ h, 0 ≤ b h)
    (i j : H) (s₁ s₃ : Time) (q₁ q₃ : ℕ) :
    ((w.withHardwareDelay b b hb hb).network.reach j i s₃ q₃ - s₁)
        - (s₃ - (w.withHardwareDelay b b hb hb).network.reach i j s₁ q₁)
      = (w.network.reach j i s₃ q₃ - s₁) - (s₃ - w.network.reach i j s₁ q₁) + 2 * (b i + b j)
    ∧ (((w.withHardwareDelay b b hb hb).network.reach i j s₁ q₁ - s₁)
        + (s₃ - (w.withHardwareDelay b b hb hb).network.reach j i s₃ q₃)) / 2
      = ((w.network.reach i j s₁ q₁ - s₁) + (s₃ - w.network.reach j i s₃ q₃)) / 2 := by
  simpa [hardwareMean, hardwareBias] using w.withHardwareDelay_exchange hb hb i j s₁ s₃ q₁ q₃

/-! ## The biases are a shift of the hosts' timelines -/

/-- Every message of `w` takes longer than the bias `|a i - a j|` of its link, so that with the
biases `a`, and with `-a`, it still reaches its host after it is sent. -/
def World.AdmitsHardwareBias (w : World H R) (a : H → ℝ) : Prop :=
  ∀ i j s q t, w.network.deliver i j s q = some t → |a i - a j| < w.network.reach i j s q - s

/-- A world that admits the biases `a` admits `-a`. -/
theorem World.AdmitsHardwareBias.neg {w : World H R} {a : H → ℝ} (ha : w.AdmitsHardwareBias a) :
    w.AdmitsHardwareBias (-a) := fun i j s q t ht => by
  rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]
  exact ha i j s q t ht

/-- **The biases of hardware are always admitted**: a world that contains the means `b` of the
hosts' delays admits all biases of at most `b` (`abs_hardwareBias_le`). With the biases `a` the
hosts then take `b + a` to send and `b - a` to receive; with `-a` it is the other way around. -/
theorem World.admitsHardwareBias_withHardwareDelay (w : World H R) {a b : H → ℝ}
    (hb : ∀ h, 0 ≤ b h) (hab : ∀ h, |a h| ≤ b h) :
    (w.withHardwareDelay b b hb hb).AdmitsHardwareBias a := fun i j s q t ht => by
  obtain ⟨t₀, ht₀, -⟩ := Option.map_eq_some_iff.mp ht
  have h1 := (w.network.reach_mem i j s q t₀ ht₀).1
  have h2 := (abs_sub (a i) (a j)).trans (add_le_add (hab i) (hab j))
  have h3 : (w.withHardwareDelay b b hb hb).network.reach i j s q
      = w.network.reach i j s q + (b i + b j) := rfl
  linarith

/-- **The world `w` with the biases `a`**, seen from the sender: the timeline of each host `h`, its
clock and its playback devices, moves by `a w.sender - a h` (`World.shiftHosts`). The capture
device, the target latencies and the sender's timeline stay as they are. -/
def World.hardwareAsymShift (w : World H R) (a : H → ℝ) (ha : w.AdmitsHardwareBias a) :
    World H R :=
  w.shiftHosts (fun h => a w.sender - a h) fun i j s q t ht => by
    linarith [(abs_lt.mp (ha i j s q t ht)).1]

section Shift

variable (w : World H R) {a : H → ℝ} (ha : w.AdmitsHardwareBias a)

/-- **The shift is a bias of the links**: a message from `i` to `j`, sent at the moved time, takes
`a i - a j` longer, which is what a transmit delay of `a i` and a receive delay of `-a j` add. -/
theorem World.hardwareAsymShift_transit (i j : H) (s : Time) (q : ℕ) :
    (w.hardwareAsymShift a ha).network.reach i j (s + (a w.sender - a i)) q
        - (s + (a w.sender - a i))
      = w.network.reach i j s q - s + (a i - a j) := by
  simp only [World.hardwareAsymShift, World.shiftHosts, add_sub_cancel_right]
  ring

/-- **The biases do not show in a round trip**: the two messages of an exchange take together as
long as in `w`. -/
theorem World.hardwareAsymShift_roundTrip (i j : H) (s₁ s₃ : Time) (q₁ q₃ : ℕ) :
    ((w.hardwareAsymShift a ha).network.reach i j (s₁ + (a w.sender - a i)) q₁
          - (s₁ + (a w.sender - a i)))
        + ((w.hardwareAsymShift a ha).network.reach j i (s₃ + (a w.sender - a j)) q₃
          - (s₃ + (a w.sender - a j)))
      = (w.network.reach i j s₁ q₁ - s₁) + (w.network.reach j i s₃ q₃ - s₃) := by
  rw [w.hardwareAsymShift_transit, w.hardwareAsymShift_transit]
  ring

/-- A host's clock reads at the moved time what it reads in `w`. -/
theorem World.hardwareAsymShift_read (h : H) (t : Time) :
    ((w.hardwareAsymShift a ha).clock h).read (t + (a w.sender - a h)) = (w.clock h).read t := by
  simp only [World.hardwareAsymShift, World.shiftHosts, add_sub_cancel_right]

/-- The same playback leaves speaker `r` at times moved by `a w.sender - a (w.host r)`. So the time
from speaker `r'` to speaker `r` playing a frame changes by `a (w.host r') - a (w.host r)`. -/
theorem World.playTime_hardwareAsymShift (plays : Fin R → ℕ → Option ℝ) (r : Fin R) (n : ℕ) :
    (w.hardwareAsymShift a ha).playTime plays r n
      = (w.playTime plays r n).map (· + (a w.sender - a (w.host r))) :=
  w.playTime_shiftHosts _ _ plays r n

/-- From the biases `a` to `-a`, the same playback moves by twice `a (w.host r) - a w.sender` at
speaker `r`, in the form that `World.cost_add_ge_of_shift` takes. -/
theorem World.playTime_hardwareAsymShift_neg (plays : Fin R → ℕ → Option ℝ) (r : Fin R) (n : ℕ) :
    (w.hardwareAsymShift (-a) ha.neg).playTime plays r n
      = ((w.hardwareAsymShift a ha).playTime plays r n).map
        (· + 2 * (a (w.host r) - a w.sender)) := by
  rw [w.playTime_hardwareAsymShift, w.playTime_hardwareAsymShift, Option.map_map]
  congr 1
  funext t
  simp only [Function.comp_apply, Pi.neg_apply]
  ring

/-- **One playback under two opposite biases**: averaged over the biases `a` and `-a`, the
synchronization cost of a frame that every speaker plays is at least the variance of the biases
over the speakers (`sum_pairs_sq_eq_var`). -/
theorem World.syncCost_hardwareAsymShift_ge (plays : Fin R → ℕ → Option ℝ) {n : ℕ}
    (hplay : ∀ r, PlaysFrame (plays r) n) :
    ENNReal.ofReal (1 / (R : ℝ) ^ 2 * ∑ p ∈ Finset.univ.filter
        (fun p : Fin R × Fin R => p.1 < p.2), (a (w.host p.1) - a (w.host p.2)) ^ 2)
      ≤ ((w.hardwareAsymShift a ha).syncCost plays n
        + (w.hardwareAsymShift (-a) ha.neg).syncCost plays n) / 2 := by
  have hpair : ∀ p : Fin R × Fin R, ENNReal.ofReal (2 * (a (w.host p.1) - a (w.host p.2)) ^ 2)
      ≤ (w.hardwareAsymShift a ha).pairCost plays p.1 p.2 n
        + (w.hardwareAsymShift (-a) ha.neg).pairCost plays p.1 p.2 n := fun p => by
    have h := World.pairCost_add_ge _ _ plays (fun r => a (w.host r) - a w.sender) n
      (fun r => w.playTime_hardwareAsymShift_neg ha plays r n) p.1 p.2
    simpa [unplayedAt_of (hplay _)] using h
  rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp
  have hR' : (0 : ℝ) < (R : ℝ) ^ 2 := by positivity
  unfold World.syncCost
  rw [← mul_add, ← Finset.sum_add_distrib, one_div, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos hR', ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast,
    mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [ENNReal.ofReal_sum_of_nonneg fun p _ => sq_nonneg _, Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => le_trans (le_of_eq ?_) (hpair p)
  rw [mul_comm (2 : ℝ), ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_ofNat]

end Shift

/-! ## Every solution -/

section Solutions

variable [DecidableEq H] {Msg : Type} (σ : Solution H R Msg) (w : World H R) (lookahead : ℕ+)
  {a : H → ℝ} (ha : w.AdmitsHardwareBias a)

/-- **A solution plays the same with the biases as without**, on every graph of links, when its
runs pass every true time (`Solution.plays_shiftHosts`). The theorem is about every solution, so
nothing that a host observes when it decides what to play tells the two worlds apart: a solution
could otherwise play differently in them. -/
theorem Solution.plays_hardwareAsymShift
    (hprog : ∀ T : Time, ∃ n, T < σ.eventTime w lookahead n)
    (hprog' : ∀ T : Time, ∃ n, T < σ.eventTime (w.hardwareAsymShift a ha) lookahead n) :
    σ.plays (w.hardwareAsymShift a ha) lookahead = σ.plays w lookahead :=
  σ.plays_shiftHosts w lookahead _ (sub_self _) _ hprog hprog'

/-- **No solution is synchronized under two opposite biases**, whatever its graph of links. Let its
runs pass every true time without biases and with the biases `a` and `-a`, and let every speaker
play frame `n`. Under the prior that gives `a` and `-a` the probability `1 / 2` each, the expected
synchronization cost of the frame is at least `(1 / R²) ∑_{r < r'} (a (host r) - a (host r'))²`. -/
theorem Solution.hardwareAsym_unidentifiable_sync_lower
    (hprog : ∀ T : Time, ∃ n, T < σ.eventTime w lookahead n)
    (hprog₁ : ∀ T : Time, ∃ n, T < σ.eventTime (w.hardwareAsymShift a ha) lookahead n)
    (hprog₂ : ∀ T : Time, ∃ n, T < σ.eventTime (w.hardwareAsymShift (-a) ha.neg) lookahead n)
    {n : ℕ} (hplay : ∀ r, PlaysFrame (σ.plays w lookahead r) n) :
    ENNReal.ofReal (1 / (R : ℝ) ^ 2 * ∑ p ∈ Finset.univ.filter
        (fun p : Fin R × Fin R => p.1 < p.2), (a (w.host p.1) - a (w.host p.2)) ^ 2)
      ≤ ((w.hardwareAsymShift a ha).syncCost (σ.plays (w.hardwareAsymShift a ha) lookahead) n
        + (w.hardwareAsymShift (-a) ha.neg).syncCost
          (σ.plays (w.hardwareAsymShift (-a) ha.neg) lookahead) n) / 2 := by
  rw [σ.plays_hardwareAsymShift w lookahead ha hprog hprog₁,
    σ.plays_hardwareAsymShift w lookahead ha.neg hprog hprog₂]
  exact w.syncCost_hardwareAsymShift_ge ha _ hplay

end Solutions

/-! ## A coded solution plays what an uncoded one plays -/

namespace CodedTransport

variable {Msg : Type}

/-- What a host of the coded run observes, when it has received the symbols `S` and the host of the
uncoded run observes `obs`: a symbol brings what the host gets back with it. -/
private def codedObservation (S : FecGroup → Finset ℕ) :
    Observation H R (Msg × CodedSend) → Observation H R (Msg × CodedSend)
  | .received o (c, .fec g i) _ t => .received o (c, .fec g i) (g.recovered (insert i (S g))) t
  | obs => obs

/-- The view of a host in the coded run, the symbols that it has received and the frames that it
holds, from its view in the uncoded run. -/
private def codedOfView (h : H) (v : List (Event H R (Msg × CodedSend))) :
    List (Event H R (Msg × CodedSend)) × (FecGroup → Finset ℕ) × Finset ℕ :=
  v.foldl (fun s e => (s.1 ++ [⟨e.reading, codedObservation s.2.1 e.observation⟩],
    ({ CodedState.start with symbols := fun _ => s.2.1 } : CodedState H R Msg).symbolsAfter h
      (codedObservation s.2.1 e.observation),
    s.2.2 ∪ (codedObservation s.2.1 e.observation).frames)) ([], fun _ => ∅, ∅)

/-- The solution that sends, with each symbol, the frames that it is computed from, and otherwise
does what the coded solution `τ` does. -/
private def uncodedSolution (τ : CodedSolution H R Msg) (lookahead : ℕ+) :
    Solution H R (Msg × CodedSend) := fun h v =>
  let d := codedOfView h v
  let act := τ h d.1
  { sends := act.sends.map fun x =>
      (x.1, (x.2.1, x.2.2.authorize d.2.2), (x.2.2.authorize d.2.2).needs)
    timers := act.timers
    plays := fun k => playable lookahead d.2.2 (act.plays k) }

/-- The state of the uncoded run, with the views `V` and the held frames `W`, at a state of the
coded run. -/
private def uncodedState (c : CodedState H R Msg) (V : H → List (Event H R (Msg × CodedSend)))
    (W : H → Finset ℕ) (L : List (Sent H)) : State H R (Msg × CodedSend) :=
  { c.toState with
    views := V
    held := W
    sent := L
    inFlight := c.inFlight.map fun m => { m with frames := m.contents.2.needs } }

/-- The views `V` and the held frames `W` of the uncoded run go with a state of the coded run. -/
private structure Corresponds (c : CodedState H R Msg) (V : H → List (Event H R (Msg × CodedSend)))
    (W : H → Finset ℕ) : Prop where
  views : ∀ h, codedOfView h (V h) = (c.views h, c.symbols h, c.held h)
  held : ∀ h, c.held h ⊆ W h
  symbols : ∀ h g, ∀ i ∈ c.symbols h g, g.needs i ⊆ W h

private theorem uncodedState_due (c : CodedState H R Msg) (V W L) :
    (uncodedState c V W L).due = c.toState.due := by
  simp [State.due, uncodedState]

private theorem playable_playable (lookahead : ℕ+) {C U : Finset ℕ} (hCU : C ⊆ U) :
    ∀ x, playable lookahead U (playable lookahead C x) = playable lookahead C x
  | none => rfl
  | some x => by
    unfold playable
    dsimp only
    split_ifs with h
    · exact ite_eq_left ⟨h.1, fun n hn => hCU (h.2 n hn)⟩
    · rfl

variable [DecidableEq H] (τ : CodedSolution H R Msg) (w : World H R) (lookahead : ℕ+)

private theorem uncodedState_key (c : CodedState H R Msg) (V W L) :
    (uncodedState c V W L).key w = c.toState.key w := by
  funext e
  cases e <;> simp [State.key, uncodedState, Option.map_map, Function.comp_def]

private theorem sendAll_views (h : H) (t : Time) (C : Finset ℕ) :
    ∀ (sends : List (H × Msg × CodedSend)) (c : CodedState H R Msg),
      (c.sendAll w h t C sends).views = c.views
  | [], _ => rfl
  | _ :: l, _ => sendAll_views h t C l _

private theorem uncodedState_sendAll (h : H) (t : Time) {C U : Finset ℕ} (hCU : C ⊆ U) (V W) :
    ∀ (sends : List (H × Msg × CodedSend)) (c : CodedState H R Msg) (L : List (Sent H)),
      ∃ L', (uncodedState c V W L).sendAll w h t U (sends.map fun x =>
          (x.1, (x.2.1, x.2.2.authorize C), (x.2.2.authorize C).needs))
        = uncodedState (c.sendAll w h t C sends) V W L'
  | [], _, L => ⟨L, rfl⟩
  | x :: l, c, L => by
    have hs : (uncodedState c V W L).send w h t x.1 (x.2.1, x.2.2.authorize C)
          ((x.2.2.authorize C).needs.filter (· ∈ U))
        = uncodedState (c.send w h t x.1 x.2.1 (x.2.2.authorize C)) V W
          (L ++ [⟨t, h, x.1, (x.2.2.authorize C).needs.card⟩]) := by
      rw [Finset.filter_true_of_mem fun n hn => hCU (CodedSend.needs_authorize C _ hn)]
      simp only [State.send, CodedState.send, uncodedState]
      cases w.network.deliver h x.1 t (c.sentCount h x.1) <;> simp
    obtain ⟨L', hL'⟩ := uncodedState_sendAll h t hCU V W l
      (c.send w h t x.1 x.2.1 (x.2.2.authorize C)) _
    exact ⟨L', by rw [← hs] at hL'; exact hL'⟩

/-- The two runs go together after a host observes an event. -/
private theorem Corresponds.observe {c : CodedState H R Msg} {V W} (hc : Corresponds c V W) (h : H)
    (t : Time) (obs : Observation H R (Msg × CodedSend))
    (hobs : ∀ o m F s, obs = .received o m F s → F = m.2.needs) :
    Corresponds (c.observe w h t (codedObservation (c.symbols h) obs))
      (Function.update V h (V h ++ [⟨(w.clock h).read t, obs⟩]))
      (Function.update W h (W h ∪ obs.frames)) := by
  have hdec : codedOfView h (V h ++ [⟨(w.clock h).read t, obs⟩])
      = (c.views h ++ [⟨(w.clock h).read t, codedObservation (c.symbols h) obs⟩],
        c.symbolsAfter h (codedObservation (c.symbols h) obs),
        c.held h ∪ (codedObservation (c.symbols h) obs).frames) := by
    have hv := hc.views h
    unfold codedOfView at hv ⊢
    rw [List.foldl_append, hv]
    rfl
  -- What the event brings is among the frames of the uncoded run.
  have hold : ∀ g, ∀ i ∈ c.symbols h g, g.needs i ⊆ W h ∪ obs.frames := fun g i hi =>
    (hc.symbols h g i hi).trans Finset.subset_union_left
  have hnew : (codedObservation (c.symbols h) obs).frames ⊆ W h ∪ obs.frames
      ∧ ∀ g, ∀ i ∈ c.symbolsAfter h (codedObservation (c.symbols h) obs) g,
        g.needs i ⊆ W h ∪ obs.frames := by
    rcases obs with _ | _ | ⟨o, ⟨m, F | ⟨g, i⟩⟩, F', s⟩ | _
    all_goals try exact ⟨Finset.subset_union_right, hold⟩
    obtain rfl := hobs o _ F' s rfl
    have hins : ∀ i' ∈ insert i (c.symbols h g), g.needs i' ⊆ W h ∪ g.needs i := fun i' hi' => by
      rcases Finset.mem_insert.mp hi' with rfl | hi'
      · exact Finset.subset_union_right
      · exact hold g i' hi'
    refine ⟨fun n hn => ?_, fun g' i' hi' => ?_⟩
    · obtain ⟨i', hi', hn'⟩ := FecGroup.exists_needs_of_mem_recovered hn
      exact hins i' hi' hn'
    · classical
      simp only [codedObservation, CodedState.symbolsAfter, Function.update_apply] at hi'
      split_ifs at hi' with hg
      · subst hg
        exact hins i' hi'
      · exact hold g' i' hi'
  refine ⟨fun h' => ?_, fun h' => ?_, fun h' g i hi => ?_⟩ <;>
    rcases eq_or_ne h' h with rfl | hh
  · simpa [CodedState.observe] using hdec
  · simpa [CodedState.observe, hh] using hc.views h'
  · simpa [CodedState.observe] using
      Finset.union_subset ((hc.held h').trans Finset.subset_union_left) hnew.1
  · simpa [CodedState.observe, hh] using hc.held h'
  · simp only [CodedState.observe, Function.update_self] at hi ⊢
    exact hnew.2 g i hi
  · simp only [CodedState.observe, Function.update_of_ne hh] at hi ⊢
    exact hc.symbols h' g i hi

/-- **One event of the coded run is one event of the uncoded run.** -/
private theorem uncodedState_handle {c : CodedState H R Msg} {V W} (hc : Corresponds c V W) (L)
    (h : H) (t : Time) (obs : Observation H R (Msg × CodedSend))
    (hobs : ∀ o m F s, obs = .received o m F s → F = m.2.needs) :
    ∃ V' W' L', (uncodedState c V W L).handle (uncodedSolution τ lookahead) w lookahead h t obs
        = uncodedState (c.handle τ w lookahead h t (codedObservation (c.symbols h) obs)) V' W' L'
      ∧ Corresponds (c.handle τ w lookahead h t (codedObservation (c.symbols h) obs)) V' W' := by
  have hm := hc.observe w h t obs hobs
  set cobs := codedObservation (c.symbols h) obs with hcobs
  have hdec : codedOfView h ((uncodedState c V W L).views h ++ [⟨(w.clock h).read t, obs⟩])
      = (c.views h ++ [⟨(w.clock h).read t, cobs⟩], c.symbolsAfter h cobs,
        c.held h ∪ cobs.frames) := by
    have h1 := hm.views h
    simp only [CodedState.observe, Function.update_self] at h1
    exact h1
  have hsub : c.held h ∪ cobs.frames ⊆ (uncodedState c V W L).held h ∪ obs.frames := by
    have h1 := hm.held h
    simp only [CodedState.observe, Function.update_self] at h1
    exact h1
  obtain ⟨L', hL'⟩ := uncodedState_sendAll w h t hsub
    (Function.update V h (V h ++ [⟨(w.clock h).read t, obs⟩]))
    (Function.update W h (W h ∪ obs.frames))
    (τ h (c.views h ++ [⟨(w.clock h).read t, cobs⟩])).sends (c.observe w h t cobs) L
  have hf := CodedState.sendAll_fields w h t (c.held h ∪ cobs.frames)
    (τ h (c.views h ++ [⟨(w.clock h).read t, cobs⟩])).sends (c.observe w h t cobs)
  have hv := sendAll_views w h t (c.held h ∪ cobs.frames)
    (τ h (c.views h ++ [⟨(w.clock h).read t, cobs⟩])).sends (c.observe w h t cobs)
  refine ⟨Function.update V h (V h ++ [⟨(w.clock h).read t, obs⟩]),
    Function.update W h (W h ∪ obs.frames), L', ?_, fun h' => ?_, fun h' => ?_,
    fun h' g i hi => ?_⟩
  · change State.sendAll w { uncodedState c V W L with
      views := Function.update (uncodedState c V W L).views h
        ((uncodedState c V W L).views h ++ [⟨(w.clock h).read t, obs⟩])
      held := Function.update (uncodedState c V W L).held h
        ((uncodedState c V W L).held h ∪ obs.frames) }
      h t ((uncodedState c V W L).held h ∪ obs.frames) _ = _ at hL'
    simp only [State.handle, uncodedSolution, hdec]
    rw [hL']
    rcases obs with _ | _ | ⟨_, ⟨_, _ | _⟩, _, _⟩ | _
    · rfl
    · simp only [playable_playable lookahead hsub]
      rfl
    all_goals rfl
  · exact (hm.views h').trans (by rw [← hv, ← hf.1, ← hf.2.1]; rfl)
  · exact (congrFun hf.1 h').subset.trans (hm.held h')
  · exact hm.symbols h' g i (by rw [← hf.2.1]; exact hi)

/-- **One step of the coded run is one step of the uncoded run.** -/
private theorem uncodedState_step {c : CodedState H R Msg} {V W} (hc : Corresponds c V W) (L) :
    ∃ V' W' L', (uncodedState c V W L).step (uncodedSolution τ lookahead) w lookahead
        = uncodedState (c.step τ w lookahead) V' W' L'
      ∧ Corresponds (c.step τ w lookahead) V' W' := by
  unfold State.step CodedState.step
  rw [uncodedState_key, uncodedState_due]
  rcases earliest (c.toState.key w) c.toState.due with _ | (b | ⟨r, b⟩ | p | p)
  · exact ⟨V, W, L, rfl, hc⟩
  · obtain ⟨V', W', L', h1, h2⟩ := uncodedState_handle τ w lookahead hc L w.sender
      (w.source.handed b) (.handed ((w.source.brings b).map fun n => (n, w.target n))
        (w.source.reported b)) (by simp)
    exact ⟨V', W', L', by dsimp only; rw [h1]; rfl, ⟨h2.views, h2.held, h2.symbols⟩⟩
  · obtain ⟨V', W', L', h1, h2⟩ := uncodedState_handle τ w lookahead hc L (w.host r)
      ((w.speaker r).asked b) (.asked r ((w.speaker r).block b) ((w.speaker r).reported b))
      (by simp)
    exact ⟨V', W', L', by dsimp only; rw [h1]; rfl, ⟨h2.views, h2.held, h2.symbols⟩⟩
  · dsimp only
    rw [show (uncodedState c V W L).inFlight[p]?
      = c.inFlight[p]?.map fun m => { m with frames := m.contents.2.needs } by simp [uncodedState]]
    rcases c.inFlight[p]? with _ | m
    · exact ⟨V, W, L, rfl, hc⟩
    · obtain ⟨V', W', L', h1, h2⟩ := uncodedState_handle τ w lookahead
        (c := { c with inFlight := c.inFlight.eraseIdx p }) ⟨hc.views, hc.held, hc.symbols⟩ L
        m.destination m.arrival
        (.received m.origin m.contents m.contents.2.needs ((w.clock m.destination).read m.reached))
        (by rintro _ _ _ _ ⟨⟩; rfl)
      have he : ({ uncodedState c V W L with
            inFlight := (uncodedState c V W L).inFlight.eraseIdx p } : State H R (Msg × CodedSend))
          = uncodedState { c with inFlight := c.inFlight.eraseIdx p } V W L := by
        simp [uncodedState, List.eraseIdx_map]
      have hb : codedObservation (c.symbols m.destination) (.received (R := R) m.origin m.contents
            m.contents.2.needs ((w.clock m.destination).read m.reached))
          = .received m.origin m.contents (c.brought m)
            ((w.clock m.destination).read m.reached) := by
        rcases m with ⟨_, _, _, _, ⟨_, _ | _⟩, _⟩ <;> rfl
      dsimp only [Option.map_some]
      rw [he, h1, ← hb]
      exact ⟨V', W', L', rfl, h2⟩
  · dsimp only
    rw [show (uncodedState c V W L).timers = c.timers from rfl]
    rcases c.timers[p]? with _ | u
    · exact ⟨V, W, L, rfl, hc⟩
    · exact uncodedState_handle τ w lookahead (c := { c with timers := c.timers.eraseIdx p })
        ⟨hc.views, hc.held, hc.symbols⟩ L u.host u.time .timer (by simp)

/-- **A coded solution plays what an uncoded one plays**, in every world, with events at the same
true times. -/
theorem CodedSolution.exists_uncoded : ∃ σ : Solution H R (Msg × CodedSend), ∀ w : World H R,
    σ.plays w lookahead = τ.plays w lookahead
      ∧ σ.eventTime w lookahead = τ.eventTime w lookahead := by
  refine ⟨uncodedSolution τ lookahead, fun w => ?_⟩
  have hs : ∀ n, ∃ V W L, (uncodedSolution τ lookahead).states w lookahead n
        = uncodedState (τ.states w lookahead n) V W L
      ∧ Corresponds (τ.states w lookahead n) V W := fun n => by
    induction n with
    | zero =>
      exact ⟨fun _ => [], fun _ => ∅, [], rfl, fun _ => rfl, fun _ => Finset.Subset.refl _,
        fun _ _ _ hi => by simp [CodedSolution.states, CodedState.start] at hi⟩
    | succ n ih =>
      obtain ⟨V, W, L, h1, h2⟩ := ih
      obtain ⟨V', W', L', h3, h4⟩ := uncodedState_step τ w lookahead h2 L
      exact ⟨V', W', L', by rw [Solution.states, h1, h3]; rfl, h4⟩
  choose V W L hU _ using hs
  constructor
  · funext r k
    unfold Solution.plays
    rw [show (uncodedSolution τ lookahead).states w lookahead
      = fun n => uncodedState (τ.states w lookahead n) (V n) (W n) (L n) from funext hU]
    rfl
  · funext n
    simp only [Solution.eventTime, hU, uncodedState_key, uncodedState_due]
    rfl

/-- **A coded solution plays the same with the biases as without**, on every graph of links, when
its runs pass every true time. -/
theorem CodedSolution.plays_hardwareAsymShift {a : H → ℝ} (ha : w.AdmitsHardwareBias a)
    (hprog : ∀ T : Time, ∃ n, T < τ.eventTime w lookahead n)
    (hprog' : ∀ T : Time, ∃ n, T < τ.eventTime (w.hardwareAsymShift a ha) lookahead n) :
    τ.plays (w.hardwareAsymShift a ha) lookahead = τ.plays w lookahead := by
  obtain ⟨σ, hσ⟩ := τ.exists_uncoded lookahead
  rw [← (hσ _).1, ← (hσ _).1]
  rw [← (hσ _).2] at hprog hprog'
  exact σ.plays_hardwareAsymShift w lookahead ha hprog hprog'

/-- **No coded solution is synchronized under two opposite biases**, whatever its graph of links
and its code (`Solution.hardwareAsym_unidentifiable_sync_lower`). -/
theorem CodedSolution.hardwareAsym_unidentifiable_sync_lower {a : H → ℝ}
    (ha : w.AdmitsHardwareBias a)
    (hprog : ∀ T : Time, ∃ n, T < τ.eventTime w lookahead n)
    (hprog₁ : ∀ T : Time, ∃ n, T < τ.eventTime (w.hardwareAsymShift a ha) lookahead n)
    (hprog₂ : ∀ T : Time, ∃ n, T < τ.eventTime (w.hardwareAsymShift (-a) ha.neg) lookahead n)
    {n : ℕ} (hplay : ∀ r, PlaysFrame (τ.plays w lookahead r) n) :
    ENNReal.ofReal (1 / (R : ℝ) ^ 2 * ∑ p ∈ Finset.univ.filter
        (fun p : Fin R × Fin R => p.1 < p.2), (a (w.host p.1) - a (w.host p.2)) ^ 2)
      ≤ ((w.hardwareAsymShift a ha).syncCost (τ.plays (w.hardwareAsymShift a ha) lookahead) n
        + (w.hardwareAsymShift (-a) ha.neg).syncCost
          (τ.plays (w.hardwareAsymShift (-a) ha.neg) lookahead) n) / 2 := by
  rw [τ.plays_hardwareAsymShift w lookahead ha hprog hprog₁,
    τ.plays_hardwareAsymShift w lookahead ha.neg hprog hprog₂]
  exact w.syncCost_hardwareAsymShift_ge ha _ hplay

end CodedTransport

end Unisono.Spec
