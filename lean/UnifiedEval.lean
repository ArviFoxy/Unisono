-- SPDX-License-Identifier: AGPL-3.0-only
import Unisono.Spec.Processes.CoxKernel
import Unisono.Spec.Processes.OUKernel
import Unisono.Solutions.Adaptive.UnifiedBoundKernel
import Unisono.Solutions.Adaptive.UnifiedTightPhysicalKernel
import Unisono.Solutions.Adaptive.UnifiedTightDrainKernel

import Unisono.Bellman.Kernel
import Unisono.Bellman.PlaybackKernel
import Unisono.Bellman.ChannelKernel
import Unisono.Bellman.ExperienceKernel
import Std.Data.HashMap
import Std.Data.HashSet
import Std.Data.TreeMap
/-!
Native Lean finite-horizon evaluator. The stochastic driver samples a finite
past, thins queue proposals at event times, and interpolates clocks. It is a
numerical approximation to UnifiedWorld. No Monte Carlo mean is a certificate.
-/
open Unisono.Spec.TraceObjectives
open Unisono.Spec.Processes
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel
open Unisono.Solutions.Adaptive.UnifiedTightDemandKernel
open Unisono.Solutions.Adaptive.UnifiedTightPhysicalKernel
open Unisono.Solutions.Tight (FreshMute candidateFailure freshMuteAt startupCutoff frameDrain
  handoversThrough stepAskedGuard stepAskedFenceOk)
open Unisono.Solutions.Tight.Bellman
open Unisono.Solutions.Tight.Bellman.Channel

open Unisono.Spec (WorldPrior HostDraw LinkDraw ChannelDraw DeviceDraw BiasDraw StallDraw
  HostGP LinkGP DeviceGP)

section
variable [population : WorldPrior Float]

structure Rng where
  s : UInt64
  deriving Inhabited

def Rng.nextU64 (r : Rng) : UInt64 × Rng :=
  let s1 := r.s + 0x9e3779b97f4a7c15
  let z0 := (s1 ^^^ (s1 >>> 30)) * 0xbf58476d1ce4e5b9
  let z1 := (z0 ^^^ (z0 >>> 27)) * 0x94d049bb133111eb
  (z1 ^^^ (z1 >>> 31), ⟨s1⟩)

def Rng.nextUniform (r : Rng) : Float × Rng :=
  let (u, r1) := r.nextU64
  -- 52 bits in (0, 1)
  let x := ((u >>> 12).toNat.toFloat + 0.5) / 4503599627370496.0
  (x, r1)

def Rng.nextNormal (r : Rng) : Float × Rng :=
  let (u1, r1) := r.nextUniform
  let (u2, r2) := r1.nextUniform
  let mag := Float.sqrt (-2.0 * Float.log u1)
  (mag * Float.cos (6.283185307179586 * u2), r2)

def Rng.nextExp (r : Rng) (mean : Float) : Float × Rng :=
  let (u, r1) := r.nextUniform
  (-mean * Float.log u, r1)

/-- Split by coordinate, so the algorithm's packet count never affects future
device noise or regime draws. Different profiles can replay the same world. -/
def Rng.split (r : Rng) (i : Nat) : Rng :=
  ⟨(Rng.nextU64 ⟨r.s + i.toUInt64 * 0xd1342543de82ef95⟩).1⟩

def Rng.g (r : Rng) (i : Nat) := (r.split i).nextNormal.1

structure Mesh where
  start : Float
  dt : Float
  steps : Nat

def Mesh.atTime (m : Mesh) (i : Nat) := m.start + m.dt * i.toFloat

def natFloor (x : Float) : Nat := AlgScalar.floorNat x

-- Tag the sampled closures. Returning a bare function lets
-- Lean eta-expand the generator and resample the whole path at every call.
inductive Field where
  | path (f : Float → Float)
  | constant (v : Float)

def Field.value : Field → Float → Float
  | .path f => f
  | .constant v => fun _ => v

instance : CoeFun Field (fun _ => Float → Float) := ⟨Field.value⟩

/-- A binary fraction reaches an endpoint or the midpoint after finitely
many doublings. The seed of each midpoint depends only on its cell and
the path to it. Nearby queries therefore share the same intermediate
draws even when packet times depend on earlier observations. -/
private partial def ouBetween (seed : Rng) (step x left right : Float) : Float :=
  let half := step / 2
  let mid := (OU.midpoint half).draw (left + right) (seed.g 0)
  let y := x + x
  if y == 1 then mid
  else if y < 1 then ouBetween (seed.split 1) half y left mid
  else ouBetween (seed.split 2) half (y - 1) mid right

/-- Stationary OU samples on mesh knots. Query a conditional bridge
inside each cell, preserving the same path across query orders. -/
def ou (m : Mesh) (seed : Rng) (tau : Float) : Field := Id.run do
  let step := m.dt / tau
  let c := OU.transition step
  let mut (z,rng) := seed.nextNormal
  let mut zs := FloatArray.empty.push z
  for _ in [:m.steps] do
    let (w,r) := rng.nextNormal
    rng := r
    z := c.draw z w
    zs := zs.push z
  let bridges := seed.split 1
  return .path fun t =>
    let i := min m.steps (natFloor (max 0 ((t - m.start) / m.dt)))
    let left := zs[i]!
    if i == m.steps || t ≤ m.atTime i then left
    else
      let right := zs[i+1]!
      let x := (t - m.atTime i) / (m.atTime (i+1) - m.atTime i)
      if x ≥ 1 then right
      else if x > 0 then ouBetween (bridges.split i) step x left right
      else left

structure Jumps (α : Type) where
  init : α
  times : FloatArray := FloatArray.empty
  vals : Array α := #[]
  deriving Inhabited

def Jumps.push {α : Type} (s : Jumps α) (t : Float) (a : α) : Jumps α :=
  ⟨s.init, s.times.push t, s.vals.push a⟩

def Jumps.count {α : Type} (s : Jumps α) (t : Float) : Nat := Id.run do
  let mut lo := 0
  let mut hi := s.vals.size
  for _ in [:s.vals.size] do
    if lo == hi then break
    let mid := (lo+hi)/2
    if s.times[mid]! ≤ t then lo := mid+1 else hi := mid
  return lo

def Jumps.mark {α : Type} (s : Jumps α) (n : Nat) : α :=
  if n == 0 then s.init else s.vals[n-1]?.getD s.init

def Jumps.get {α : Type} (s : Jumps α) (t : Float) : α :=
  s.mark (s.count t)

/-- Advance an exponential clock in integrated intensity. Carry the unspent
hazard across intervals, including ones with zero rate. An event exactly
at a boundary belongs to the interval starting there. -/
private partial def arrivalsIn {α : Type} [Inhabited α]
    (draw : Float → α → Rng → Option α × Rng) (endT rate t hazard : Float)
    (rng : Rng) (s : Jumps α) : Jumps α × Float × Rng :=
  let available := rate * (endT - t)
  if rate == 0 || t >= endT then (s, hazard, rng)
  else if hazard >= available then (s, hazard - available, rng)
  else
    let event := t + hazard / rate
    if event >= endT then (s, 0, rng)
    else if event == t && hazard > 0 then
      panic! "Event spacing below Float resolution"
    else
      let (v,r) := draw event (s.vals.back?.getD s.init) rng
      let (e,r') := r.nextExp 1
      let next := match v with
        | some value => s.push event value
        | none => s
      arrivalsIn draw endT rate event e r' next

/-- A proposal clock changes rate only at regime boundaries. A rejected
proposal consumes its hazard but adds no jump. -/
private def poisson {α : Type} [Inhabited α] (m : Mesh) (cuts : FloatArray)
    (seed : Rng) (init : α) (rate : Float → Float)
    (draw : Float → α → Rng → Option α × Rng) : Jumps α := Id.run do
  let mut (e,rng) := seed.nextExp 1
  let mut s : Jumps α := { init }
  let mut k := 0
  let mut t := m.start
  let stop := m.atTime m.steps
  while t < stop do
    while k < cuts.size && cuts[k]! ≤ t do k := k + 1
    let endT := if k < cuts.size then min stop cuts[k]! else stop
    let lam := rate t
    unless lam.isFinite && lam >= 0 do panic! "Invalid Poisson intensity"
    let (p,u,r) := arrivalsIn draw endT lam t e rng s
    s := p
    e := u
    rng := r
    t := endT
  return s

def regimes (m : Mesh) (seed : Rng) (rate : Float) : Jumps Nat :=
  poisson m FloatArray.empty seed 0 (fun _ => rate) fun _ n r => (some (n+1), r)

def redraw (m : Mesh) (sw : Jumps Nat) (seed : Rng) (rate : Float → Float) : Jumps Float :=
  let (z,r) := seed.nextExp 1
  poisson m sw.times r z rate fun _ _ rng =>
    let (v,next) := rng.nextExp 1
    (some v,next)

/-- Only accepted arrivals extend the queue. The finish time survives
switches so existing work drains even if the new rate is zero. -/
private def queueFinishes (m : Mesh) (sw : Jumps Nat) (seed : Rng)
    (params : Float → Cox.Regime Float) (load : Float → Float) : Jumps Float :=
  poisson m sw.times seed m.start (fun t => (params t).rate) fun t prev rng =>
    let p := params t
    let rho := load t
    if !(rho >= 0 && rho ≤ p.cap) then panic! "Queue load outside its proposal cap" else
    let (u,r) := rng.nextUniform
    match p.select rho u with
    | none => (none,r)
    | some phase =>
      let (work,r') := r.nextExp (match phase with | .first => p.first | .second => p.second)
      (some (max t prev + work), r')

def queue (m : Mesh) (sw : Jumps Nat) (seed : Rng)
    (params : Float → Cox.Regime Float) (load : Float → Float) : Field :=
  let finish := queueFinishes m sw seed params load
  .path (fun t => max 0 (finish.get t - t))

private def oscillatorSkew (seed : Rng) : Float := skewScaleK (seed.g 0) * seed.g 1

private def bandAmplitude (seed : Rng) : Float := wanderAmpK (seed.g 0)

/-- The same marks as the full oscillator. No path discretization is
needed for an envelope that bounds all times in both bands. -/
private def oscillatorEnvelope (seed : Rng) : Float × Float :=
  (oscillatorSkew seed, bandAmplitude (seed.split 2) + bandAmplitude (seed.split 3))

/-- Moving integral of tanh(OU) on the band's own timescale. The prehistory
has one full window. Linear interpolation of the running trapezoid sum. -/
def band (m : Mesh) (seed : Rng) (slow : Bool) (resolution : Nat) : Field := Id.run do
  let amp := bandAmplitude seed
  let tau := wanderTimeK slow (seed.g 1)
  let n := max 1 resolution
  let h := tau / n.toFloat
  let count := n + natFloor (m.dt*m.steps.toFloat/h) + 2
  let z := ou ⟨m.start-tau,h,count⟩ (seed.split 2) tau
  let mut sums := FloatArray.empty.push 0
  let mut prev := Float.tanh (z (m.start-tau))
  for i in [:count] do
    let next := Float.tanh (z (m.start-tau+(i+1).toFloat*h))
    sums := sums.push (sums[i]! + (prev+next)/2)
    prev := next
  return .path fun t =>
    let x := max 0 ((t-m.start)/h)
    let i := min (count-n-1) (natFloor x)
    let a := sums[i+n]! - sums[i]!
    let b := sums[i+n+1]! - sums[i+1]!
    amp * (a + (b-a)*min 1 (x-i.toFloat)) / n.toFloat

def oscillator (m : Mesh) (seed : Rng) (resolution : Nat) : Field :=
  let skew := oscillatorSkew seed
  let fast := band m (seed.split 2) false resolution
  let slow := band m (seed.split 3) true resolution
  (.path (fun t => skew + fast t + slow t))

structure ClockPath where
  read : Float → Float
  timeAt : Float → Float

/-- Integrate a piecewise constant rate, inverting the same interpolant for
timers and device times. Anchor read(0) at the sampled initial offset. -/
def clockPath (m : Mesh) (raw : Float → Float) (offset : Float) : ClockPath := Id.run do
  let mut acc := FloatArray.empty.push 0
  for i in [:m.steps] do
    let rate := Float.exp (clampLogRateK (raw (m.atTime i)))
    acc := acc.push (acc[i]! + rate*m.dt)
  let read t :=
    let x := (t-m.start)/m.dt
    let i := min (m.steps-1) (natFloor x)
    acc[i]! + (x-i.toFloat)*(acc[i+1]! - acc[i]!)
  let base := offset - read 0
  return ⟨fun t => base + read t, fun x => Id.run do
    let y := x - base
    let mut lo := 0
    let mut hi := m.steps
    for _ in [:m.steps] do
      if lo+1 >= hi then break
      let mid := (lo+hi)/2
      if acc[mid]! ≤ y then lo := mid else hi := mid
    return m.atTime lo + m.dt*(y-acc[lo]!)/(acc[lo+1]! - acc[lo]!)⟩



structure Params (n : Nat) where
  sw : Jumps Nat
  rows : Array (Vector Float n)

instance {n : Nat} : CoeFun (Params n) (fun _ => Float → Fin n → Float) :=
  ⟨fun p t i => p.rows[p.sw.get t]![i]⟩

structure Modulation (n : Nat) where
  paths : Vector Field n

instance {n : Nat} : CoeFun (Modulation n) (fun _ => Fin n → Field) :=
  ⟨fun p i => p.paths[i]⟩

def sampledParams (sw : Jumps Nat) (seed : Rng) (count : Nat) : Params count :=
  let rows := Array.ofFn fun i : Fin (sw.vals.size+1) =>
    Vector.ofFn fun j : Fin count => (seed.split i.val).g j.val
  ⟨sw,rows⟩

/-- A fixed application setting lasts until the next switch. Each mark
selects a new target from the population, independently of the clock. -/
def targetPath (marks : Params 1) : Field :=
  if marks.sw.times.size == 0 then .constant (targetLatencyK marks.rows[0]![0])
  else .path (fun t => targetLatencyK (marks t 0))

@[noinline] def modulation (m : Mesh) (seed : Rng) (law : Unisono.Spec.Scale Float)
    (count : Nat) : Modulation count :=
  let gs := Vector.ofFn fun i : Fin count =>
    let r := seed.split i.val
    ou m (r.split 1) (scaleDrawK law (r.g 0))
  ⟨gs⟩

private def persistent {n : Nat} (p : Params n) (z : Jumps Float)
    (scale vol : Vector Float n → Float) : DelayMark Float where
  regime t := Int.ofNat (p.sw.get t)
  index t := Int.ofNat (z.count t)
  scale k := scale p.rows[k.toNat]!
  volatility k := vol p.rows[k.toNat]!
  value k := z.mark k.toNat

structure HostPath where
  net : Float
  os : Float
  raw : Field
  envelope : Float × Float
  clk : ClockPath
  sw : Jumps Nat
  pauseFinish : Jumps Float
  storm : Field
  coupling : Field
  quietCoupling : Field
  boost : Field
  tx : Field × DelayMark Float
  rx : Field × DelayMark Float
  txNic : Float
  rxNic : Float

/-- Preserve simultaneous FIFO releases in Float. Reconstructing the
finish by adding a rounded residual wait can reverse adjacent events. -/
private def released (finish : Jumps Float) (t : Float) : Float :=
  max t (finish.get t)

def HostPath.pause (host : HostPath) (t : Float) : Float :=
  max 0 (host.pauseFinish.get t - t)

private def hostNet (global : Float) (seed : Rng) := xiNetK global (seed.g 0)

private def hostNic (net : Float) (seed : Rng) : Float × Float :=
  let nic := hostNicScaleK net (seed.g 15)
  let split := seed.g 16
  (txNicBaseK nic split, rxNicBaseK nic split)

private def hostOscillatorSeed (seed : Rng) := seed.split 2

def hostPath (m : Mesh) (resolution : Nat) (global : Float) (seed : Rng) : HostPath :=
  let net := hostNet global seed
  let os := seed.g 1
  let raw := oscillator m (hostOscillatorSeed seed) resolution
  let clk := clockPath m raw.value (hostOffsetScaleK (seed.g 3) * seed.g 4)
  let sw := regimes m (seed.split 5) (swRateHostK (seed.g 6))
  let p := sampledParams sw (seed.split 7) HostDraw.count
  let gp := modulation m (seed.split 8) population.hostModulationTime HostGP.count
  let load t := hostBlockLoadK os net (p t HostDraw.pauseLoad) (p t HostDraw.pauseModulation) (p t HostDraw.stormLoad) (p t HostDraw.stormModulation) (gp HostGP.pause t) (gp HostGP.storm t)
  let pause := queueFinishes m sw (seed.split 9) (fun t =>
    ⟨population.hostLoadCap, hostPauseWeightK (p t HostDraw.pauseMix),
      hostPauseMean1K os (p t HostDraw.pauseFirst), hostPauseMean2K os (p t HostDraw.pauseSecond)⟩)
    (fun t => load t false)
  let storm := queue m sw (seed.split 10) (fun t =>
    ⟨population.hostLoadCap, hostStormWeightK net (p t HostDraw.stormMix),
      hostStormMean1K net (p t HostDraw.stormFirst), hostStormMean2K net (p t HostDraw.stormSecond)⟩)
    (fun t => load t true)
  let jitter (rate amplitude volatility : HostDraw) (modIdx : HostGP) : Field × DelayMark Float :=
    let z := redraw m sw (seed.split (11+modIdx.val)) fun t => txJitRateK net (p t rate)
    let scale (row : Vector Float HostDraw.count) := txJitScaleK net row[amplitude]
    let vol (row : Vector Float HostDraw.count) := jitVolK row[volatility]
    let actual := Field.path fun t =>
      let row := p.rows[sw.get t]!
      scale row * z.get t * Float.exp (vol row * Float.tanh (gp modIdx t))
    (actual, persistent p z scale vol)
  let (tx,rx) := hostNic net seed
  ⟨net,os,raw,oscillatorEnvelope (hostOscillatorSeed seed),clk,sw,pause,storm,
   (.path (fun t => stormCouplingK net (p t HostDraw.stormCoupling) (gp HostGP.storm t))),
   (.path (fun t => stormCouplingK net (p t HostDraw.stormCoupling) 0)),
   (.path (fun t => stormJitterFactorK net (p t HostDraw.stormJitter) (gp HostGP.storm t))),
   jitter HostDraw.txRate HostDraw.txScale HostDraw.txVolatility HostGP.txJitter,
   jitter HostDraw.rxRate HostDraw.rxScale HostDraw.rxVolatility HostGP.rxJitter,tx,rx⟩

structure Channel where
  sw : Jumps Nat
  storm : Field
  gp : Field

def channelPath (m : Mesh) (seed : Rng) : Channel :=
  let xi := seed.g 0
  let sw := regimes m (seed.split 1) (swRateChannelK (seed.g 2))
  let p := sampledParams sw (seed.split 3) ChannelDraw.count
  let gp := ou m (seed.split 4) (scaleDrawK population.channelModulationTime (seed.g 5))
  let storm := queue m sw (seed.split 6) (fun t =>
    ⟨population.channelLoadCap, channelStormWeightK xi (p t ChannelDraw.mixture),
      channelStormMean1K xi (p t ChannelDraw.firstDuration),
      channelStormMean2K xi (p t ChannelDraw.secondDuration)⟩)
    (fun t => channelStormLoadK xi (p t ChannelDraw.load) (p t ChannelDraw.modulation) (gp t))
  ⟨sw,storm,gp⟩

/-- Evaluator-only coordinates. Keep the realized delay separate from
the probability averaged over the uniform and exponential packet draws. -/
structure RetryDraw where
  fail : Float
  slot : Float
  spent : Float
  deriving Inhabited

def RetryDraw.risk (d : RetryDraw) (x : LossInputs Float) (slack : Float) : Float :=
  if x.outage || x.storm then 0 else (1 - x.drop) * retryDelayMass d.fail d.slot slack

structure PacketDraw where
  retry : RetryDraw
  inputs : LossInputs Float
  outcome : Except Loss Float
  timelyMass : (Float → Bool) → Float

structure LinkPath where
  sw : Jumps Nat
  base : Float
  earliest : Float → Float → Float
  reach : Float → Float → Nat → PacketDraw
  /-- Offline queue check at an unpaused sender's capture callback. -/
  busyAtSender : Float → Bool
  stallAtRelease : Float → Bool

private structure Propagation where
  rtt : Float
  spread : Float
  split : Float

private def propagation (wn : Float) (pair : Rng) : Propagation :=
  let xi := pair.g 0
  let spread := splitSpreadK wn xi (pair.g 1)
  ⟨baseRttK wn xi (pair.g 3), spread, spread * pair.g 2⟩

private def Propagation.base (p : Propagation) (forward : Bool) : Float :=
  p.rtt * sigmoidK (if forward then p.split else -p.split)

private def directedSeed {H : Nat} (seed : Rng) (i j : Fin H) : Rng :=
  (seed.split 5).split (i.val*H + j.val)

private def linkRegimes (m : Mesh) (seed : Rng) :=
  regimes m (seed.split 0) (swRateLinkK (seed.g 1))

private def beaconDraw (sw : Jumps Nat) (seed : Rng) : Float × Params 1 :=
  (beaconPeriodK (seed.g 9), sampledParams sw (seed.split 11) 1)

/-- Largest buffering allowance in a deterministic window. The phase
can reduce the actual delay. Switches do not redraw the period. -/
private def beaconPeak (seed : Rng) (score width : Float) : Float :=
  let (period,marks) := beaconDraw (linkRegimes ⟨0,width,1⟩ seed) seed
  period * marks.rows.foldl (fun m row => max m (beaconAmpK score row[0])) 0

/-- Pair draws and pair modulation use an unordered key. The two directed
links have separate queues, switch clocks, jitter and packet coordinates. -/
def linkPath (m : Mesh) (src dst : HostPath) (ch : Channel) (pair seed : Rng)
    (forward : Bool) : LinkPath :=
  let wn := max src.net dst.net
  let xi := pair.g 0
  let base := (propagation wn pair).base forward
  let shared := ou m (pair.split 4) (pairTimeK (pair.g 5))
  let sw := linkRegimes m seed
  let p := sampledParams sw (seed.split 2) LinkDraw.count
  let gp := modulation m (seed.split 3) population.linkModulationTime LinkGP.count
  let load t := linkBlockLoadK wn (p t LinkDraw.pauseLoad) (p t LinkDraw.pauseModulation) (p t LinkDraw.outageLoad) (p t LinkDraw.outageModulation) (gp LinkGP.pause t) (gp LinkGP.outage t)
  let pause := queue m sw (seed.split 4) (fun t =>
    ⟨population.linkLoadCap, linkPauseWeightK (p t LinkDraw.pauseMix),
      linkPauseMean1K wn (p t LinkDraw.pauseFirst), linkPauseMean2K wn (p t LinkDraw.pauseSecond)⟩)
    (fun t => load t false)
  let outage := queue m sw (seed.split 5) (fun t =>
    ⟨population.linkLoadCap, outageWeightK wn (p t LinkDraw.outageMix),
      outageMean1K wn (p t LinkDraw.outageFirst), outageMean2K wn (p t LinkDraw.outageSecond)⟩)
    (fun t => load t true)
  let loss := queue m sw (seed.split 6) (fun t =>
    ⟨population.lossLoadCap, stormLossWeightK (p t LinkDraw.lossMix),
      stormLossMean1K (p t LinkDraw.lossFirst), stormLossMean2K (p t LinkDraw.lossSecond)⟩)
    (fun t => stormLossLoadK wn (p t LinkDraw.lossLoad) (p t LinkDraw.lossModulation) (gp LinkGP.loss t))
  let mac := sampledParams sw (seed.split 7) StallDraw.count
  let holLoad t := macHolLoadK wn (mac t StallDraw.load)
  let hol := queue m sw (seed.split 8) (fun t =>
    Cox.single (holLoad t) (macHolMeanK (mac t StallDraw.duration))) holLoad
  let (period,beacon) := beaconDraw sw seed
  let phase := (seed.split 10).nextUniform.1
  let beaconWait (h : Float) :=
    beaconAmpK wn (beacon h 0) * period * (1 - WorldScalar.fract (h/period + phase))
  let jump := redraw m sw (seed.split 12) fun t => routeJumpRateK (p t LinkDraw.routeRate)
  let own := redraw m sw (seed.split 13) fun t => ownJitRateK wn (p t LinkDraw.jitterRate)
  let delays : PathDelays Float := ⟨src.tx.2,
    persistent p jump (fun row => dynBaseJmpScaleK wn row[LinkDraw.routeJump]) (fun _ => 0),
    persistent p own (fun row => ownJitScaleK wn row[LinkDraw.jitterScale]) (fun row => jitVolK row[LinkDraw.jitterVolatility]), dst.rx.2⟩
  let packets := seed.split 14
  let reach (s channelBase : Float) (q : Nat) : PacketDraw := Id.run do
    let lv := released src.pauseFinish s
    let rel := lv + pause lv
    let ct := lv + channelBase
    let sb := src.storm lv
    let cb := ch.storm ct
    let boost := (if sb > 0 then 1.0 else 0.0) + (if cb > 0 then 1.0 else 0.0)
    let fail := macFailProbK wn (p rel LinkDraw.failure) (gp LinkGP.failureAndDrop rel) (ch.gp ct) boost
    let quiet := if boost == 0 then fail else macFailProbK wn (p rel LinkDraw.failure) (gp LinkGP.failureAndDrop rel) (ch.gp ct) 0
    let (u,r) := (packets.split q).nextUniform
    let (drop,r) := r.nextUniform
    let x : LossInputs Float := ⟨outage rel > 0, boost > 0 && loss lv > 0,
      macExhaustionK fail, dropProbK wn (p rel LinkDraw.drop) (p rel LinkDraw.dropModulation) (gp LinkGP.failureAndDrop rel), macExhaustionK quiet⟩
    if x.outage then return ⟨default,x,.error .outage,fun _ => 0⟩
    if x.storm then return ⟨default,x,.error .storm,fun _ => 0⟩
    let h := rel + hol rel
    let dyn := dynBasePairAmpK wn (p rel LinkDraw.pairWander) * unitModK (shared ct) +
      dynBaseDirAmpK wn xi (p rel LinkDraw.directionWander) * unitModK (gp LinkGP.direction rel) + dynBaseJmpScaleK wn (p rel LinkDraw.routeJump) * jump.get rel
    let scale := 1 + (if sb > 0 then src.boost lv else 0) +
      (if cb > 0 then channelJitterFactorK wn (p rel LinkDraw.channelJitter) (ch.gp ct) else 0)
    let slot := macRetrySlotK wn (p rel LinkDraw.retrySlot)
    let (retry,r) := r.nextExp slot
    let ownJ := ownJitScaleK wn (p rel LinkDraw.jitterScale) * Float.exp (jitVolK (p rel LinkDraw.jitterVolatility)*Float.tanh (gp LinkGP.jitter rel)) * own.get rel
    let pktJ := (r.nextExp (pktJitScaleK wn (p rel LinkDraw.packetScale))).1 *
      Float.exp (jitVolK (p rel LinkDraw.packetVolatility)*Float.tanh (gp LinkGP.packet rel))
    let start := h + beaconWait h + src.txNic + src.coupling lv * sb +
      channelCouplingK wn (p rel LinkDraw.channelCoupling) (ch.gp ct) * cb + src.tx.1 lv + base + dyn
    let reaches (m : Float) :=
      let arrival := start + macRetryBackoffK fail m * retry + scale * ownJ + pktJ
      arrival + dst.rxNic + dst.rx.1 arrival
    let outcome := match x.sample u drop with
      | some why => .error why
      | none => .ok (reaches u)
    return ⟨⟨fail,slot,macRetryBackoffK fail u * retry⟩,x,outcome,fun timely => retryMass fail x.drop fun m =>
      let t := reaches m
      timely (released dst.pauseFinish t)⟩
  -- Use the existing mesh length as a finite witness for the supremum.
  -- Keep the first pass too. A later check can cross a beacon redraw.
  let earliest (channelBase t : Float) :=
    let storm := stormTransmit src.storm ch.storm channelBase
      (fun t => Int.ofNat (src.sw.get t)) (fun t => Int.ofNat (sw.get t))
      src.quietCoupling (fun t => channelCouplingK wn (p t LinkDraw.channelCoupling) 0)
    let bound (n : Nat) := readyAfter delays n src.pause
      (stormRelease loss src.storm ch.storm channelBase) pause outage hol
      (beaconRelease (fun x => Int.ofNat (sw.get x)) beaconWait) dst.pause storm base src.txNic dst.rxNic t
    max (bound 0) (bound m.steps)
  -- At the sender, channel time equals release from the host queue.
  let busyAtSender t := pause t > 0 || outage t > 0 || src.storm t > 0 || ch.storm t > 0
  ⟨sw,base,earliest,reach,busyAtSender,fun t => decide (0 < hol t)⟩

/-- Device timeline with a linear interpolant per hardware block. -/
structure Timeline where
  block : Nat
  starts : FloatArray
  deriving Inhabited

@[inline] def Timeline.time (d : Timeline) (k : Nat) : Float :=
  let i := k / d.block
  let t := d.starts[i]!
  t + (k % d.block).toFloat * ((d.starts[i+1]! - t) / d.block.toFloat)

structure Callback where
  atT : Float
  report : Float
  outlier : Bool
  /-- Offline only. A callback that waited for the host is already charged. -/
  paused : Bool
  deriving Inhabited

structure Device where
  line : Timeline
  callbacks : Array Callback
  deriving Inhabited

def Device.kept (d : Device) (buffer b : Nat) : Bool :=
  d.callbacks[b]!.atT < d.line.time ((b+buffer)*d.line.block)

def devicePath (m : Mesh) (resolution : Nat) (seed : Rng) (host : HostPath)
    (rate : Float) (block : Nat) (start stop lead : Float) (capture : Bool) : Device := Id.run do
  let own := oscillator m (seed.split 0) resolution
  let a := sigmoidK (population.deviceCouplingWidth * seed.g 1)
  let dev := clockPath m (fun t => a * host.raw t + (1-a) * own t) 0
  let p := sampledParams host.sw (seed.split 2) DeviceDraw.count
  let bias := sampledParams host.sw (seed.split 3) BiasDraw.count
  let biasLoad t := devBiasLoadK host.os (bias t BiasDraw.load)
  let episode := queue m host.sw (seed.split 4) (fun t =>
    Cox.single (biasLoad t) (devBiasMeanK (bias t BiasDraw.duration))) biasLoad
  let gp := modulation m (seed.split 5) population.deviceModulationTime DeviceGP.count
  let err := ou m (seed.split 6) (devRepTimeK (seed.g 7))
  let quant := devQuantStepK (seed.g 8)
  let phase := (seed.split 9).nextUniform.1
  let shift := dev.read start
  let time k := dev.timeAt (shift + (k : Nat).toFloat / rate)
  let count := natFloor ((dev.read stop - shift) * rate / block.toFloat) + 2
  let mut starts := FloatArray.empty
  let mut calls := #[]
  let mut fifo := m.start
  for i in [:count] do
    let t := time (i*block)
    starts := starts.push t
    let req := if capture then time ((i+1)*block-1)
      else dev.timeAt (shift + (i*block).toFloat / rate - lead)
    let rng := (seed.split 10).split i
    let (jit,r) := rng.nextExp (devCbScaleK host.os (p req DeviceDraw.callbackScale))
    let q := max fifo (req + jit * Float.exp (jitVolK (p req DeviceDraw.callbackVolatility)*Float.tanh (gp DeviceGP.callback req)))
    fifo := q
    let delivery := released host.pauseFinish q
    let wait := delivery - q
    let (u,r) := r.nextUniform
    let bad := u < devOutProbK host.os (p t DeviceDraw.outlierProbability) (gp DeviceGP.outlier t)
    let report := host.clk.read t +
      devRepStdK (p t DeviceDraw.reportScale)*Float.exp (jitVolK (p t DeviceDraw.reportVolatility)*Float.tanh (gp DeviceGP.report t))*err t +
      quant * (WorldScalar.fract (t/quant + phase) - 0.5) +
      (if bad then devOutAmpK (p t DeviceDraw.outlierSize) * r.nextNormal.1 else 0) +
      devPBiasK host.os (p t DeviceDraw.pauseBiasScale) (p t DeviceDraw.pauseBiasSign) * wait +
      (if episode t > 0 then (if bias t BiasDraw.sign ≥ 0 then 1 else -1) * devBiasAmpK (bias t BiasDraw.magnitude) else 0)
    calls := calls.push (⟨delivery,report,bad,decide (0 < wait)⟩ : Callback)
  starts := starts.push (time (count*block))
  return ⟨⟨block,starts⟩, calls⟩

structure Window where
  warm : Float
  stop : Float
  drain : Float
  deriving Inhabited

/-- With no discarded warm-up, use the same prefix as World.accruedOutputs.
Playback devices can start before source frame zero. -/
def Window.inside (w : Window) (t : Float) : Bool :=
  (w.warm == 0 || w.warm ≤ t) && t < w.stop

/-- Keep capture block zero on a full prefix, even when the capture
device starts before the time origin. -/
def Window.firstScoredBlock (w : Window) (cap : Timeline) : Nat := Id.run do
  if w.warm == 0 then return 0
  let mut start := 0
  while start+1 < cap.starts.size && cap.starts[start]! < w.warm do start := start+1
  return start

/-- Callback data for the offline audit. The last two fields are
analysis inputs. Neither is passed to the running receiver. -/
private structure LatencyInput where
  sp : Float × Float
  ref : Option (Nat × Float × Float)
  adjustment : Float × Float
  orig : Float
  requestOffset : Float
  drift : Float
  deriving Inhabited

/-- Playback is stored by output index. Negative values denote silence.
First-cover times are stored by source index, with NaN denoting no cover. -/
structure SpeakerScore where
  first : FloatArray := FloatArray.empty
  rough : Float := 0
  muted : Nat := 0
  muteRuns : Nat := 0
  longestMute : Nat := 0
  skipped : Nat := 0
  breaks : Nat := 0
  exitBreak : Bool := false
  pendingRough : Bool := false
  coveredSeconds : Float := 0
  heardFrames : Nat := 0
  probeEnergy : Float := 0
  receiverEnergy : Float := 0
  excessEnergy : Float := 0
  senderEnergy : Float := 0
  atCeiling : Float := 0
  delay : FloatArray := FloatArray.empty
  uncertainty : FloatArray := FloatArray.empty
  resumeClock : Float := 0
  resumeLatency : Float := 0
  resumeLimit : Nat := 0
  carry : Nat := 0
  validResume : Bool := true
  prefixMissed : Nat := 0
  prefixSkipped : Nat := 0
  prefixLast : Float := -1
  -- A continuous step before stop set a new record and crossed this frame.
  ground : ByteArray := ByteArray.empty
  frontier : Nat := 0
  -- Indexed by source frame, for the joint clock calculation only.
  directedAt : FloatArray := FloatArray.empty
  pathEnergy : Float := 0
  adjustedDelay : FloatArray := FloatArray.empty
  adjustedUncertainty : FloatArray := FloatArray.empty
  requestDelay : FloatArray := FloatArray.empty
  requestUncertainty : FloatArray := FloatArray.empty
  deriving Inhabited

def SpeakerScore.crossed (s : SpeakerScore) (n : Nat) : Bool :=
  n < s.ground.size && s.ground[n]! != 0

def scoreSpeaker (rate : Float) (cap out : Timeline) (ys : FloatArray) (w : Window)
    (radii : FloatArray := FloatArray.empty)
    (inputs : Array LatencyInput := #[]) (senderRadii : FloatArray := FloatArray.empty)
    (ceiling : Float := 0) (directed : FloatArray := FloatArray.empty)
    (path : Float := 0) : SpeakerScore := Id.run do
  let mut first := FloatArray.empty
  let mut coveredSeconds := 0.0
  let mut heardFrames := 0
  let mut probeEnergy := 0.0
  let mut receiverEnergy := 0.0
  let mut excessEnergy := 0.0
  let mut directedAt := FloatArray.empty
  let mut senderEnergy := 0.0
  let mut atCeiling := 0.0
  let mut delay := FloatArray.empty
  let mut uncertainty := FloatArray.empty
  let mut adjustedDelay := FloatArray.empty
  let mut adjustedUncertainty := FloatArray.empty
  let mut requestDelay := FloatArray.empty
  let mut requestUncertainty := FloatArray.empty
  let mut rough := 0.0
  let mut muted := 0
  let mut muteRuns := 0
  let mut longestMute := 0
  let mut inWindowGap := 0
  let mut skipped := 0
  let mut prefixMissed := 0
  let mut prefixSkipped := 0
  let mut prefixLast := -1.0
  let mut record := 0.0
  let mut ground := ByteArray.empty
  let mut clock := 0.0
  let mut drop := 0.0
  let mut capSum := 0
  let mut valid := true
  let mut carry := 0
  let mut priorGap := 0
  let mut completed := 0
  let mut breaks := 0
  let mut exitBreak := false
  let mut last := -1.0
  let mut gap := 0
  let mut charged := false
  let mut v := 0.0
  let mut mid := 0.0
  for k in [:ys.size] do
    let t := out.time k
    if t >= w.stop+w.drain then break
    let y := ys[k]!
    let inside := w.inside t
    if y < 0 then
      if t < w.stop then prefixMissed := prefixMissed + 1
      -- Count contiguous muted output slots intersecting the scoring window.
      -- The resume accounting below needs the full gap, including warm-up.
      if inside then
        if inWindowGap == 0 then muteRuns := muteRuns+1
        inWindowGap := inWindowGap+1
        longestMute := max longestMute inWindowGap
        muted := muted+1
      else if t < w.warm then priorGap := priorGap+1
      gap := gap+1
      continue
    inWindowGap := 0
    let extra := if last ≥ 0 then extraMissed last y gap else 0
    if t < w.stop then
      prefixMissed := prefixMissed + extra
      prefixSkipped := prefixSkipped + extra
      prefixLast := y
    if inside && last ≥ 0 then
      skipped := skipped + extra
      if gap > 0 then
        let drift : Float := resumeDrift gap
        let latency := resumeDrop rate cap.time last y (out.time (k-gap-1)) t
        let limit := resumeCap drift latency
        valid := valid && last < y && latency.isFinite && extra ≤ limit
        completed := completed + gap
        clock := clock + drift
        drop := drop + latency
        capSum := capSum + limit
        -- An interval starting before warm-up is charged at its right endpoint.
        carry := carry + priorGap
      else
        valid := valid && continuous last y && extra == 0
    priorGap := 0
    last := y
    record := max record y
    gap := 0
    if k+1 >= ys.size then break
    let z := ys[k+1]!
    if !continuous y z then
      if inside then
        breaks := breaks+1
        -- The boundary count bounds roughness across restarts, including the drain.
        exitBreak := !w.inside (out.time (k+1))
      continue
    let u := out.time (k+1)
    if u >= w.stop+w.drain then break
    let v' := speed cap.time y z t u
    let mid' := (t+u)/2
    if charged then rough := rough + roughness v v' mid mid'
    charged := inside
    v := v'
    mid := mid'
    -- At most two integer frames lie in a continuous step, including endpoints.
    let n0 := natFloor (Float.ceil y)
    for n in [n0:natFloor z + 1] do
      if u < w.stop && record < n.toFloat then
        while ground.size < n do ground := ground.push 0
        ground := ground.push 1
      while first.size ≤ n do first := first.push (0/0)
      if first[n]!.isNaN then
        first := first.set! n (interpolate y z t u n)
        if !inputs.isEmpty then
          let b := (k+1)/out.block
          let arg := inputs[b]!
          let lat := match arg.ref with
            | some (ref, stamp, _) => Readout.delay rate arg.sp ref stamp (k+1) z
            | none => 0/0
          while delay.size ≤ n do
            delay := delay.push (0/0)
            uncertainty := uncertainty.push (0/0)
            adjustedDelay := adjustedDelay.push (0/0)
            adjustedUncertainty := adjustedUncertainty.push (0/0)
            requestDelay := requestDelay.push (0/0)
            requestUncertainty := requestUncertainty.push (0/0)
          let atRequest := lat + Readout.requestShift rate (k+1) arg.sp arg.orig arg.requestOffset
          requestDelay := requestDelay.set! n atRequest
          requestUncertainty := requestUncertainty.set! n (Readout.uncertainty rate atRequest arg.drift)
          let z := lat + arg.adjustment.1
          adjustedDelay := adjustedDelay.set! n z
          adjustedUncertainty := adjustedUncertainty.set! n (Readout.uncertainty rate z arg.adjustment.2)
          delay := delay.set! n lat
          uncertainty := uncertainty.set! n (Readout.uncertainty rate lat radii[b]!)
        -- Charge the same capture interval once as in World.accruedFrames.
        let start := cap.time n
        if w.inside start then
          let dt := cap.time (n+1) - start
          coveredSeconds := coveredSeconds + dt
          heardFrames := heardFrames + 1
          if 0 < radii.size then
            probeEnergy := probeEnergy + dt * ProbeBand.energy
              radii[k/out.block]! radii[(k+1)/out.block]!
          if 0 < directed.size then
            let energy := ProbeBand.energy directed[k/out.block]! directed[(k+1)/out.block]!
            while directedAt.size ≤ n do directedAt := directedAt.push 0
            directedAt := directedAt.set! n energy
            receiverEnergy := receiverEnergy + dt * energy
            excessEnergy := excessEnergy + dt * ProbeGrid.uncoveredEnergy energy path
          if 0 < senderRadii.size then
            let l := senderRadii[k/out.block]!
            let h := senderRadii[(k+1)/out.block]!
            senderEnergy := senderEnergy + dt * ProbeBand.energy l h
            if 0 < ceiling && ceiling ≤ max l h then atCeiling := atCeiling + dt
  -- Check the integer counting lemma before scaling by clockExcess.
  -- Each completed gap has at least one mute to pay for its last step.
  return ⟨first,rough,muted,muteRuns,longestMute,skipped,breaks,exitBreak,charged,coveredSeconds,heardFrames,probeEnergy,
    receiverEnergy,excessEnergy,senderEnergy,atCeiling,delay,uncertainty,clock,drop,capSum,carry,
    valid && completed ≤ muted + carry,prefixMissed,prefixSkipped,prefixLast,ground,frameFrontier last,
    directedAt,path,adjustedDelay,adjustedUncertainty,requestDelay,requestUncertainty⟩

/-- Whole-frame check of the source advance inequality, including
warm-up and excluding the drain. A restart can use an arbitrarily
large jump when there is enough source material. -/
def SpeakerScore.restartFits (s : SpeakerScore) (u : Float) (slots : Nat) : Bool :=
  let plays := slots - (s.prefixMissed - s.prefixSkipped)
  let advance := s.prefixSkipped.toFloat + (plays - 1).toFloat * (1-u)
  s.prefixSkipped ≤ s.prefixMissed && s.prefixMissed - s.prefixSkipped ≤ slots &&
    (if plays == 0 then s.prefixSkipped == 0 && s.prefixLast < 0
     else s.prefixLast ≥ 0 && advance < (natFloor s.prefixLast + 1).toFloat)


def Timeline.before (d : Timeline) (stop : Float) : Nat := Id.run do
  let mut lo := 0
  let mut hi := (d.starts.size - 1)*d.block
  while lo < hi do
    let mid := (lo+hi)/2
    if d.time mid < stop then lo := mid+1 else hi := mid
  return lo

/-- Upper count of scored frames on this speaker whose first play
time could still change. Gaps behind the last position stay gaps. -/
def SpeakerScore.pendingFrames (s : SpeakerScore) (cap : Timeline) (w : Window) : Nat :=
  let start := if w.warm == 0 then 0 else cap.before w.warm
  let covered := s.frontier < s.first.size && !s.first[s.frontier]!.isNaN
  cap.before w.stop - max start (s.frontier + covered.toNat)

structure Measured where
  costs : CostVec Float
  muted : Float
  skipped : Float
  resumeClock : Float
  resumeLatency : Float
  resumeLimit : Float
  carry : Float
  pending : Nat
  pendingFrames : Nat
  staticSync : Float
  residualSync : Float
  coverage : Float
  pairSeconds : Float
  maxSeparation : Float
  readout : Float × Float × Float
  -- Sync uncertainty weighted by the fraction of speakers covering each frame together.
  sharedSpread : Float
  -- The smaller spread on each frame, and relative error using only
  -- the midpoint adjustment, on the original playback throughout.
  refinedSpread : Float
  -- Combined receiver charge at the weights used for this run.
  jointReading : Float
  -- Same control decisions, scored against signed offset errors at request time.
  requestReading : Float
  -- Pair error relative to the local forecasts, signed interaction and resulting spread.
  requestParts : Float × Float × Float
  adjustedError : Float
  -- Offline only. The receiver never sees the physical crossing time.
  matched : Float × Float × Float
  errorSq : Float
  estimateSpreadSq : Float
  -- Squared differences of local estimates, relative error and signed interaction.
  pairParts : Float × Float × Float
  -- Duration-weighted receiver energy and its excess over shared path credit.
  sharedClock : Float × Float
  -- Same-frame caps before and after pooling the guarded path allowance.
  guardedClock : Float × Float

/-- Undo the objective's R² normalization and divide by the duration
of pairs actually playing the same source frames. Silence has no RMS. -/
def Measured.pairRms (m : Measured) (n : Nat) (duration : Float) : Option Float :=
  if m.pairSeconds > 0 then
    some (n.toFloat * Float.sqrt (m.costs.sync * duration / m.pairSeconds))
  else none

/-- Offline path allowance from the same deadlines as the prior calculation. -/
structure GuardBudget where
  tolerance : Float
  floor : Float
  paid : Float

/-- Keep the old paired receiver cap and its refinement on the same frames.
The sender can reduce both further. A single listener pays no sync excess. -/
private def guardedReceiver (budget : GuardBudget) (speakers : Array SpeakerScore)
    (n count : Nat) : Float × Float := Id.run do
  if count < 2 then return (0,0)
  let q := ProbeGrid.syncShare speakers.size count
  let mut used := 0.0
  let mut paired := 0.0
  for speaker in speakers do
    let v := if n < speaker.directedAt.size then speaker.directedAt[n]! else 0.0
    used := used + ProbeGrid.guardUsage budget.tolerance q v
    paired := paired + ProbeGrid.uncoveredEnergy v speaker.pathEnergy
  let excess := ProbeGrid.guardExcess budget.tolerance budget.floor used budget.paid
  return (paired, min paired excess)

/-- Each listener's two local intervals constrain one delay for all
three terms. Keep the old bound when different pairs demand incompatible
endpoints. Both totals include the duration of the same source frame. -/
private def jointReadingPrice (c : EvalWeights Float) (a b goal spread delay tracking : Float)
    (raw adjusted : Array (Option (Float × Float))) (duration : Float := 1) : Float := Id.run do
  let r := raw.size
  let (s,l,t) := Readout.readingCharges c a b spread delay tracking
  let separate := (s+l+t) / r.toFloat
  if r ≤ 1 then return separate
  let price := Readout.pairPrice c a b r
  let ranges := raw.mapIdx fun i x => x.map fun z =>
    Readout.delayRange z (adjusted[i]!.getD z)
  let mut cost := 0.0
  for j in [:r] do
    for i in [:j] do
      cost := cost + price.worst goal ranges[i]! ranges[j]!
  return min separate (duration * cost)

def scoreTrace (cap : Timeline) (target : Field) (speakers : Array SpeakerScore)
    (w : Window) (offsets : Array Float) (budget : Option GuardBudget := none)
    (price : Option (EvalWeights Float × Float × Float) := none) : Measured := Id.run do
  let mut propagation := 0.0
  let mut residual := 0.0
  let mut sync := 0.0
  let mut lat := 0.0
  let mut trk := 0.0
  let mut pairSeconds := 0.0
  let mut maxSeparation := 0.0
  let mut spread := 0.0
  let mut delay := 0.0
  let mut tracking := 0.0
  let mut matchedSync := 0.0
  let mut matchedLatency := 0.0
  let mut matchedTracking := 0.0
  let mut errorSq := 0.0
  let mut estimateSpreadSq := 0.0
  let mut sharedSpread := 0.0
  let mut refinedSpread := 0.0
  let mut jointReading := 0.0
  let mut requestReading := 0.0
  let mut requestError := 0.0
  let mut requestCross := 0.0
  let mut requestSpread := 0.0
  let mut adjustedError := 0.0
  let mut pairControl := 0.0
  let mut pairError := 0.0
  let mut interaction := 0.0
  let mut sharedEnergy := 0.0
  let mut sharedExcess := 0.0
  let mut paired := 0.0
  let mut guarded := 0.0
  let clockAudit := speakers.any fun s => 0 < s.directedAt.size
  let audit := speakers.any fun s => 0 < s.delay.size
  let endFrame := speakers.foldl (fun n s => max n s.first.size) 0
  for n in [:endFrame] do
    let t := cap.time n
    if t >= w.stop then break
    if !w.inside t then continue
    let times := speakers.map fun s =>
      if n < s.first.size && !s.first[n]!.isNaN then some s.first[n]! else none
    let duration := cap.time (n+1) - t
    let goal := target t
    let (s,l,e) := frameCosts times t goal duration
    let mut frameSpread := 0.0
    let mut adjustedSpread := 0.0
    if audit then
      let samples := times.mapIdx fun i x =>
        x.map fun _ => (speakers[i]!.delay[n]!, speakers[i]!.uncertainty[n]!)
      let adjusted := times.mapIdx fun i x =>
        x.map fun _ => (speakers[i]!.adjustedDelay[n]!, speakers[i]!.adjustedUncertainty[n]!)
      let ref := Readout.center adjusted.toList
      for i in [:times.size] do
        if let some x := times[i]! then
          adjustedSpread := adjustedSpread + duration * square (Readout.widths ref goal adjusted[i]!).1
          for j in [:i] do
            if let some y := times[j]! then
              let (a,b,c) := Readout.pairParts (x-y) (speakers[i]!.delay[n]! - speakers[j]!.delay[n]!)
              pairControl := pairControl + duration*a
              pairError := pairError + duration*b
              interaction := interaction + duration*c
              let z := speakers[i]!.adjustedDelay[n]! - speakers[j]!.adjustedDelay[n]!
              adjustedError := adjustedError + duration * square (x-y-z)
              let gap := speakers[i]!.requestDelay[n]! - speakers[j]!.requestDelay[n]!
              let (_,err,cross) := Readout.pairParts gap (speakers[i]!.delay[n]! - speakers[j]!.delay[n]!)
              requestError := requestError + duration * err
              requestCross := requestCross + duration * cross
              requestSpread := requestSpread + duration * square gap
      let mut frameDelay := 0.0
      let mut frameTracking := 0.0
      let mid := Readout.center samples.toList
      for x in samples, time in times do
        if let (some (z,_), some arrival) := (x,time) then
          let err := (arrival - t - z).abs
          let (ds,dl,de) := Readout.widths mid goal (some (z,err))
          matchedSync := matchedSync + duration * square ds
          matchedLatency := matchedLatency + duration * dl
          matchedTracking := matchedTracking + duration * square de
          errorSq := errorSq + duration * square err
          estimateSpreadSq := estimateSpreadSq + duration * square (z-mid)
        let (ds,dl,de) := Readout.widths mid goal x
        let part := duration * square ds
        spread := spread + part
        frameSpread := frameSpread + part
        delay := delay + duration * dl
        tracking := tracking + duration * square de
        frameDelay := frameDelay + duration * dl
        frameTracking := frameTracking + duration * square de
      if let some (weights,a,b) := price then
        let heard := times.foldl (fun n x => if x.isSome then n + 1 else n) 0
        let shared := ProbeGrid.syncShare speakers.size heard * min frameSpread adjustedSpread
        let previous := jointReadingPrice weights a b goal
          shared frameDelay frameTracking samples adjusted duration
        let atRequest := times.mapIdx fun i x =>
          x.map fun _ => (speakers[i]!.requestDelay[n]!, speakers[i]!.requestUncertainty[n]!)
        let corrected := jointReadingPrice weights a b goal
          shared frameDelay frameTracking samples atRequest duration
        jointReading := jointReading + previous
        requestReading := requestReading + min previous corrected
    if speakers.size > 1 then
      let mut count := 0
      let mut first := 0.0
      let mut last := 0.0
      let mut energy := 0.0
      let mut path := 0.0
      for x in times, speaker in speakers do
        if let some value := x then
          if clockAudit then
            energy := energy + speaker.directedAt[n]!
            path := path + speaker.pathEnergy
          first := if count == 0 then value else min first value
          last := if count == 0 then value else max last value
          pairSeconds := pairSeconds + count.toFloat*duration
          count := count + 1
      if count > 1 then maxSeparation := max maxSeparation (last-first)
      let share := ProbeGrid.syncShare speakers.size count
      sharedSpread := sharedSpread + share * frameSpread
      refinedSpread := refinedSpread + share * min frameSpread adjustedSpread
      if clockAudit then
        sharedEnergy := sharedEnergy + duration * (ProbeGrid.syncShare speakers.size count * energy)
        sharedExcess := sharedExcess + duration * ProbeGrid.sharedExcess speakers.size count energy path
        if let some b := budget then
          let (a,v) := guardedReceiver b speakers n count
          paired := paired + duration * a
          guarded := guarded + duration * v
    -- Use exactly the same jointly played frames for all three measurements.
    let static := times.mapIdx fun i x => x.map fun _ => offsets[i]!
    let rest := times.mapIdx fun i x => x.map fun v => v - offsets[i]!
    propagation := propagation + (frameCosts static 0 0 duration).1
    residual := residual + (frameCosts rest 0 0 duration).1
    sync := sync+s
    lat := lat+l
    trk := trk+e
  let dt := w.stop - w.warm
  let denom := dt * speakers.size.toFloat
  let avg (f : SpeakerScore → Float) := (speakers.foldl (fun a s => a+f s) 0) / denom
  let mute := avg (fun s => s.muted.toFloat)
  let skip := avg (fun s => s.skipped.toFloat)
  let costs := ⟨sync/dt,lat/dt,trk/dt,avg (·.rough),mute+skip⟩
  return ⟨costs,mute,skip,avg (·.resumeClock),avg (·.resumeLatency),
    avg (fun s => s.resumeLimit.toFloat),avg (fun s => s.carry.toFloat),(speakers.filter (·.pendingRough)).size,
    speakers.foldl (fun total s => total + s.pendingFrames cap w) 0,propagation/dt,residual/dt,
    avg (·.coveredSeconds), pairSeconds, maxSeparation,
    (spread/denom, delay/denom, tracking/denom), sharedSpread/denom,
    refinedSpread/denom, jointReading/dt, requestReading/dt,
    (requestError/denom/speakers.size.toFloat,requestCross/denom/speakers.size.toFloat,
      requestSpread/denom/speakers.size.toFloat), adjustedError/denom/speakers.size.toFloat,
    (matchedSync/denom, matchedLatency/denom, matchedTracking/denom),
    errorSq/denom, estimateSpreadSq/denom,
    (pairControl/denom/speakers.size.toFloat,pairError/denom/speakers.size.toFloat,
      interaction/denom/speakers.size.toFloat),(sharedEnergy/denom,sharedExcess/denom),
    (paired/denom,guarded/denom)⟩

variable {H R : Nat}

structure Sample (H R : Nat) where
  hosts : Vector HostPath H
  links : Vector (Vector (Option LinkPath) H) H
  cap : Device
  outs : Vector Device R
  target : Field
  switches : Nat
  maxNet : Float
  weight : Float

/-- The channel is timed at the sender. Only distinct hosts have a propagation path. -/
def Sample.channelBase (world : Sample H R) (h sender : Fin H) : Float :=
  (world.links[h][sender].map (·.base)).getD 0

def Sample.earliest (world : Sample H R) (sender dst : Fin H) : Float → Float :=
  (world.links[sender][dst].map (·.earliest (world.channelBase sender sender))).getD id

def changes (sw : Jumps Nat) (w : Window) := sw.get w.stop - sw.get w.warm

/-- Optional importance sampling for the network tail. Draw the global Gaussian
from an equal mixture of N(0,1) and N(shift,1). The likelihood ratio is
bounded by two. Other coordinates retain their original joint distribution.
Only the evaluator sees the weight. Zero shift gives ordinary Monte Carlo. -/
def networkDraw (seed : Rng) (shift : Float) : Float × Float :=
  let tilted := (seed.split 11).nextUniform.1 < 0.5
  let x := seed.g 1 + (if tilted then shift else 0)
  (x, 2 / (1 + Float.exp (shift*x - shift*shift/2)))

private def hostSeed (seed : Rng) (i : Fin H) := (seed.split 2).split i.val

private def pairSeed (seed : Rng) (i j : Fin H) :=
  (seed.split 4).split (min i.val j.val * H + max i.val j.val)

private structure PropagationSample where
  score : Float
  offset : Float
  charge : Float
  nic : Float
  inverseSq : Float
  driftRisk : Bool
  beacon : Float
  forward : Float
  deriving BEq

/-- Marginalize unused dynamic coordinates to measure the same all-pairs term
on many more draws. Repeated speakers on a host get the same offset. -/
private def propagationDraw (cfg : AlgConfig (Fin H) R Float) (seed : Rng)
    (global ceiling elapsed : Float) : Vector PropagationSample R :=
  let i := cfg.sender
  let src := hostNet global (hostSeed seed i)
  let (tx,rx) := hostNic src (hostSeed seed i)
  let rate := fun h => oscillatorEnvelope (hostOscillatorSeed (hostSeed seed h))
  let srcRate := rate i
  Vector.ofFn fun r =>
    let j := cfg.host r
    if i == j then ⟨0,0,0,0,0,false,0,0⟩ else
      let dst := hostNet global (hostSeed seed j)
      let score := max src dst
      let p := propagation score (pairSeed seed i j)
      let forward := p.base (i < j)
      let offset := (gatedOffset ceiling forward (p.base (j < i))).getD 0
      let inv := square (1 / p.rtt)
      let unsafeRate := pairRateEnvelope srcRate (rate j) * Float.exp (2 * maxClockLogRateK) * elapsed
      let fails := decide (p.rtt < unsafeRate)
      if p.rtt ≤ ceiling then
        let (tx',rx') := hostNic dst (hostSeed seed j)
        ⟨score, offset, splitCharge p.rtt p.spread, ((tx + rx') + (tx' + rx)) / 2, inv, fails,
          beaconPeak (directedSeed seed i j) score elapsed, forward⟩
      else ⟨score,offset,0,0,inv,fails,0,forward⟩

private def propagationCharge (cfg : AlgConfig (Fin H) R Float)
    (draw : Vector PropagationSample R) : Float := Id.run do
  let mut total := 0.0
  for i in List.finRange R do
    for j in List.finRange R do
      if i < j then
        total := total + pairSplitCharge (cfg.host i) (cfg.host j) draw[i].charge draw[j].charge
  return total / (max 1 (R*R)).toFloat

/-- History initializes the stochastic processes before the earliest device
event. With history, end time and drain fixed, moving the scoring boundary
must leave all physical paths unchanged. Only the switch count is windowed. -/
def sampleWorld (cfg : AlgConfig (Fin H) R Float) (w : Window) (history : Float) (seed : Rng)
    (meshStep : Float) (resolution : Nat) (shift : Float) : Sample H R := Id.run do
  let (global,weight) := networkDraw seed shift
  let starts := Vector.ofFn fun r : Fin R => population.startupStd * (seed.split 0).g (cfg.device r).val
  let mut early := 0.0
  for r in List.finRange R do
    early := min early (starts[r] - cfg.speakerLead r * Float.exp maxClockLogRateK)
  let stop := w.stop + w.drain
  let beginT := early - history
  -- devicePath constructs two more block boundaries after its last
  -- full block. Cover both in the clock integrator, including the
  -- extra capture history needed by Device.kept.
  let tail := (List.finRange R).foldl (fun acc r => max acc (2 * cfg.outBlockDur r))
    (cfg.capBufDur + 2 * cfg.blockDur)
  let endT := stop + tail * Float.exp maxClockLogRateK
  let m : Mesh := ⟨beginT,meshStep,natFloor ((endT - beginT)/meshStep) + 1⟩
  let hosts := Vector.ofFn fun h : Fin H =>
    hostPath m resolution global (hostSeed seed h)
  let ch := channelPath m (seed.split 3)
  let links := Vector.ofFn fun i : Fin H => Vector.ofFn fun j : Fin H =>
    if i == j then none else
      some (linkPath m hosts[i] hosts[j] ch (pairSeed seed i j)
        (directedSeed seed i j) (i < j))
  let cap := devicePath m resolution (seed.split 6) hosts[cfg.sender] cfg.rate cfg.capBlock
    0 (stop + cfg.capBufDur * Float.exp maxClockLogRateK) 0 true
  let outs := Vector.ofFn fun r : Fin R =>
    devicePath m resolution ((seed.split 7).split (cfg.device r).val) hosts[cfg.host r]
      cfg.rate (cfg.outBlock r) starts[r] stop (cfg.speakerLead r) false
  let sw := regimes m (seed.split 8) (swRateTargetK (seed.g 9))
  let p := sampledParams sw (seed.split 10) 1
  let mut switches := changes sw w + changes ch.sw w
  let mut maxNet := hosts[cfg.sender].net
  for i in List.finRange H do
    switches := switches + changes hosts[i].sw w
    maxNet := max maxNet hosts[i].net
    for j in List.finRange H do
      if let some l := links[i][j] then switches := switches + changes l.sw w
  return ⟨hosts,links,cap,outs,targetPath p,switches,maxNet,weight⟩

/-- Lower bound on playback of a block. The request and the first output
are both monotone. Stop at the horizon even when a long pause is in flight. -/
def firstPossible (d : Device) (ready stop : Float) : Float := Id.run do
  if stop ≤ ready then return stop
  let mut lo := 0
  let mut hi := d.callbacks.size
  while lo < hi do
    let mid := (lo+hi)/2
    if d.callbacks[mid]!.atT < ready then lo := mid+1 else hi := mid
  if lo ≥ d.callbacks.size then return stop
  return min stop (max ready d.line.starts[lo]!)

private structure ForcedCounts where
  count : Nat := 0
  early : Nat := 0
  adjacent : Nat := 0
  nextIndex : Option Nat := none
  deriving Inhabited

/-- Extend the forced-output count over [start, stop). An output
callback can be late for only the start of its block. Retain the
last forced index across both block boundaries and supply cutoffs. -/
private def extendForced (d : Device) (firstUsable : Float) (start stop : Nat)
    (prev : ForcedCounts) : ForcedCounts := Id.run do
  let mut a := prev
  let bs := d.line.block
  for b in [start / bs:min d.callbacks.size ((stop + bs - 1) / bs)] do
    let first := b * bs
    let t := d.callbacks[b]!.atT
    for k in [max start first:min stop (first + bs)] do
      let time := d.line.time k
      if !outputForced time t firstUsable then break
      a := ⟨a.count + 1, a.early + (decide (time < firstUsable)).toNat,
        a.adjacent + (a.nextIndex == some k).toNat, some (k+1)⟩
  return a

def forcedOutputs (d : Device) (samples : Nat) (firstUsable : Float) : Nat × Nat × Nat :=
  let a := extendForced d firstUsable 0 samples {}
  (a.count,a.early,a.adjacent)

/-- A single pass over block deadlines and output callbacks. Subtract
forced outputs *before* each deadline, then take the largest deficit.
Deficits at successive times can refer to the same missed samples. -/
private def arrivalMisses (d : Device) (samples frames bs la : Nat) (s firstUsable : Float)
    (slots : Array Nat) : ForcedCounts × Nat := Id.run do
  let mut through := 0
  let mut a : ForcedCounts := {}
  let mut extra := 0
  for b in [:slots.size] do
    let n := lookaheadStart bs la b
    if n == 0 || frames ≤ n then continue
    let k := min samples slots[b]!
    if k < through then
      -- A beacon wait can lose its guarantee near a regime change.
      -- Recount the strict prefix if this or rounding reverses two bounds.
      through := 0
      a := {}
    a := extendForced d firstUsable through k a
    through := k
    extra := max extra (shortageCount s n k a.adjacent - a.count)
  return (extendForced d firstUsable through samples a,extra)

structure ArrivalAudit where
  silence : Float := 0
  forced : Float := 0
  shortage : Float := 0
  restartGain : Float := 0
  beforeSource : Float := 0
  beforeZero : Float := 0
  floorFromZero : Float := 0
  adjacent : Float := 0
  holeAllowance : Float := 0
  capped : Float := 0
  allowance : Float := 0
  paired : Float := 0
  jointAllowance : Float := 0
  syncGain : Float := 0
  jointAdvanceGain : Float := 0
  jointRecoveryGain : Float := 0
  jointRecoveryDebit : Float := 0
  jointPeak : Float := 0
  budgetGain : Float := 0
  budgetWidth : Float := 0
  thresholdGain : Float := 0
  capGain : Float := 0
  distinctGain : Float := 0
  localBudgetGain : Float := 0
  advanceGain : Float := 0
  intervalGain : Float := 0
  recoveryGain : Float := 0
  recoveryDebit : Float := 0
  peakShare : Float := 0
  floor : Float := 0
  deriving Inhabited

/-- The number of source frames left uncovered is controlled by the
speed constraint, the two endpoints and missed outputs before stop. -/
def coverageOk (s gap : Float) (frames covered missed : Nat) : Bool :=
  decide ((frames - covered).toFloat ≤ gap + crossingLoss s * missed.toFloat + 1e-8)

/-- Between consecutive prices the capped sum minus the uncovered
allowance has slope (number above the cap) - deficit. Select the
descending order statistic at floor(deficit), including ties.

The bit patterns of nonnegative finite doubles are ordered by value
after normalizing signed zero. Select one byte per pass, most
significant first. Even strongly correlated frame prices take at
most eight passes and a fixed histogram in this offline evaluator. -/
private def arrivalCut (prices : FloatArray) (maxPrice deficit : Float) : Float := Id.run do
  if deficit ≤ 0 then return maxPrice
  if prices.size.toFloat ≤ deficit then return 0
  let mut rank := natFloor deficit
  let mut keyBits : UInt64 := 0
  let byteBits := UInt8.size.log2
  let bytes := UInt64.size.log2 / byteBits
  for pass in [:bytes] do
    let shift := ((bytes - 1 - pass) * byteBits).toUInt64
    let mut counts := Array.replicate UInt8.size 0
    for i in [:prices.size] do
      let v := prices[i]!
      let head := (if v == 0 then 0 else v.toBits) >>> shift
      if head >>> byteBits.toUInt64 == keyBits then
        let j := head.toUInt8.toNat
        counts := counts.set! j (counts[j]! + 1)
    let mut digit := UInt8.size - 1
    while digit > 0 && rank ≥ counts[digit]! do
      rank := rank - counts[digit]!
      digit := digit - 1
    keyBits := (keyBits <<< byteBits.toUInt64) ||| digit.toUInt64
  return min maxPrice (Float.ofBits keyBits)

/-- Check both one-sided slopes on every trace. At an endpoint only
the direction into the feasible interval matters. -/
private def rankedCharge (prices : FloatArray) (maxPrice deficit : Float) :
    Except String (Float × Float × Float) := do
  let cut := arrivalCut prices maxPrice deficit
  let mut total := 0.0
  let mut above := 0
  let mut atLeast := 0
  for i in [:prices.size] do
    let v := prices[i]!
    unless v.isFinite && 0 ≤ v do throw "Invalid frame price"
    if v > cut then above := above+1
    if v ≥ cut then atLeast := atLeast+1
    total := total + min cut v
  unless cut.isFinite && total.isFinite && 0 ≤ cut && cut ≤ maxPrice &&
      (cut == maxPrice || above.toFloat ≤ deficit) &&
      (cut == 0 || deficit ≤ atLeast.toFloat) do
    throw "Arrival price cap failed the rank check"
  return (cut,total,cut * deficit)

private def arrivalCharge (prices : FloatArray) (maxPrice deficit : Float) :
    Except String (Float × Float) :=
  Prod.snd <$> rankedCharge prices maxPrice deficit

/-- First frame of the strongest future constraint in each window.
The shifted request time is constant within a capture block and the
distance penalty increases, so only the first frame of each future
block is needed. Maintain the sliding maximum in a monotone queue. -/
private def advanceFrames (times : FloatArray) (bs la width : Nat) (step s : Float) :
    Array Nat := Id.run do
  let first := lookaheadStart bs la
  let key (b : Nat) := advanceDelay step s times[b]! (first b).toFloat 0
  let mut candidates : Array Nat := #[]
  let mut start := 0
  let mut next := 1
  let mut refs := #[]
  for b in [:times.size] do
    while start < candidates.size && candidates[start]! ≤ b do start := start+1
    next := max next (b+1)
    while next < times.size && next ≤ b+width do
      while start < candidates.size && key candidates.back! ≤ key next do
        candidates := candidates.pop
      candidates := candidates.push next
      next := next+1
    refs := refs.push (if start < candidates.size then first candidates[start]! else 0)
  return refs

/-- Validate the actual offers in reverse order independently of
the budget resets used to choose them. Within a group, every charged
interval covers the frame immediately before its right endpoint. -/
private structure IntervalLoad where
  left : Nat
  right : Nat
  total : Float
  peak : Float

private def IntervalLoad.add (a : IntervalLoad) (n m : Nat) (share budget : Float) :
    Except String IntervalLoad := do
  unless n < m && n < a.left && (m == a.right || m ≤ a.left) do
    throw "Future deadline intervals from different groups overlap"
  let total := (if m == a.right then a.total else 0) + share
  unless 0 ≤ share && total.isFinite && total ≤ budget do
    throw "Future deadline prices exceed the miss budget"
  return ⟨n,m,total,max a.peak total⟩

/-- Index of the first grid budget that pays the cumulative group load.
Correct boundary rounding in either direction before using the index. -/
private def budgetBin (budget : Float) (parts : Nat) (load : Float) : Nat := Id.run do
  if load == 0 then return 0
  let i := min parts (ceilSlots (load / budget * parts.toFloat))
  if advanceBudgetAt budget parts i < load then return min parts (i+1)
  return if load ≤ advanceBudgetAt budget parts (i-1) then i-1 else i

/-- Offline witness for the interval constraint in the arrival floor.
Scan backwards. A new right endpoint m starts a disjoint group of
intervals [n,m), so the same missed output can never pay two groups.
Spend only the slope needed at the current delay, and only on prices
that improve. The order of the returned prices is immaterial to the cap. -/
private def intervalPrices (base : FloatArray) (usable capture target : Nat → Float)
    (step s latency tracking budget loss : Float) (deadline : Nat → Nat → Float → Float)
    (joint : Option (Float × Float) := none) (rank : Option (Float × Nat) := none) :
    Except String (FloatArray × Float × FloatArray × FloatArray) := do
  let mut prices := FloatArray.empty
  let mut bins := FloatArray.empty
  let mut loads := FloatArray.empty
  if let some (_,parts) := rank then
    for _ in [:parts+1] do bins := bins.push 0
  let mut m := base.size
  let mut key := 0.0
  let mut spent := 0.0
  let mut load : IntervalLoad := ⟨base.size,base.size,0,0⟩
  for i in [:base.size] do
    let n := base.size - 1 - i
    let own := advanceDelay step s (usable n) n.toFloat 0
    if m == base.size || own ≥ key || spent ≥ budget then
      m := n
      key := own
      spent := 0
    let mut price := base[n]!
    let mut threshold := 0.0
    if let some (z,_) := rank then
      bins := bins.set! 0 (bins[0]! + min z price)
    if n < m && (rank.elim true fun opt => decide (price < opt.1)) then
      let t := capture n
      let dt := capture (n+1) - t
      let d := deadline m n t
      let a := latency * dt
      let b := tracking * dt
      let goal := target n
      let gradient := a + (b+b) * max 0 (d-goal)
      let count := (joint.map Prod.fst).getD 1
      let quote (share : Float) :=
        let slope := advanceSlope step s 1 share loss
        match joint with
        | none => advancePrice a b goal d slope
        | some (_,pair) => jointAdvancePrice count a b (pair*dt) goal d slope
      let full := min (budget-spent) (count * gradient * (loss*step) / s)
      let raw := quote full
      -- Do not pay the full gradient for an offer above the price cap.
      -- Reprice the actual share, even for a nonlinear joint offer.
      let (share,offer) := match rank with
        | some (z,_) => if z < raw then
            let part := full * (z/raw)
            (part,quote part)
          else (full,raw)
        | none => (full,raw)
      unless share.isFinite && 0 ≤ share && offer.isFinite do
        throw "Invalid future deadline price"
      if price < offer then
        spent := spent + share
        load ← load.add n m share budget
        if let some (z,parts) := rank then
          threshold := spent
          let bin := budgetBin budget parts spent
          unless spent ≤ advanceBudgetAt budget parts bin &&
              (bin == 0 || advanceBudgetAt budget parts (bin-1) < spent) do
            throw "Deadline price booked outside its budget interval"
          bins := bins.set! bin (bins[bin]! + (min z offer - price))
        price := offer
    prices := prices.push price
    if rank.isSome then loads := loads.push threshold
  return (prices,load.peak,bins,loads)

private structure DeadlineValue where
  grid : Float := 0
  width : Float := 0
  threshold : Float := 0
  repriced : Float := 0
  chosen : Float := 0
  deriving Inhabited

/-- A cell can earn at most its right endpoint's receipts at its left
endpoint's cost. Sort only increments in cells that can beat the grid.
The cap is fixed through this search. Then rerank the selected, uncapped
prices with the remaining miss budget. -/
private def priceThresholds (base offers bins loads : FloatArray)
    (unitLoss cost forced early deficit z limit : Float) (parts : Nat) : Except String DeadlineValue := do
  let value := fun v total => cappedAdvanceValue cost forced early deficit z v total
  let mut best := 0.0
  let mut chosen := 0.0
  let mut total := 0.0
  let mut endTotals := FloatArray.empty
  for i in [:parts+1] do
    total := total + bins[i]!
    endTotals := endTotals.push total
    let v := advanceBudgetAt limit parts i
    let x := value v total
    unless x.isFinite && 0 ≤ v && v ≤ limit && 0 ≤ bins[i]! && early ≤ forced do
      throw "Infeasible budget or cumulative price"
    if best < x then
      best := x
      chosen := v
  let grid := best
  let width := (forced-early) * advanceBudgetAt limit parts 1
  let mut cells : Array (List (Float × Float)) := Array.replicate (parts+1) []
  for i in [:loads.size] do
    let v := loads[i]!
    if v == 0 then continue
    let bin := budgetBin limit parts v
    if value (advanceBudgetAt limit parts (bin-1)) endTotals[bin]! ≤ grid then continue
    let gain := min z offers[i]! - min z base[base.size-1-i]!
    cells := cells.modify bin ((v,gain) :: ·)
  for i in [1:parts+1] do
    let cell := cells[i]!
    if cell.isEmpty then continue
    let mut sum := endTotals[i-1]!
    -- A repeated load can occur in every group. Merge sort stays
    -- O(n log n) even when a whole cell contains the same threshold.
    for (v,gain) in cell.mergeSort (fun a b => a.1 ≤ b.1) do
      sum := sum + gain
      let x := value v sum
      if best < x then
        best := x
        chosen := v
  let mut prices := FloatArray.empty
  let mut earned := 0.0
  for i in [:base.size] do
    let p := if loads[i]! ≤ chosen then offers[i]! else base[base.size-1-i]!
    prices := prices.push p
    earned := earned + min z p
  let exactValue := value chosen earned
  let remaining := (cost - chosen) / unitLoss
  let (income,debit) ← arrivalCharge prices remaining deficit
  let revised := forcedPrice cost chosen forced early + max 0 (income - debit)
  let tol := 1e-8 * (1+best)
  unless 0 ≤ chosen && chosen ≤ limit && z ≤ remaining + 1e-8 &&
      (best - exactValue).abs ≤ tol && best ≤ grid + width + tol &&
      revised.isFinite && exactValue ≤ revised + tol do
    throw "Replayed deadline receipts disagree with the threshold search or the new price cap"
  return ⟨grid,width,max grid exactValue,max (max grid exactValue) revised,chosen⟩

/-- Each lower budget retains a prefix of every disjoint group.
Bin zero also holds the capped prices before any improvement. -/
private def rankedAdvance (base : FloatArray) (usable capture target : Nat → Float)
    (step s latency tracking loss : Float) (deadline : Nat → Nat → Float → Float)
    (unitLoss cost forced early deficit z : Float) (grid : Nat)
    (joint : Option (Float × Float) := none) : Except String DeadlineValue := do
  let limit := advanceBudgetAfterHoles unitLoss cost z
  if limit ≤ 0 || z ≤ 0 then return {}
  let parts := max 1 grid
  let (offers,_,bins,loads) ← intervalPrices base usable capture target step s latency tracking limit loss
    deadline joint (some (z,parts))
  priceThresholds base offers bins loads unitLoss cost forced early deficit z limit parts

/-- A future request constrains playback at one reference speaker.
Only missed outputs at that speaker can release its earlier crossings.
Visit each reference once, buying improvements over the best common
price so far. Cap the final maximum once for a missing common frame. -/
private def distinctDeadlines (grid : Nat) (base forced early : FloatArray) (capture target : Nat → Float)
    (usable : Nat → Nat → Float) (deadline : Nat → Nat → Nat → Float → Float)
    (s step loss unitLoss cost latency tracking pair deficit z : Float) : Except String (Float × Float) := do
  let limit := advanceBudgetAfterHoles unitLoss cost z
  if limit ≤ 0 || z ≤ 0 then return (0,0)
  let parts := max 1 grid
  let count := forced.size
  let mut prices := base
  let mut fixed := 0.0
  let mut total := 0.0
  let mut before := 0.0
  let mut peak := 0.0
  for i in [:count] do
    let (offers,_,bins,loads) ← intervalPrices prices (usable i) capture target step s latency tracking
      limit loss (deadline i) (some (count.toFloat,pair)) (some (z,parts))
    -- Other speakers' paid constraints stay in the base. The common
    -- deficit is constant during this purchase and is paid below.
    let chosen := (← priceThresholds prices offers bins loads unitLoss cost forced[i]! early[i]! 0 z limit parts).chosen
    peak := max peak chosen
    fixed := fixed + forcedPrice cost chosen forced[i]! early[i]!
    total := total + forced[i]!
    before := before + early[i]!
    for n in [:prices.size] do
      let k := prices.size - 1 - n
      if loads[k]! ≤ chosen then prices := prices.set! n offers[k]!
  let (gross,debit) ← arrivalCharge prices ((cost-peak) / unitLoss) deficit
  let earned := max 0 (gross-debit)
  let uniform := forcedPrice cost peak total before
  unless uniform ≤ fixed + 1e-8 * (1+fixed) && fixed.isFinite do
    throw "Separate miss allocations exceed the shared budget"
  return (uniform+earned,fixed+earned)

/-- The speaker with the latest usable time at the anchor supplies the
past constraint. Its played trace is used only to check that constraint. -/
private structure RecoveryPeers where
  count : Float
  pairWeight : Float
  reference : Nat → SpeakerScore

/-- Propagate past constraints at maximum continuous speed. In a group
with common start m, a hole at k can reduce offers only for n > k.
Put exactly those shares on k before selecting the rank cap. Removing
the total added price later makes the cost of a hole local to its group. -/
private def recoveryPrices (size : Nat) (base usable capture target : Nat → Float)
    (short long speed latency tracking budget : Float) (score : SpeakerScore := {})
    (joint : Option RecoveryPeers := none) :
    Except String (FloatArray × Float) := do
  let mut prices := FloatArray.empty
  let mut through := FloatArray.empty
  let mut m := 0
  let mut key := 0.0
  let mut spent := 0.0
  let mut total := 0.0
  let mut direct := 0.0
  let mut groupDirect := 0.0
  let mut holes := 0
  let mut reference := score
  let count := (joint.map (·.count)).getD 1
  for n in [:size+1] do
    let own := if n == size then 0 else usable n - short * (n.toFloat / speed)
    if n == 0 || n == size || own ≥ key || spent ≥ budget then
      -- At the existing joint cap, an increase above the cap earns
      -- nothing. A load on an already expensive frame still costs its
      -- full share. Disjoint groups may be declined independently.
      let mut gain := 0.0
      let mut debit := 0.0
      for k in [m:n] do
        let load := spent - through[k]!
        unless 0 ≤ load && load ≤ budget do throw "Invalid omitted-crossing price"
        let v := prices[k]!
        prices := prices.set! k (v + load)
        debit := debit + load
        if joint.isSome && spent > 0 then
          gain := gain + (min budget (v+load) - min budget (base k) - load)
      if joint.isSome && spent > 0 && gain ≤ 0 then
        for k in [m:n] do prices := prices.set! k (base k)
      else
        total := total + debit
        direct := direct + groupDirect
      groupDirect := 0
      m := n
      key := own
      spent := 0
      holes := 0
      if let some peers := joint then
        if n < size then reference := peers.reference m
    if n == size then break
    let mut price := base n
    if m < n then
      let t := capture n
      let d := recoveryDelay short long speed (usable m) (n-m).toFloat t
      if reference.crossed n then
        unless d ≤ reference.first[n]! - t + short * (holes.toFloat / speed) + 1e-8 do
          throw s!"Frame {n} recovered too early from frame {m} with {holes} holes"
      let dt := capture (n+1) - t
      let a := latency * dt
      let b := tracking * dt
      let goal := target n
      let gradient := a + (b+b) * max 0 (d-goal)
      let share := min (budget-spent) (count * gradient * short / speed)
      let slope := recoverySlope short speed share
      let offer := match joint with
        | none => advancePrice a b goal d slope
        | some peers => jointAdvancePrice count a b (peers.pairWeight * dt) goal d slope
      unless share.isFinite && 0 ≤ share && offer.isFinite do
        throw "Invalid recovery price"
      if price < offer && (joint.isNone || price < budget) then
        price := offer
        spent := spent + share
        groupDirect := groupDirect + share * (n-m).toFloat
    prices := prices.push price
    if !reference.crossed n then holes := holes+1
    through := through.push spent
  unless total.isFinite && (total-direct).abs ≤ 1e-8 * (1+total) do
    throw "Recovery shares do not balance across omitted crossings"
  return (prices,total)

/-- One request bound per lookahead block, shared by the prefix floor
and the full-coverage price diagnostic. Capping a late request at the
end of the available history can only reduce the minimum timing price. -/
private def requestBounds (cap out : Device) (earliest : Float → Float)
    (blocks : Nat) (stop : Float) : Except String FloatArray := do
  unless blocks ≤ cap.callbacks.size do throw "Insufficient capture history for requests"
  let mut times := FloatArray.empty
  for b in [:blocks] do
    let t := cap.callbacks[b]!.atT
    let ready := if t ≥ stop then stop else earliest t
    times := times.push (firstPossible out ready stop)
  return times

structure BufferCut where
  label : String
  slot : Nat
  past : Nat
  actual : Nat
  forced : Nat
  shortage : Nat
  advancePrice : Nat
  reliefFrames : Float
  deriving Inhabited

structure PaceAudit where
  paid : Nat := 0
  forward : Nat := 0
  peak : Float := 0
  cuts : List BufferCut := []
  deriving Inhabited

/-- Evaluate the price of continuing from each committed prefix. The
backward limit uses only physical deadlines. The separate playback
cursor and suffix score check the one-step inequality on every slot.
Keep block endpoints rather than an extra array of per-slot prices. -/
private def auditBufferCuts (d : Device) (times ys : FloatArray) (bs la stop : Nat)
    (s : Float) (cuts : List (String × Nat)) (total : Nat) : Except String (List BufferCut) := do
  let first := times[(la-1)/bs]?.getD 0
  let closed := fun k => outputForced (d.line.time k) d.callbacks[k/d.line.block]!.atT first
  -- Only record blocks whose deadline outlasts all earlier ones.
  let mut ends : List (Nat × Nat) := []
  for b in [(la-1)/bs+1:times.size] do
    let last := min stop (d.line.before times[b]!)
    if (ends.head?.map Prod.fst).getD 0 < last then ends := (last,lookaheadStart bs la b) :: ends
  let mut pending := cuts.mergeSort fun a b => b.2 ≤ a.2
  let mut rows := []
  let mut q : BufferLimit Float := {}
  let mut advancing : BufferLimit Float := {}
  let mut nextPrice := 0
  let mut reliefFrames := 0
  let mut after := 0
  let mut actual := 0
  let mut j := stop
  for h in [:stop] do
    let k := stop-1-h
    j := min j k
    while 0 < j && ys[j-1]! < 0 do j := j-1
    let last := if j == 0 then 0 else ys[j-1]!
    let incoming := if 0 < j && j == k then last+s else last
    let missed := if ys[k]! < 0 then 1 else if j == 0 then 0 else extraMissed last ys[k]! (k-j)
    actual := actual + missed
    while ends.tail.head?.any (fun x => k < x.1) do ends := ends.tail
    let edge := (ends.head?.filter (fun x => k < x.1)).map Prod.snd
    q := q.prepend s (closed k) (k == 0 || closed (k-1)) edge
    let price := q.price s incoming
    unless price ≤ missed + after && price ≤ actual && q.limit.all Float.isFinite do
      throw s!"Invalid future miss allowance at slot {k}, current={price}, next={after}, missed={missed}"
    after := price
    let prev := if j == 0 then none else some last
    let out := if ys[k]! < 0 then none else some ys[k]!
    let relief := advanceRelief s prev out missed
    reliefFrames := reliefFrames + relief
    advancing := advancing.prependAdvance s (closed k) edge relief
    let advancePrice := if 0 < s then advancing.priceBy s (advanceDue s prev) else advancing.forced
    unless advancePrice ≤ missed + nextPrice && advancePrice ≤ actual &&
        advancing.limit.all Float.isFinite && reliefFrames.isFinite do
      throw s!"Invalid advance allowance at slot {k}, current={advancePrice}, next={nextPrice}, missed={missed}"
    nextPrice := advancePrice
    while pending.head?.any (fun x => x.2 == k) do
      let some (label,_) := pending.head? | throw "Missing buffer cut"
      let row : BufferCut := {
        label, slot := k, past := total-actual, actual, forced := q.forced,
        shortage := price - q.forced, advancePrice, reliefFrames }
      rows := row :: rows
      pending := pending.tail
  unless pending.isEmpty && actual == total do throw "Buffer cut lost a deadline or a missed sample"
  return rows

/-- Walk output slots and source deadlines together. Once a block has
become usable the test can discard it permanently, even if neighboring
deadlines are out of order. Restart both accounts after warm-up. -/
private def auditPace (d : Device) (times ys : FloatArray) (bs la start stop : Nat)
    (s : Float) : Except String PaceAudit := do
  let first := times[(la-1)/bs]?.getD 0
  let mut b := (la-1)/bs + 1
  let mut scan : PaceScan Float := ⟨0,0⟩
  let mut ahead : PaceScan Float := ⟨0,0⟩
  let mut prev : Option Float := none
  let mut anchor : Option Float := none
  let mut peak := 0.0
  for k in [start:stop] do
    let t := d.line.time k
    while b < times.size && times[b]! ≤ t do b := b+1
    let limit := if b < times.size then some (lookaheadStart bs la b) else none
    let y := ys[k]!
    let out := if 0 ≤ y then some y else none
    let forced := outputForced t d.callbacks[k/d.line.block]!.atT first
    if forced && out.isSome then throw "A forced miss contains a rendered sample"
    let i := k-start
    let offset := s*i.toFloat
    if let some n := limit then
      if n.toFloat ≤ y then throw "Playback preceded the earliest usable request"
      if let some x := anchor then peak := max peak (x + offset - n.toFloat)
    scan := scan.step s i forced limit out
    if s > 0 then ahead := ahead.forward s i forced limit prev out
    if out.isSome then
      prev := out
      anchor := some (max (anchor.getD (y-offset)) (y-offset))
  unless peak.isFinite && scan.mark.isFinite && ahead.mark.isFinite do
    throw "Nonfinite playback demand"
  return {paid := scan.paid,forward := ahead.paid,peak}

/-- Prefix from source frame zero, including warm-up. Optimize both
the individual and common caps using every frame. No sampled path or
parameter is passed to the controller. -/
def auditArrival (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float)
    (world : Sample H R) (stop : Float) (scores : Array SpeakerScore)
    (requestsBySpeaker : Array FloatArray) : Except String ArrivalAudit := do
  let s := 1 - p.knobs.speedBound
  let weights := p.weights
  let unitLoss := crossingLoss s
  let maxPrice := weights.missed / unitLoss
  let step := Float.exp maxClockLogRateK / cfg.rate
  let cap := world.cap
  let frames := cap.line.before stop
  let blocks := (frames + p.lookahead - 1 + cfg.capBlock - 1) / cfg.capBlock
  unless s > 0 && s ≤ 1 do throw "Invalid speed for arrival floor"
  let loss := 1 + s
  let budget := weights.missed * loss / (loss + unitLoss)
  let mut result : ArrivalAudit := {}
  let mut requests : Array FloatArray := #[]
  let mut slots : Array (Array Nat) := #[]
  let mut combinedDeficit := 0.0
  let mut byDeadline := 0.0
  let mut ranked := 0.0
  let mut atThresholds := 0.0
  let mut repriced := 0.0
  let mut jointRanked := 0.0
  let mut jointThresholds := 0.0
  let mut jointRepriced := 0.0
  let mut distinct := 0.0
  let mut localBudgets := 0.0
  let mut forcedBySpeaker := FloatArray.empty
  let mut earlyBySpeaker := FloatArray.empty
  let mut jointWidth := 0.0
  let mut allPriced := 0.0
  let mut allEarly := 0
  for r in List.finRange R do
    let d := world.outs[r]
    let samples := d.line.before stop
    let times := requestsBySpeaker[r.val]!
    unless times.size == blocks do throw "Incomplete arrival bounds"
    let firstUsable := times[(p.lookahead-1)/cfg.capBlock]?.getD stop
    -- Cache one inverse clock lookup per block. All frames in its
    -- lookahead interval have the same first possible output slot.
    let atBlock := (Array.range blocks).map fun b => d.line.before times[b]!
    slots := slots.push atBlock
    let deadline (m n : Nat) (t : Float) :=
      let b := (m+p.lookahead-1)/cfg.capBlock
      clockAdvanceDelay step s times[b]! (m-n).toFloat t d.line.time atBlock[b]!
    let (closed,extraMisses) :=
      arrivalMisses d samples frames cfg.capBlock p.lookahead s firstUsable atBlock
    let forced := closed.count + extraMisses
    let priced := forced.toFloat
    let early := closed.early
    let prior := d.line.before 0
    unless prior ≤ early do throw "A pre-capture output escaped the unavoidable miss count"
    let adjacent := closed.adjacent
    let gap := crossingGap s frames.toFloat samples.toFloat adjacent.toFloat
    let deficit := gap + unitLoss * priced
    let fixed := fun v => forcedPrice weights.missed v priced early.toFloat
    let price (n : Nat) :=
      let t := cap.line.time n
      let delay := times[(n+p.lookahead-1)/cfg.capBlock]! - step - t
      arrivalPrice weights.latency weights.tracking (world.target t) delay * (cap.line.time (n+1) - t)
    requests := requests.push times
    combinedDeficit := combinedDeficit + deficit
    allPriced := allPriced + priced
    allEarly := allEarly + early
    forcedBySpeaker := forcedBySpeaker.push priced
    earlyBySpeaker := earlyBySpeaker.push early.toFloat
    let score := scores[r.val]!
    let mut prices := FloatArray.empty
    let mut covered := 0
    for n in [:frames] do
      prices := prices.push (price n)
      if score.crossed n then covered := covered + 1
      if n < score.first.size && score.first[n]! < stop then
        unless times[(n+p.lookahead-1)/cfg.capBlock]! - step ≤ score.first[n]! + 1e-8 do
          throw s!"Speaker {r.val} covered frame {n} before a feasible request"
    unless early == min samples (d.line.before firstUsable) && forced ≤ score.prefixMissed do
      throw "Oracle miss count exceeds observed misses or the first usable index is inconsistent"
    let available := score.prefixMissed.toFloat
    unless coverageOk s gap frames covered score.prefixMissed &&
        (frames - covered).toFloat ≤ gap + unitLoss * available + 1e-8 do
      throw s!"Too few first crossings at speaker {r.val}, covered {covered} of {frames}"
    let (total,allowance) ← arrivalCharge prices maxPrice deficit
    let scale := stop * R.toFloat
    let debit := total / scale
    let holes := allowance / scale
    let mandatory := fixed 0 / scale
    -- Evaluate a witness for the supremum over horizon and miss budget.
    -- Use the existing latency horizon and divide the missed price in
    -- proportion to the two worst-case losses of progress.
    let width := max 1 (ceilSlots (p.knobs.maxLat / cfg.blockDur))
    let span := width * cfg.capBlock
    let refs := advanceFrames times cfg.capBlock p.lookahead width step s
    let slope := advanceSlope step s span.toFloat budget loss
    let mut adjusted := FloatArray.empty
    for n in [:frames] do
      let b := (n+p.lookahead-1)/cfg.capBlock
      let m := max n refs[b]!
      if m > n+span || m ≥ frames then throw "Future arrival outside its charging interval"
      let t := cap.line.time n
      let dt := cap.line.time (n+1) - t
      let delay := deadline m n t
      let future := advancePrice (weights.latency*dt) (weights.tracking*dt) (world.target t) delay slope
      adjusted := adjusted.push (max prices[n]! future)
    let remaining := weights.missed - budget
    let (lifted,cost) ← arrivalCharge adjusted (remaining / unitLoss) deficit
    let advanced := (fixed budget + max 0 (lifted - cost)) / scale
    let (intervals,peak,_) ← intervalPrices prices
      (fun n => times[(n+p.lookahead-1)/cfg.capBlock]!) cap.line.time
      (fun n => world.target (cap.line.time n)) step s weights.latency weights.tracking budget loss deadline
    let unused := weights.missed - peak
    let (gross,omitted) ← arrivalCharge intervals (unused / unitLoss) deficit
    let interval := (fixed peak + max 0 (gross - omitted)) / scale
    -- Reuse the larger future-price witness. Its shares are reserved
    -- separately from the cap for holes in the set of first crossings.
    let uniform := advanced > interval
    let v := if uniform then budget else peak
    let room := (weights.missed - v) / unitLoss
    let deduction := if uniform then cost else omitted
    let reserve := if deficit > 0 then min room (deduction / deficit) else room
    let purchase ← rankedAdvance prices
      (fun n => times[(n+p.lookahead-1)/cfg.capBlock]!) cap.line.time
      (fun n => world.target (cap.line.time n)) step s weights.latency weights.tracking loss deadline
      unitLoss weights.missed priced early.toFloat deficit reserve p.knobs.latGrid
    let (past,extra) ← recoveryPrices frames
      (fun n => if uniform then adjusted[n]! else intervals[frames-1-n]!)
      (fun n => times[(n+p.lookahead-1)/cfg.capBlock]!) cap.line.time
      (fun n => world.target (cap.line.time n)) (Float.exp (-maxClockLogRateK) / cfg.rate)
      step (1 + p.knobs.speedBound) weights.latency weights.tracking reserve score
    let (carried,priorHoles) ← arrivalCharge past room deficit
    let recovered := (fixed v + max 0 (carried - priorHoles) - extra) / scale
    let basePrice := mandatory + max 0 (debit - holes)
    let current := max recovered (max interval (max basePrice advanced))
    byDeadline := byDeadline + current
    ranked := ranked + max current (purchase.grid / scale)
    atThresholds := atThresholds + max current (purchase.threshold / scale)
    repriced := repriced + max current (purchase.repriced / scale)
    result := {result with
      budgetWidth := result.budgetWidth + purchase.width / scale
      silence := result.silence + weights.missed * samples.toFloat / scale
      forced := result.forced + weights.missed * forced.toFloat / scale
      shortage := result.shortage + weights.missed * extraMisses.toFloat / scale
      beforeZero := result.beforeZero + prior.toFloat / scale
      beforeSource := result.beforeSource + weights.missed * early.toFloat / scale
      adjacent := result.adjacent + adjacent.toFloat / scale
      holeAllowance := result.holeAllowance + deficit / scale
      capped := result.capped + debit
      allowance := result.allowance + holes
      floor := result.floor + basePrice
      advanceGain := result.advanceGain + max 0 (advanced - basePrice)
      intervalGain := result.intervalGain + max 0 (interval - max basePrice advanced)
      recoveryGain := result.recoveryGain + max 0 (recovered - max interval (max basePrice advanced))
      recoveryDebit := result.recoveryDebit + (extra + priorHoles - deduction) / scale
      peakShare := result.peakShare + peak / R.toFloat}
  let ceiling := playbackRateCap weights.missed cfg.rate
  let mut jointFuture := 0.0
  let mut jointRecovered := 0.0
  if 1 < R && 0 < weights.sync then
    -- One reference per frame, selected by the latest feasible request.
    -- The R-1 incident pairs use sync/R inside the speaker average.
    let pairWeight := weights.sync / R.toFloat
    let reference := (Array.range blocks).map fun b =>
      (List.range R).foldl (fun i j =>
        if requests[i]![b]! < requests[j]![b]! then j else i) 0
    let latest := (Array.range blocks).map fun b => requests[reference[b]!]![b]!
    -- The reference at the future frame supplies both the slot index
    -- and the clock. Indices on different devices are not comparable.
    let block (n : Nat) := (n+p.lookahead-1)/cfg.capBlock
    let usable (i n : Nat) := requests[i]![block n]!
    let atSpeaker (i m n : Nat) (t : Float) :=
      clockAdvanceDelay step s (usable i m) (m-n).toFloat t world.outs[i]!.line.time slots[i]![block m]!
    let deadline (m : Nat) := atSpeaker reference[block m]! m
    let price (n : Nat) :=
      let t := cap.line.time n
      let target := world.target t
      let b := (n+p.lookahead-1)/cfg.capBlock
      let reference := latest[b]! - step - t
      let sum := requests.foldl (fun acc row => acc +
        pairedArrivalPrice weights.latency weights.tracking pairWeight target
          (row[b]! - step - t) reference) 0.0
      sum * (cap.line.time (n+1) - t)
    let mut prices := FloatArray.empty
    for n in [:frames] do prices := prices.push (price n)
    let (total,allowance) ← arrivalCharge prices maxPrice combinedDeficit
    let scale := stop * R.toFloat
    let debit := total / scale
    let holes := allowance / scale
    let next := max result.floor (weights.missed * allPriced / scale + max 0 (debit - holes))
    -- At m take the speaker with the latest request. Each [n,m) charges
    -- one miss budget across the whole set of incident pairs.
    let (future,peak,_) ← intervalPrices prices
      (fun n => latest[(n+p.lookahead-1)/cfg.capBlock]!) cap.line.time
      (fun n => world.target (cap.line.time n)) step s weights.latency weights.tracking budget loss deadline
      (some (R.toFloat,pairWeight))
    let (gross,omitted) ← arrivalCharge future ((weights.missed - peak) / unitLoss) combinedDeficit
    let fixed := forcedPrice weights.missed peak allPriced allEarly.toFloat
    jointFuture := (fixed + max 0 (gross - omitted)) / scale
    -- Later frames can use the latest earlier request instead. Each
    -- missing common crossing pays at most the load charged to its index.
    let room := (weights.missed - peak) / unitLoss
    let reserve := if combinedDeficit > 0 then min room (omitted / combinedDeficit) else room
    let purchase ← rankedAdvance prices
      (fun n => latest[(n+p.lookahead-1)/cfg.capBlock]!) cap.line.time
      (fun n => world.target (cap.line.time n)) step s weights.latency weights.tracking loss deadline
      unitLoss weights.missed allPriced allEarly.toFloat combinedDeficit reserve p.knobs.latGrid
      (some (R.toFloat,pairWeight))
    jointRanked := purchase.grid / scale
    jointThresholds := purchase.threshold / scale
    jointRepriced := purchase.repriced / scale
    let (shared,separate) ← distinctDeadlines p.knobs.latGrid prices forcedBySpeaker earlyBySpeaker
      cap.line.time (fun n => world.target (cap.line.time n)) usable atSpeaker s step loss unitLoss weights.missed
      weights.latency weights.tracking pairWeight combinedDeficit reserve
    distinct := shared / scale
    localBudgets := separate / scale
    jointWidth := purchase.width / scale
    let peers : RecoveryPeers := ⟨R.toFloat, pairWeight,
      fun m => scores[reference[(m+p.lookahead-1)/cfg.capBlock]!]!⟩
    let (past,extra) ← recoveryPrices frames (fun n => future[frames-1-n]!)
      (fun n => latest[(n+p.lookahead-1)/cfg.capBlock]!) cap.line.time
      (fun n => world.target (cap.line.time n)) (Float.exp (-maxClockLogRateK) / cfg.rate)
      step (1 + p.knobs.speedBound) weights.latency weights.tracking reserve (joint := some peers)
    let (carried,priorHoles) ← arrivalCharge past room combinedDeficit
    jointRecovered := (fixed + max 0 (carried - priorHoles) - extra) / scale
    unless jointFuture.isFinite && jointRecovered.isFinite &&
        jointFuture ≤ jointRecovered + 1e-8 * (1 + jointFuture) do
      throw "Joint recovery lost value after pricing omitted crossings"
    result := {result with
      jointRecoveryDebit := (extra + priorHoles - omitted) / scale
      paired := debit, jointAllowance := holes, jointPeak := peak
      syncGain := min next ceiling - min result.floor ceiling, floor := next}
  unless result.floor.isFinite do throw "Invalid arrival floor"
  let improved := min ceiling (result.floor + max 0 (result.advanceGain - result.syncGain))
  let best := min ceiling (result.floor + max 0 (result.advanceGain + result.intervalGain - result.syncGain))
  let recovered := min ceiling (result.floor + max 0
    (result.advanceGain + result.intervalGain + result.recoveryGain - result.syncGain))
  let combined := max recovered (min ceiling jointFuture)
  let previous := max combined (min ceiling byDeadline)
  let priorFloor := max previous (min ceiling jointRecovered)
  -- Compare the same witnesses on [0,T). The maximum output rate
  -- caps the remaining floor, after subtracting the common misses.
  let old := max (max result.floor byDeadline) (max jointFuture jointRecovered)
  let gridFloor := max old (max ranked jointRanked)
  let thresholds := max gridFloor (max atThresholds jointThresholds)
  let settled := max thresholds (max repriced jointRepriced)
  let bySpeaker := max settled distinct
  let raw := max bySpeaker localBudgets
  let refund := weights.missed * result.beforeZero
  unless (min ceiling old - priorFloor).abs ≤ 1e-8 * (1 + priorFloor) &&
      refund ≤ old + 1e-8 * (1 + old) && raw.isFinite do
    throw "Pre-capture misses or the unclipped arrival witnesses disagree with the floor"
  return {result with
    floorFromZero := min ceiling (max 0 (raw - refund))
    jointRecoveryGain := priorFloor - previous
    budgetGain := min ceiling gridFloor - min ceiling old, budgetWidth := max result.budgetWidth jointWidth
    thresholdGain := min ceiling thresholds - min ceiling gridFloor
    capGain := min ceiling settled - min ceiling thresholds
    distinctGain := min ceiling bySpeaker - min ceiling settled
    localBudgetGain := min ceiling raw - min ceiling bySpeaker
    floor := min ceiling raw, restartGain := previous - combined, jointAdvanceGain := combined - recovered
    recoveryGain := recovered - best, advanceGain := improved - min result.floor ceiling
    intervalGain := best - improved}

abbrev SymbolId := Nat × Nat
abbrev Held := Std.HashSet (Nat × Nat)

/-- A block is atomic in the kernel's systematic FEC. The simulator keeps
the full transport history independently of the algorithm's bounded cache. -/
def authorize (held : Held) (src k : Nat) (sym : Option SymbolId) : Option SymbolId :=
  sym.filter fun (g,i) =>
    if i < k then held.contains (src,g*k+i)
    else (List.range k).all fun j => held.contains (src,g*k+j)

def recovered (k : Nat) (symbols : List Nat) : List Nat :=
  if symbols.length >= k then List.range k
  else (symbols.filter (· < k)).mergeSort

/-- Strict open lookahead interval from Spec.playable, tested by whole blocks. -/
def playableAt (held : Held) (host bs lookahead : Nat) (y : Float) : Bool := Id.run do
  if y < 0 || !y.isFinite then return false
  let (lo,hi) := blockRange bs lookahead y
  for b in [lo:hi+1] do
    if !held.contains (host,b) then return false
  return true

structure FreshCounts (α : Type) where
  fence : α
  startup : α
  delivery : α
  cache : α
  timing : α
  catchup : α
  deriving Inhabited

def FreshCounts.bump (s : FreshCounts Nat) : FreshMute → FreshCounts Nat
  | .fence => { s with fence := s.fence + 1 }
  | .startup => { s with startup := s.startup + 1 }
  | .delivery => { s with delivery := s.delivery + 1 }
  | .cache => { s with cache := s.cache + 1 }
  | .timing => { s with timing := s.timing + 1 }
  | .catchup => { s with catchup := s.catchup + 1 }

def FreshCounts.total (s : FreshCounts Nat) :=
  s.fence + s.startup + s.delivery + s.cache + s.timing + s.catchup

/-- Repeated demands in a callback share exactly the same receipt tests. -/
structure RequestRun where
  firstSlot : Nat
  asked : Float
  firstOutput : Float
  q : Requests Float
  deliveryMiss : Bool
  count : Nat

def pushRequest (runs : List RequestRun) (k : Nat) (t start : Float) (q : Requests Float)
    (miss : Bool) : List RequestRun :=
  match runs with
  | a :: rest =>
    if a.firstSlot + a.count == k && a.asked == t && a.firstOutput == start &&
        a.q == q && a.deliveryMiss == miss then
      {a with count := a.count + 1} :: rest
    else ⟨k,t,start,q,miss,1⟩ :: runs
  | [] => [⟨k,t,start,q,miss,1⟩]

/-- Among timely, fresh mutes, separate positions barred only by the
incoming playback state from those with no admissible cache interval. -/
structure PositionCounts where
  offered : Nat := 0
  delivery : Nat := 0
  locked : Nat := 0
  first : Nat := 0
  firstLocked : Nat := 0
  firstClosed : Nat := 0
  lastOutput : Option (Nat × Float) := none
  limited : Nat := 0
  skipOnly : Nat := 0
  saveMute : Nat := 0
  saveSkip : Nat := 0
  skipFloor : Nat := 0
  information : Nat := 0
  deriving Inhabited

/-- Compare choices at the same incoming state. A prior command that
missed the device deadline cannot replace the last physical output in
the score. A timely play with zero misses and matching histories is
already minimal and needs no cache scan. -/
private def PositionCounts.compareSlot (q : PositionCounts) (getOffer : Nat → ServiceOffer Float)
    (u : Float) (ctrl : Playout Float) (prev : Option (PlayMemory Float))
    (k : Nat) (played : Option Float) : PositionCounts × Bool := Id.run do
  let actual := slotMisses q.lastOutput k played
  let issued := prev.map fun (i,x,_) => (i,x)
  if actual == 0 && issued == q.lastOutput then return (q,true)
  let firstFit := (getOffer k).firstIn u ctrl prev k
  let floor := min 1 (slotMisses q.lastOutput k firstFit)
  let estimated := slotMisses q.lastOutput k (serviceChoice issued k firstFit)
  return ({ q with
    limited := q.limited + (played.isNone && firstFit.isNone).toNat
    skipOnly := q.skipOnly + (played.isNone && firstFit.isSome && floor == 1).toNat
    saveMute := q.saveMute + (if played.isNone then actual-floor else 0)
    saveSkip := q.saveSkip + (if played.isSome then actual-floor else 0)
    skipFloor := q.skipFloor + (if played.isSome then floor else 0)
    information := q.information + (estimated-floor) },
    floor ≤ actual && floor ≤ estimated)

/-- Disjoint accounting of muted samples in the scored interval. Priority is
deadline, failed transport authorization, missing sync and remaining policy.
This classifies observed decisions, without attributing counterfactual causes. -/
structure Playback where
  samples : FloatArray := FloatArray.empty
  late : Nat := 0
  unavailable : Nat := 0
  stale : Nat := 0
  beforeSync : Nat := 0
  preProbe : Nat := 0
  seenFresh : Bool := false
  policy : Nat := 0
  duringRise : Nat := 0
  causes : FreshCounts Nat := default
  consistent : Bool := true
  runs : List RequestRun := []
  -- Half-open ranges of delivery failures, in reverse sample order.
  deliveryRuns : List (Nat × Nat) := []
  positionRuns : List (Nat × Nat) := []
  positions : PositionCounts := {}
  -- Union of failed delivery and the receiver's forbidden transition interval.
  blockedRuns : List (Nat × Nat) := []
  extraBlocked : Nat := 0
  -- Diagnostic trace of the local command, before any device deadline test.
  commands : ByteArray := ByteArray.empty
  -- From device startup to the score cutoff, including warm-up.
  issuedAdvance : Float := 0
  peakDraw : Float := 0
  erasedPlays : Nat := 0
  -- Timely callbacks with an on-air predecessor and a missing frame
  -- that even the slowest continuous path must reach.
  barriers : Nat := 0
  buffer : BufferScan Float := {}
  coveredSlots : Nat := 0
  deriving Inhabited

private def extendRun (runs : List (Nat × Nat)) (k : Nat) : List (Nat × Nat) :=
  match runs with
  | (i,j) :: rest => if k == j then (i,k+1) :: rest else (k,k+1) :: runs
  | [] => [(k,k+1)]

def recordBlock (line : Timeline) (t : Float) (host bs lookahead : Nat)
    (held : Held) (plays : List (Nat × Float)) (w : Window) (fresh : Bool) (startupEnd : Float)
    (rise : Float × Float) (init : Option (PlayMemory Float))
    (reason : Option (PlayMemory Float) → Nat → Option FreshMute) (p : Playback)
    (probe : Option (Option (PlayMemory Float) → Nat → Option (Requests Float)) := none)
    (awaitingProbe : Option Float := none)
    (switchGap : Nat → Bool := fun _ => false)
    (speed : Option Float := none) (fullRun : Bool := false)
    (room : Option (PlayMemory Float) → Nat → Bool := fun _ _ => false)
    (certificate : Option (Nat → Float → Nat) := none)
    (checkMemory : Option (PlayMemory Float) → Bool := fun _ => true)
    (ctrl : Playout Float := ⟨0,0,0,0⟩)
    (offer : Option (Nat → ServiceOffer Float) := none) : Playback := Id.run do
  let mut rem := plays
  let mut trace := p.samples
  let mut late := p.late
  let mut unavailable := p.unavailable
  let mut stale := p.stale
  let mut preProbe := p.preProbe
  let mut policy := p.policy
  let mut duringRise := p.duringRise
  let mut causes := p.causes
  let mut holes := p.deliveryRuns
  let mut offers := p.positionRuns
  let mut counters := p.positions
  let mut blocked := p.blockedRuns
  let mut extra := p.extraBlocked
  let mut commands := p.commands
  let mut advance := p.issuedAdvance
  let mut peak := p.peakDraw
  let mut erased := p.erasedPlays
  let mut consistent := p.consistent
  let start := line.time trace.size
  let mut runs := p.runs
  let mut last := init
  let mut barriers := p.barriers
  let first := trace.size
  let mut coverage := p.coveredSlots
  let mut untilSlot := first
  let mut rendered := first > 0 && w.inside (line.time (first-1)) && trace[first-1]! ≥ 0
  let mut witness := false
  if let some u := speed then
    if 0 < first && 0 < line.block && t < start && w.inside (line.time (first-1)) &&
        w.inside (line.time (first+line.block-1)) then
      let x := trace[first-1]!
      if x ≥ 0 && bufferBarrier u x lookahead line.block bs (fun n => held.contains (host,n / bs)) then
        barriers := barriers + 1
        witness := true
  for _ in [:line.block] do
    let k := trace.size
    let out := line.time k
    let inside := w.inside out
    let prev := last
    let before := causes.delivery
    let mut broad := false
    let mut y := -1.0
    if let (idx,pos) :: rest := rem then
      if k == idx then
        rem := rest
        y := pos
        consistent := consistent && fresh && pos.isFinite && pos ≥ 0
        if out < w.stop then
          if t >= out then erased := erased + 1
          if let some (j,x,_) := last then
            advance := advance + commandSkip (speed.getD 0) x pos (idx-j-1)
        -- Only a gap can offer a second candidate after the first
        -- cached one failed its timing check.
        if inside && t < out && fresh && last.any (fun prev => k != prev.1+1) then
          consistent := consistent && (reason last k).isNone
        -- Reconstruct the issued pace before the device deadline check.
        -- A jump across a gap supplies no new speed observation.
        let state := match last with
          | some (i,x,v,saved) =>
            (if idx == i+1 then pos-(x+1) else v,
              jumpBalance ctrl (speed.getD 0) x saved (idx-i) pos)
          | none => (0, max 0 ctrl.jumpCap)
        if out < w.stop then peak := max peak (ctrl.jumpCap - state.2)
        last := some (idx,pos,state)
    if inside && probe.isSome then commands := commands.push (if 0 ≤ y then 1 else 0)
    let mut accepted := false
    if t >= out then
      if inside then late := late+1
    else if y >= 0 then
      accepted := playableAt held host bs lookahead y
      if inside && !accepted then unavailable := unavailable+1
    else if inside then
      if fresh then
        policy := policy+1
        match reason last k with
        | some why =>
          if why == .startup then consistent := consistent && out < startupEnd
          causes := causes.bump why
          if why == .delivery then holes := extendRun holes k
          let ok := room prev k
          broad := ok
          let locked := !ok && prev.isSome && room none k
          if ok then offers := extendRun offers k
          counters := { counters with
            offered := counters.offered + ok.toNat
            delivery := counters.delivery + (ok && why == .delivery).toNat
            locked := counters.locked + locked.toNat
            first := counters.first + (first == k && ok).toNat
            firstLocked := counters.firstLocked + (first == k && locked).toNat
            firstClosed := counters.firstClosed + (first == k && !ok && !locked).toNat }
        | none => consistent := false
        if rise.1 ≤ out && out < rise.2 then duringRise := duringRise+1
      else
        stale := stale+1
        if awaitingProbe.any (fun handover => handover ≤ out) then preProbe := preProbe+1
    if let some getOffer := offer then
      if inside && (accepted || broad) then
        let (next,valid) := counters.compareSlot getOffer (speed.getD 0) ctrl prev k
          (if accepted then some y else none)
        consistent := consistent && valid
        counters := next
      if accepted then counters := { counters with lastOutput := some (k,y) }
    if let some query := probe then
      if inside && fresh && t < out then
        let miss := causes.delivery != before
        let gap := switchGap k
        if gap then
          consistent := consistent && y < 0
          if !miss then extra := extra+1
        if gap || miss then blocked := extendRun blocked k
        match query prev k with
        | some q => runs := pushRequest runs k t start q miss
        | none => consistent := consistent && !miss
    if let some reach := certificate then
      if inside && accepted then
        let entry := !rendered
        if k == first || entry then
          let n := if fullRun && k == first then line.block else reach k y
          consistent := consistent && untilSlot ≤ k && 0 < n && k+n ≤ first+line.block
          untilSlot := k+n
        if fullRun || k < untilSlot then coverage := coverage+1
      rendered := inside && accepted
    if (fullRun || k < untilSlot) && !accepted then consistent := false
    trace := trace.push (if accepted then y else -1)
  if witness then
    let mut broken := false
    for i in [first:trace.size] do
      let step := trace[i]! - trace[i-1]!
      if trace[i]! < 0 || step ≤ 0 || 2 ≤ step then broken := true
    consistent := consistent && broken
  let mut buffer := p.buffer
  if let some u := speed then
    if 0 < line.block && w.inside (line.time (trace.size-1)) then
      let k := trace.size-1
      let out := if trace[k]! ≥ 0 then some trace[k]! else none
      buffer := buffer.step u lookahead bs k late (fun n => held.contains (host,n / bs)) out
  consistent := consistent && checkMemory last
  -- Observe every request, including pre-roll. Only scored mutes add to stale.
  let beforeSync := if p.seenFresh then p.beforeSync else stale
  return ⟨trace,late,unavailable,stale,beforeSync,preProbe,p.seenFresh || fresh,
    policy,duringRise,causes,consistent,runs,holes,offers,counters,blocked,extra,commands,
    advance,peak,erased,barriers,buffer,coverage⟩

inductive Due (H R : Nat) where
  | cap (b : Nat)
  | out (r : Fin R) (b : Nat)
  | msg (src dst : Fin H) (msg : AlgMsg (Fin H) R Float) (sym : Option SymbolId) (reach : Float)
  | timer (h : Fin H)

private def dueOrder (x y : Float × Nat × Nat) : Ordering :=
  if x.1 < y.1 then .lt else if y.1 < x.1 then .gt else
    if x.2.1 == y.2.1 then compare x.2.2 y.2.2 else compare x.2.1 y.2.1

abbrev Calendar (H R : Nat) := Std.TreeMap (Float × Nat × Nat) (Due H R) dueOrder

def hostRank (cfg : AlgConfig (Fin H) R Float) (h : Fin H) :=
  if h == cfg.sender then 0 else
    ((List.finRange R).find? fun r => cfg.host r == h).elim (R+1) fun r => 1+r.val

abbrev FirstReceipts := Std.HashMap (Nat × Nat) Float

/-- Counts are output samples, never packets. The rows distinguish
physical obstructions at this particular callback from the remaining
misses. The three columns partition the actual time to complete a window. -/
structure WaitCounts (α : Type) where
  blockedBlock : α
  blockedLater : α
  blockedBeyond : α
  openBlock : α
  openLater : α
  openBeyond : α
  deriving Inhabited

def WaitCounts.total (w : WaitCounts Nat) : Nat :=
  w.blockedBlock + w.blockedLater + w.blockedBeyond + w.openBlock + w.openLater + w.openBeyond

def WaitCounts.add (w : WaitCounts Nat) (n : Nat) : Bool × WaitBand → WaitCounts Nat
  | (true, .withinBlock) => {w with blockedBlock := w.blockedBlock+n}
  | (true, .withinHorizon) => {w with blockedLater := w.blockedLater+n}
  | (true, .beyond) => {w with blockedBeyond := w.blockedBeyond+n}
  | (false, .withinBlock) => {w with openBlock := w.openBlock+n}
  | (false, .withinHorizon) => {w with openLater := w.openLater+n}
  | (false, .beyond) => {w with openBeyond := w.openBeyond+n}

structure ServiceCounts (α : Type) where
  grid : α
  early : α
  slack : α
  lower : α
  upper : α
  floorEarly : α
  floorSlack : α
  scheduled : α
  waits : WaitCounts α
  deriving Inhabited

structure DeadlineDifference where
  firstSlot : Nat
  count : Nat
  delivery : Bool
  grid : Bool
  scheduled : Bool

/-- Evaluate both deadlines after drain, so even a callback that preceded
the grid deadline sees eventual FEC recovery in the grid test. Return
only the disagreements in chronological order. A missing request
between two identical demands must still split the run. -/
def auditRequests (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float) (r : Fin R)
    (limit : Float) (cap : Timeline) (first : FirstReceipts) (runs : List RequestRun)
    (acc : ServiceCounts Nat) (earliest : Nat → Float) : Except String (ServiceCounts Nat × List DeadlineDifference) := do
  let mut a := acc
  let mut differences := []
  let receipt (b : Nat) := first[((cfg.host r).val,b)]?
  for d in runs do
    for q in [d.q.1,d.q.2] do
      if let some q := q then
        for b in [q.blocks.1:q.blocks.2+1] do
          if b ≥ cap.starts.size || (receipt b).isNone &&
              physicalDelay cfg p r cap.starts[b]! limit ≤ q.level then
            throw s!"Drain cannot resolve the grid deadline for speaker {r.val}, block {b}"
    let s := service cfg p r (fun b => cap.starts[b]!) receipt d.asked d.q
    let cutoff := requestFloor cfg r d.firstOutput
    let bound := service cfg p r (fun b => cap.starts[b]!) receipt cutoff d.q
    unless cutoff ≤ d.asked && s.lower ≤ d.deliveryMiss.toNat && d.deliveryMiss.toNat ≤ s.upper &&
        s.upper ≤ bound.upper && bound.grid == s.grid &&
        (cfg.host r == cfg.sender || d.deliveryMiss.toNat == s.upper) do
      throw s!"Receipt times disagree with delivery on speaker {r.val} at {d.asked}"
    if s.grid == d.deliveryMiss || bound.upper != d.deliveryMiss.toNat then
      differences := ⟨d.firstSlot,d.count,d.deliveryMiss,!s.grid,bound.upper != 0⟩ :: differences
    let mut waits := a.waits
    if s.upper != 0 then
      let horizon := min limit (d.asked + p.knobs.maxLat)
      let blockEnd := min horizon (d.asked + cfg.outBlockDur r)
      let some band := requestMiss d.q receipt earliest d.asked blockEnd horizon
        | throw "A charged callback had a complete candidate"
      waits := waits.add d.count band
    a := ⟨a.grid + d.count*s.gridMiss, a.early + d.count*s.early, a.slack + d.count*s.slack,
      a.lower + d.count*s.lower, a.upper + d.count*s.upper, a.floorEarly + d.count*bound.early,
      a.floorSlack + d.count*bound.slack, a.scheduled + d.count*bound.upper, waits⟩
  unless a.waits.total == a.upper do throw "The wait bands must partition the callback charge"
  return (a,differences)

abbrev SenderPrices (R : Nat) := Std.HashMap Nat (List (Fin R × Float))

structure OriginalRecord where
  packet : Original Float
  inputs : LossInputs Float
  number : Nat
  retry : RetryDraw
  ready : Bool
  byProbes : Bool

abbrev Originals := Std.HashMap (Nat × Nat) OriginalRecord

/-- Keep authorized attempts in reverse send order, including losses. -/
structure WireAttempt where
  q : Nat
  i : Nat
  arrival : Option Float
  handed : Option Nat
  timelyMass : (Float → Bool) → Float

abbrev WireGroups := Std.HashMap (Nat × Nat) (List WireAttempt)

structure Recovery where
  initial : Float := 0
  before : Bool := false
  recovered : Bool := false
  attempts : Nat := 0
  remaining : Float := 1
  -- Audit only. Record the score immediately before the opportunity.
  chances : List (ServiceKind × Float × Float) := []
  -- Incoming product on the first actual parity completion, if any.
  parityReceipt : Option Float := none
  copy : Float := 0
  handover : Float := 0
  scheduled : Float := 0
  requested : Float := 0
  parity : Float := 0
  rank : Float := 0
  deriving Inhabited

/-- Test one more symbol against the earlier timely set. Only a copy
or a distinct symbol completing the group earns credit. Stop on the
first success in send order, even when arrivals are out of order. -/
def auditRecovery (k parity b original : Nat) (group : List WireAttempt)
    (timely : Float → Bool) : Recovery := Id.run do
  let mut a : Recovery := {}
  let mut seen : List Nat := []
  for s in group.reverse do
    let how := repair k parity b ((s.i :: seen).contains ·)
    let ok := s.arrival.any timely
    let mass := serviceCredit original s.q how.isSome ok fun _ => s.timelyMass timely
    if how.isSome then
      -- For a lost original, up to and including that ordinal only
      -- actual prior repair counts. Later attempts use the retry law.
      let chance := if s.q ≤ original then ok.toNat.toFloat else mass
      if ok && original < s.q && k ≤ s.i then
        a := {a with parityReceipt := some a.remaining}
      let kind := serviceKind original s.q (s.i == b % k) (decide (k ≤ s.i))
      if 0 < chance then
        a := {a with remaining := remainingProduct a.remaining chance
                     chances := (kind,a.remaining,chance) :: a.chances}
      match kind with
      | .initial => a := {a with initial := a.initial + mass}
      | .copy =>
        a := {a with attempts := a.attempts + 1, copy := a.copy + mass}
        if s.handed == some b then a := {a with handover := a.handover + mass}
        else if s.handed.isSome then a := {a with scheduled := a.scheduled + mass}
        else a := {a with requested := a.requested + mass}
      | .parity => a := {a with attempts := a.attempts + 1, parity := a.parity + mass}
      | .decode => a := {a with attempts := a.attempts + 1, rank := a.rank + mass}
    if ok then
      if how.isSome then return {a with before := s.q ≤ original, recovered := true}
      seen := s.i :: seen
  return a

/-- First integrate the entire reservation on the physical link. Count
missing opportunities due to deadlines and withheld rows separately.
Only actual arrivals can contribute to playback. -/
structure RankCounts where
  potential : Float := 0
  observed : Float := 0
  delayed : Float := 0
  withheld : Float := 0
  unserved : Float := 0
  outside : Float := 0
  deriving Inhabited

def RankCounts.scale (a : RankCounts) (z : Float) : RankCounts :=
  ⟨a.potential*z, a.observed*z, a.delayed*z, a.withheld*z, a.unserved*z, a.outside*z⟩

/-- When feedback did not enable a row, evaluate the physical draw at
the reserved ordinal on the unchanged history. Never enqueue that draw
or count it as delivery. An actual row has to match the slot exactly. -/
def auditRank (dst b k rows : Nat) (protectedLane lost recovered : Bool)
    (packets : Originals) (group : List WireAttempt) (timely : Float → Bool)
    (a : RankCounts) (unused : Nat → Nat → Except String (Option Float) :=
      fun _ _ => .error "No path supplied for an unused repair slot") : Except String RankCounts := do
  let members := protectedGroup k rows b
  if !protectedLane || !members.all (fun m => packets.contains (dst,m)) then
    return {a with outside := a.outside + (lost && recovered).toNat.toFloat}
  let risk m := (packets[(dst,m)]?.map (fun x => x.inputs.risk)).getD 0
  let mass := ((erasureCurve b rows risk members)[rows]?).getD 0
  unless mass.isFinite && 0 ≤ mass && mass ≤ risk b + 1e-12 do
    throw "Invalid probability of recovery by the reserved rows"
  let mut erased := 0
  let mut late := 0
  let mut heldBack := 0
  if lost then
    for m in members do
      let some ⟨packet,_,q,_,_,_⟩ := packets[(dst,m)]? | throw "Missing protected handover"
      let offset := rowOffset k b m
      let (atReceiver,issued) ← if offset == 0 then
          pure ((match packet with | .delivered _ t => some t | _ => none),true)
        else do
          match group.find? (fun w => w.i == k + m%k) with
          | some row =>
            unless row.q == q + offset && row.handed == some m do
              throw "Wrong repair symbol at the reserved packet ordinal"
            pure (row.arrival,true)
          | none => pure (← unused m (q+offset),false)
      match atReceiver with
      | none => erased := erased + 1
      | some t =>
        if !timely t then late := late + 1
        else if !issued then heldBack := heldBack + 1
    unless recovered || rows < erased + late + heldBack do
      throw "A complete timely issued group failed to recover the target"
  let canDecode := lost && erased ≤ rows
  return {
    potential := a.potential + mass, observed := a.observed + canDecode.toNat.toFloat,
    delayed := a.delayed + (canDecode && rows < erased + late).toNat.toFloat,
    withheld := a.withheld + (canDecode && erased + late ≤ rows &&
      rows < erased + late + heldBack).toNat.toFloat,
    unserved := a.unserved + (canDecode && !recovered).toNat.toFloat,
    outside := a.outside + (lost && !canDecode && recovered).toNat.toFloat }

structure GroupCounts where
  potential : Float := 0
  observed : Float := 0
  parityShort : Float := 0
  dataLate : Float := 0
  outsideRepair : Float := 0
  deriving Inhabited

def GroupCounts.scale (a : GroupCounts) (z : Float) : GroupCounts :=
  ⟨a.potential*z,a.observed*z,a.parityShort*z,a.dataLate*z,a.outsideRepair*z⟩

/-- Only complete groups of retained, scored originals receive an
analytical credit. Outside repairs include partial groups at the endpoints.
All comparisons use this block's deadline, even for other data symbols. -/
def auditGroup (dst b k rows : Nat) (protectedLane lost recovered : Bool)
    (packets : Originals) (group : List WireAttempt) (timely : Float → Bool)
    (totals : Array GroupCounts) : Except String (Array GroupCounts) := do
  let members := erasureGroup k b
  let complete := protectedLane && members.all (fun m => packets.contains (dst,m))
  let risk m := (packets[(dst,m)]?.map (fun x => x.inputs.risk)).getD 0
  let count := if complete && lost then members.countP (fun m =>
    match packets[(dst,m)]? with
    | some ⟨.lost _,_,_,_,_,_⟩ => true
    | _ => false) else 0
  let received := if complete && lost && !recovered then
      (List.range rows).countP fun j =>
        group.any fun s => s.i == k+j && s.arrival.any timely
    else 0
  let curve := if complete then erasureCurve b rows risk members else List.replicate (rows+1) 0
  let mut acc := if totals.isEmpty then Array.replicate (rows+1) ({} : GroupCounts) else totals
  let mut n := 0
  let mut last := 0.0
  for mass in curve do
    unless last ≤ mass + 1e-12 && mass ≤ risk b + 1e-12 do
      throw "Invalid cumulative group loss mass"
    last := mass
    let eligible := complete && lost && count ≤ n
    acc := acc.modify n fun a => {
      potential := a.potential + mass
      observed := a.observed + eligible.toNat.toFloat
      parityShort := a.parityShort + (eligible && !recovered && received < count).toNat.toFloat
      dataLate := a.dataLate + (eligible && !recovered && count ≤ received).toNat.toFloat
      outsideRepair := a.outsideRepair + (lost && !eligible && recovered).toNat.toFloat }
    n := n + 1
  unless n == rows + 1 do throw "Missing erasure thresholds"
  return acc

/-- Independent of the controller. Sweep one halving of the risk
budget per allocated row. The theorem allows every budget in [0,1]. -/
def protectionBudget (i : Nat) : Float := Float.pow 0.5 i.toFloat

structure ProtectionCounts where
  shortfall : Float := 0
  noChance : Float := 0
  protectedMiss : Float := 0
  credit : Float := 0
  omitted : Float := 0
  crossing : Float := 0
  later : Float := 0
  laterParity : Float := 0
  observedParity : Float := 0
  deriving Inhabited

def ProtectionCounts.scale (a : ProtectionCounts) (z : Float) : ProtectionCounts :=
  ⟨a.shortfall*z,a.noChance*z,a.protectedMiss*z,a.credit*z,a.omitted*z,a.crossing*z,a.later*z,
    a.laterParity*z,a.observedParity*z⟩

def auditProtection (rows : Nat) (gain : Recovery) (counts : Array ProtectionCounts) :
    Except String (Array ProtectionCounts) := do
  unless 0 ≤ gain.remaining && gain.remaining ≤ 1 do throw "Invalid remaining product"
  let init := if counts.isEmpty then Array.replicate (rows+1) ({} : ProtectionCounts) else counts
  return init.mapIdx fun i x =>
    let e := protectionBudget i
    let w := protection e gain.remaining
    -- Audit the full trace so the discarded tail is measured directly.
    -- Each packet uses the product *before* that packet, even at equality.
    let a := gain.chances.foldl (fun acc (kind,prior,mass) =>
      let clipped := cappedCredit e prior mass
      let kept := throughCredit e prior mass
      let later := mass - kept
      {acc with credit := acc.credit + clipped, omitted := acc.omitted + (mass - clipped)
                crossing := acc.crossing + (kept - clipped), later := acc.later + later
                laterParity := acc.laterParity + serviceShare .parity kind later}) x
    {a with
     observedParity := x.observedParity + (gain.parityReceipt.any (· ≤ e)).toNat.toFloat
     shortfall := x.shortfall + (1-w)
     noChance := x.noChance + (if gain.remaining == 1 then 1-e else 0)
     protectedMiss := x.protectedMiss + (!gain.recovered && gain.remaining ≤ e).toNat.toFloat}

structure PhysicalCounts (α : Type) where
  capture : α
  handover : α
  gate : α
  outage : α
  storm : α
  mac : α
  drop : α
  transit : α
  receiver : α
  recoveredLoss : α
  recoveredOther : α
  copy : α
  decode : α
  lostOnWire : α
  repairedOnWire : α
  overrun : α
  overrunSaved : α
  residualLate : α
  overrunRisk : Float
  risk : Float
  disruption : Float
  overlap : Float
  priorRepair : α
  attempts : α
  copyMass : Float
  rankMass : Float
  initialMiss : Float
  laterCopy : Float
  handoverCopy : Float
  scheduledCopy : Float
  requestedCopy : Float
  laterParity : Float
  laterRank : Float
  outside : α
  impossible : α
  openLoss : α
  openDelay : α
  protectionCounts : Array ProtectionCounts
  groups : Array GroupCounts
  rank : RankCounts
  deriving Inhabited

def PhysicalCounts.total {α : Type} [Add α] (a : PhysicalCounts α) :=
  a.capture + a.handover + a.gate + a.outage + a.storm + a.mac + a.drop + a.transit + a.receiver

def PhysicalCounts.bump (a : PhysicalCounts Nat) (why : Failure) (n : Nat) :=
  match why with
  | .capture => {a with capture := a.capture+n}
  | .handover => {a with handover := a.handover+n}
  | .gate => {a with gate := a.gate+n}
  | .loss .outage => {a with outage := a.outage+n}
  | .loss .storm => {a with storm := a.storm+n}
  | .loss .mac => {a with mac := a.mac+n}
  | .loss .drop => {a with drop := a.drop+n}
  | .transit => {a with transit := a.transit+n}
  | .receiver => {a with receiver := a.receiver+n}

/-- Test original arrivals against the same prices and the independently
maintained transport history. Recovery can happen before a delayed original. -/
def auditPhysical (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float) (r : Fin R)
    (cap : Device) (prices : SenderPrices R) (first : FirstReceipts) (packets : Originals) (wire : WireGroups)
    (expected : Nat) (acc : PhysicalCounts Nat) (earliest : Float → Float := id)
    (unused : Nat → Nat → Except String (Option Float) :=
      fun _ _ => .error "No path supplied for an unused repair slot") :
    Except String (PhysicalCounts Nat) := do
  let mut a := acc
  let dst := (cfg.host r).val
  let protectedLane := freshCapacity cfg p && cfg.host r != cfg.sender
  for (b,levels) in prices do
    let handed := cap.callbacks[b]!.atT
    let original := if cfg.host r == cfg.sender then none else packets[(dst,b)]?
    if protectedLane && original.isSome != cap.kept cfg.capBuffer b then
      throw s!"Fresh lane and capture disagree at speaker {r.val}, block {b}"
    let packet := if cfg.host r == cfg.sender then Original.delivered handed handed
      else (original.map OriginalRecord.packet).getD .unsent
    let level := gridSnap p (assocGet levels r 0)
    let actual := meetsGrid cfg p r (fun j => cap.line.starts[j]!) (fun j => first[(dst,j)]?) b level
    -- A missed sender deadline need not be a missed playback sample.
    -- Separate the portion no alternative packet could rescue at this price.
    -- Beyond this point every grid level has expired, even with zero hardware lead.
    let ready := min (handed + p.knobs.maxLat) (earliest handed)
    let part := deadlineCounts (physicalDelay cfg p r cap.line.starts[b]! ready)
      level packet actual
    if actual && part.impossible != 0 then
      throw s!"Impossible deadline met at speaker {r.val}, block {b}"
    a := {a with impossible := a.impossible + cfg.capBlock * part.impossible
                 openLoss := a.openLoss + cfg.capBlock * part.openLoss
                 openDelay := a.openDelay + cfg.capBlock * part.openDelay}
    -- Include every original sent, even when the handover itself was late.
    -- The send decision precedes both loss draws. A later repair can depend on the loss.
    if let some ⟨sent,x,q,retry,_,_⟩ := original then
      let union := (if x.outage || x.storm then 1.0 else 0.0) + x.mac + x.drop
      unless x.risk ≥ 0 && x.risk ≤ 1 && x.risk ≤ union &&
          x.quietMac ≤ x.mac + 1e-12 && x.disruption ≤ x.risk &&
          (x.risk - x.disruption - (x.quietMac + (1-x.quietMac)*x.drop)).abs ≤ 1e-12 do
        throw "Invalid original packet probability"
      a := {a with
        risk := a.risk + cfg.capBlock.toFloat * x.risk,
        disruption := a.disruption + cfg.capBlock.toFloat * x.disruption,
        overlap := a.overlap + cfg.capBlock.toFloat * (union - x.risk)}
      let group := wire.getD (dst,b / p.fecK) []
      let gain := auditRecovery p.fecK p.fecParities b q group fun t =>
        physicalDelay cfg p r cap.line.starts[b]! t ≤ level
      if (x.outage || x.storm) && gain.handover != 0 then
        throw s!"Shared loss earned immediate credit at speaker {r.val}, block {b}"
      unless gain.recovered == actual do
        throw s!"First recovery disagrees with receiver at speaker {r.val}, block {b}"
      unless gain.initial ≥ 0 && gain.initial ≤ 1 + 1e-12 && gain.copy ≥ 0 && gain.parity ≥ 0 && gain.rank ≥ 0 do
        throw "Invalid deadline probability"
      unless gain.handover ≥ 0 && gain.scheduled ≥ 0 && gain.requested ≥ 0 &&
          (gain.copy - (gain.handover + gain.scheduled + gain.requested)).abs ≤ 1e-12 * (1 + gain.copy) do
        throw "Immediate, scheduled and requested credits must partition the copy credit"
      a := {a with
        initialMiss := a.initialMiss + (1 - gain.initial) * cfg.capBlock.toFloat,
        laterCopy := a.laterCopy + gain.copy * cfg.capBlock.toFloat,
        handoverCopy := a.handoverCopy + gain.handover * cfg.capBlock.toFloat,
        scheduledCopy := a.scheduledCopy + gain.scheduled * cfg.capBlock.toFloat,
        requestedCopy := a.requestedCopy + gain.requested * cfg.capBlock.toFloat,
        laterParity := a.laterParity + gain.parity * cfg.capBlock.toFloat,
        laterRank := a.laterRank + gain.rank * cfg.capBlock.toFloat}
      let lost := match sent with
        | .lost _ => true
        | _ => false
      -- Same disjoint split as lintegral_selectedLate_retry_balance.
      -- A later repair can depend on this send. Keep that event realized.
      let slack := max 0 (level - physicalDelay cfg p r cap.line.starts[b]! handed)
      let over := !lost && slack < retry.spent
      let mass := retry.risk x slack
      unless 0 ≤ mass && x.risk + mass ≤ 1 + 1e-12 do
        throw "Loss and surviving retry probabilities exceed one"
      if let .delivered _ observed := sent then
        if over && physicalDelay cfg p r cap.line.starts[b]! observed ≤ level then
          throw "A retry overran its deadline but the original arrived on time"
      a := {a with
        overrun := a.overrun + over.toNat * cfg.capBlock,
        overrunSaved := a.overrunSaved + (over && actual).toNat * cfg.capBlock,
        residualLate := a.residualLate + (!lost && !over && !actual).toNat * cfg.capBlock,
        overrunRisk := a.overrunRisk + mass * cfg.capBlock.toFloat}
      let groups ← auditGroup dst b p.fecK p.fecParities protectedLane lost actual packets group
        (fun t => physicalDelay cfg p r cap.line.starts[b]! t ≤ level) a.groups
      let rank ← auditRank dst b p.fecK p.fecParities protectedLane lost actual packets group
        (fun t => physicalDelay cfg p r cap.line.starts[b]! t ≤ level) a.rank unused
      a := {a with groups,rank}
      if let .lost _ := sent then
        let protectionCounts ← auditProtection p.fecParities gain a.protectionCounts
        a := {a with
          protectionCounts, priorRepair := a.priorRepair + gain.before.toNat * cfg.capBlock,
          attempts := a.attempts + gain.attempts * cfg.capBlock,
          copyMass := a.copyMass + gain.copy * cfg.capBlock.toFloat,
          rankMass := a.rankMass + (gain.parity + gain.rank) * cfg.capBlock.toFloat,
          lostOnWire := a.lostOnWire + cfg.capBlock,
          repairedOnWire := a.repairedOnWire + (if actual then cfg.capBlock else 0)}
    else if !actual then
      a := {a with outside := a.outside + cfg.capBlock}
    match failure cfg p r cap.line.starts[b]! handed level (cap.kept cfg.capBuffer b) packet with
    | none =>
      unless actual do throw s!"Timely systematic packet absent at speaker {r.val}, block {b}"
    | some why =>
      a := a.bump why cfg.capBlock
      let group := wire.getD (dst,b / p.fecK) []
      let arrived (i : Nat) := group.any fun s =>
        i == s.i && s.arrival.any fun t => physicalDelay cfg p r cap.line.starts[b]! t ≤ level
      let how := repair p.fecK p.fecParities b arrived
      unless how.isSome == actual do
        throw s!"Wire recovery disagrees with receiver at speaker {r.val}, block {b}"
      if let some reason := how then
        a := match reason with
          | .copy => {a with copy := a.copy + cfg.capBlock}
          | .decode => {a with decode := a.decode + cfg.capBlock}
        match why with
        | .loss _ => a := {a with recoveredLoss := a.recoveredLoss + cfg.capBlock}
        | _ => a := {a with recoveredOther := a.recoveredOther + cfg.capBlock}
  unless a.impossible + a.openLoss + a.openDelay == expected do
    throw "Earliest observation split disagrees with sender grid misses"
  unless a.total == expected + a.recoveredLoss + a.recoveredOther do
    throw "Physical charges disagree with sender grid misses"
  unless expected + a.repairedOnWire + a.overrunSaved ==
      a.lostOnWire + a.overrun + a.residualLate + a.outside do
    throw "Loss, retry overruns, repairs and remaining deadlines do not balance"
  unless a.lostOnWire ≤ expected + a.repairedOnWire do
    throw "An unrepaired packet loss was omitted from the sender grid"
  return a

structure DemandCounts (α : Type) where
  nominal : α
  unused : α
  excess : α
  credit : α
  boundary : α
  unpositioned : α
  reprice : α
  fringe : α
  overlap : α
  unfilled : α
  upper : α
  deriving Inhabited

/-- Charge actual sender prices at handover. The preceding receipt audit checks
the capture indices and both receiver deadlines. Count endpoints even for
successful requests, then check the bound independently per speaker. -/
def auditDemand (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float) (r : Fin R)
    (limit : Float) (cap : Timeline) (first : FirstReceipts) (prices : SenderPrices R)
    (runs : List RequestRun) (expected : Nat) (acc : DemandCounts Nat) :
    Except String (DemandCounts Nat) := do
  let receipt (b : Nat) := first[((cfg.host r).val,b)]?
  let price (b : Nat) := prices[b]?.map fun levels => gridSnap p (assocGet levels r 0)
  let ready := meetsGrid cfg p r (fun b => cap.starts[b]!) receipt
  let mut uses := Array.replicate cap.starts.size 0
  let mut a := acc
  let mut hits := 0
  let mut grid := 0
  let mut credit := 0
  let mut spill := 0
  for d in runs do
    let ok := served d.q ready
    grid := grid + d.count * (!ok).toNat
    if let some w := focusWindow d.q then
      let b := w.blocks.2
      uses := uses.modify b (· + d.count)
      for j in [w.blocks.1:b] do
        if senderLate price ready j then a := {a with overlap := a.overlap + d.count}
    credit := credit + d.count * saved price ready (some d.q) ok
    if let some why := correction price ready (some d.q) ok then
      spill := spill + d.count
      a := match why with
        | .boundary => {a with boundary := a.boundary + d.count}
        | .unpositioned => {a with unpositioned := a.unpositioned + d.count}
        | .reprice => {a with reprice := a.reprice + d.count}
        | .fringe => {a with fringe := a.fringe + d.count}
  let mut charge := 0
  for (b,levels) in prices do
    let level := gridSnap p (assocGet levels r 0)
    if b ≥ cap.starts.size || (receipt b).isNone &&
        physicalDelay cfg p r cap.starts[b]! limit ≤ level then
      throw s!"Drain cannot resolve sender price for speaker {r.val}, block {b}"
    if senderLate price ready b then
      let n := uses[b]!
      hits := hits + n
      charge := charge + blockCharge cfg.capBlock n
      a := {a with
        nominal := a.nominal + cfg.capBlock,
        unused := a.unused + (if n == 0 then cfg.capBlock else 0),
        excess := a.excess + (n - cfg.capBlock),
        unfilled := a.unfilled + (if n == 0 then 0 else cfg.capBlock - n)}
  unless grid == expected && grid + credit == hits + spill &&
      hits + (a.unfilled - acc.unfilled) == charge &&
      charge + (a.unused - acc.unused) == (a.nominal - acc.nominal) + (a.excess - acc.excess) do
    throw s!"Demand charges disagree with receipt audit for speaker {r.val}"
  return {a with credit := a.credit + credit, upper := a.upper + (charge + spill - credit)}

structure Decision (R : Nat) where
  oldSwitch : Nat
  newSwitch : Nat
  previous : List (Fin R × Float)
  pastStart : Nat
  start : Nat
  target : Float
  factors : List (List Float)
  risks : List (List Float)
  reported : List (List Float)
  levels : List Float
  raw : List Float
  renewal : Float
  priorCap : Float
  excludedPrior : Float

def snapshot (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float) (pastStart : Nat)
    (old st : AlgState (Fin H) R Float) : Decision R :=
  let stats := (List.finRange R).map (decisionStats p old st)
  let rows := (List.finRange R).map fun r =>
    speakerMissFactor cfg p st.edges st.lastTarget r
      (stats.getD r.val (AlgSpeakerStats.empty p.knobs.latGrid))
  let risks := (List.finRange R).map fun r =>
    speakerMissRisk cfg p st.edges r (stats.getD r.val (AlgSpeakerStats.empty p.knobs.latGrid))
  let cap := ((List.finRange R).map fun r => decisionPriorCharge cfg p st.edges st.lastTarget r
    (stats.getD r.val (AlgSpeakerStats.empty p.knobs.latGrid))).sum
  let raw := chooseLevelsHystRawList cfg p st.edges st.lastTarget (decisionStats p old st) old.levels
  ⟨old.switchFrame, st.switchFrame, old.levels, pastStart, old.capCount, st.lastTarget, rows, risks,
    stats.map (rawTable p.knobs.latGrid),
    (List.finRange R).map (fun r => assocGet st.levels r 0), raw, probeRenewal cfg p st.edges, cap,
    ((List.finRange R).map fun r => priorCharge cfg p r
      (stats.getD r.val (AlgSpeakerStats.empty p.knobs.latGrid))).sum - cap⟩

/-- Source blocks are grouped by the sender's commitment boundaries. Delayed
recovery is credited once, even if learned by the sender in a later epoch. -/
def physicalTable (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float)
    (cap : Timeline) (first : FirstReceipts) (lo hi : Nat) : List (List Float) :=
  (List.finRange R).map fun r => Id.run do
    let mut stats := AlgSpeakerStats.empty p.knobs.latGrid
    for b in [lo:hi] do
      stats := physicalBlock cfg p r cap.starts[b]! first[((cfg.host r).val,b)]? stats
    return rawTable p.knobs.latGrid stats

/-- Compare the projected forecast winner with the upward part of
the best reachable command. The audit alone sees future arrivals. -/
structure WaitingAudit where
  cost : WaitingCost Float := ⟨0,0,0⟩
  bound : Float := 0
  error : Float := 0
  margin : Float := 0
  slack : Float := 0
  prior : Float := 0
  reporting : Float := 0
  drift : Float := 0
  joint : Float := 0

private def WaitingAudit.add (a b : WaitingAudit) (f : Float) : WaitingAudit :=
  ⟨⟨a.cost.refit + f*b.cost.refit, a.cost.envelope + f*b.cost.envelope,
    a.cost.priced + f*b.cost.priced⟩, a.bound + f*b.bound,
    a.error + f*b.error, a.margin + f*b.margin, a.slack + f*b.slack,
    a.prior + f*b.prior, a.reporting + f*b.reporting, a.drift + f*b.drift, a.joint + f*b.joint⟩

private def auditWaiting (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float)
    (d : Decision R) (past future : List (List Float)) (best : Fin R → Float)
    (reachable : List Float) (ceiling tol : Float) : Except String WaitingAudit := do
  let row := fun (t : List (List Float)) (r : Fin R) => t.getD r.val []
  let x := projectOffer cfg p d.previous best
  let z := fun r => max (x r) (reachable.getD r.val 0)
  let score := fun q y => evalBayesErmScoreList cfg p q d.target ((List.finRange R).map y)
  let movement := fun a b => waitingError cfg p (row a) (row b) x z
  let cost := waitingCost cfg p d.previous (row d.factors) (row future) d.target best
  let margin := score d.factors z - score d.factors x + cost.refit
  let slack := score future x - score future z - ceiling
  let joint := score future x - score future (chooseLater cfg p (row future) d.target x)
  let error := movement d.factors future
  let prior := movement d.factors d.reported
  let reporting := movement d.reported past
  let drift := movement past future
  unless cost.bound.isFinite && -tol ≤ cost.refit && -tol ≤ cost.envelope &&
      -tol ≤ margin && -tol ≤ slack && error ≤ cost.envelope + tol &&
      joint.isFinite && ceiling + slack ≤ joint + tol && joint ≤ cost.bound + tol &&
      (prior + reporting + drift - error).abs ≤ tol &&
      (cost.refit + error - margin - slack - ceiling).abs ≤ tol &&
      (!(d.previous.isEmpty || allowDownwardJump cfg p) || cost.refit.abs ≤ tol) do
    throw s!"Waiting cost at {d.start} disagrees with ceiling {ceiling}, refit={cost.refit}, error={error}, margin={margin}, slack={slack}"
  return ⟨cost,cost.bound,error,margin,slack,prior,reporting,drift,joint⟩

/-- Only the projected forecast vector identifies a cell. Neither the
subsequent deliveries nor the duration are known when selecting it. -/
structure WaitingCase where
  start : List Float
  outcome : WaitingSample Float
  joint : Float

/-- Within the sender's common-deadline offers, isolate what changes if
the timing terms accrue only on delivery. Both searches keep the same
forecast of misses. Neither alters the played trajectory. -/
private structure CommonOffer where
  ordinary : Nat
  covered : Nat
  ordinaryCost : Float
  coveredCost : Float
  gain : Float
  extraTiming : Float
  alternativeTiming : Float

/-- At the sender's minimum a switch cannot save more than the increase
in excess timing charges. Both deadlines use the same miss risks. -/
private def CommonOffer.priced (o : CommonOffer) (tol : Float) : Bool :=
  o.gain.isFinite && o.extraTiming.isFinite && o.alternativeTiming.isFinite &&
    0 ≤ o.gain && -tol ≤ o.extraTiming && o.gain + o.extraTiming ≤ o.alternativeTiming + tol

private def commonCosts (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float)
    (target : Float) (factors risks : List (List Float)) (j : Nat) : Float × Float :=
  let level := gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat j
  let (_,latency,tracking) := frameCosts #[some level] 0 target 1
  let time := p.weights.latency * latency + p.weights.tracking * tracking
  let mean (rows : List (List Float)) := levelMean fun r : Fin R => (rows.getD r.val []).getD j 1
  let prob := mean risks
  (time + forecastMissPrice cfg p * mean factors,
    (1 - prob) * time + p.weights.missed * cfg.rate * prob)

private def commonOffer (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float)
    (target : Float) (factors risks : List (List Float)) : CommonOffer :=
  let g := max 1 p.knobs.latGrid
  let scores := (List.range (g+1)).toArray.map (fun j => commonCosts cfg p target factors risks j)
  let (a,before) := cheapestCap g fun j => scores[j]!.1
  let (b,after) := cheapestCap g fun j => scores[j]!.2
  let gain := scores[a]!.2 - after
  -- Leave the price comparison unchanged on ties, including all-miss rows.
  let chosen := if gain > 0 then b else a
  ⟨a, chosen, before, after, gain, before - scores[a]!.2, scores[chosen]!.1 - after⟩

structure CommonAudit where
  changed : Float := 0
  belowSilence : Float := 0
  gain : Float := 0
  futureGain : Float := 0
  extraTiming : Float := 0
  alternativeTiming : Float := 0

structure WindowAudit where
  terms : WindowTerms Float := ⟨0,0,0,0,0,0,0⟩
  uncovered : Nat := 0
  priorCap : Float := 0
  excludedPrior : Float := 0
  restoredTiming : Float := 0
  intervalCap : Float := 0
  directBound : Float := 0
  rawGap : Float := 0
  floorCap : Float := 0
  gridShift : Float := 0
  fractionalShift : Float := 0
  retained : Float := 0
  heldDelay : Float := 0
  lateDebit : Float := 0
  lateCap : Float := 0
  pricedLateCap : Float := 0
  winningFee : Float := 0
  limiterShift : Float := 0
  waiting : WaitingAudit := {}
  menu : MenuLoss Float := ⟨0,0,0,0,0,0,0⟩
  openingRegret : Float := 0
  openingRestriction : Float := 0
  openingCommonCap : Float := 0
  pricedFrames : Float := 0
  waitingFrames : Float := 0
  outsideFrames : Float := 0
  scoreSaved : Float := 0
  capCredit : Float := 0
  holdCeiling : Float := 0
  bufferPrice : Float := 0
  jumpGain : Float := 0
  switchCap : Float := 0
  recoveryOffers : Nat := 0
  deferredFill : Float := 0
  paidRetention : Float := 0
  paidTail : Float := 0
  proposalReserve : Float := 0
  renewalCredit : Float := 0
  holdCap : Float := 0
  pricedBound : Float := 0
  grossRise : Float := 0
  netRise : Float := 0
  riseLimit : Float := 0
  fullBuffer : Float := 0
  unpaid : Float := 0
  unpaidLimit : Float := 0
  fillLimit : Float := 0
  fillSaving : Float := 0
  roundSaving : Float := 0
  revisions : Float := 0
  recurring : Float := 0
  prefixUnpaid : Float := 0
  prefixDeferred : Float := 0
  prefixAllowance : Float := 0
  prefixRefund : Float := 0
  firstShare : Float := 0
  jointFrames : Float := 0
  examples : List WaitingCase := []
  common : CommonAudit := {}

/-- Average over all scored capture blocks and speakers. Blocks before the
first sender decision contribute zero to this decision-only diagnostic and
are counted separately. They still enter the playback cost unconditionally. -/
def auditWindows (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float) (w : Window)
    (cap : Timeline) (first : FirstReceipts) (ds : Array (Decision R))
    (prices : SenderPrices R := ∅) : Except String WindowAudit := do
  if w.drain < p.knobs.maxLat then throw "Window audit needs drain >= maxLat"
  let start := w.firstScoredBlock cap
  let mut stop := start
  while stop+1 < cap.starts.size && cap.starts[stop]! < w.stop do stop := stop+1
  let mut uncovered := stop-start
  let mut priorCap := 0.0
  let mut excludedPrior := 0.0
  let mut restoredTiming := 0.0
  let mut intervalCap := 0.0
  let mut directBound := 0.0
  let mut rawGap := 0.0
  let mut floorCap := 0.0
  let mut gridShift := 0.0
  let mut fractionalShift := 0.0
  let mut retained := 0.0
  let mut heldDelay := 0.0
  let mut lateDebit := 0.0
  let mut lateCap := 0.0
  let mut pricedLateCap := 0.0
  let mut winningFee := 0.0
  let mut limiterShift := 0.0
  let mut waiting : WaitingAudit := {}
  let mut common : CommonAudit := {}
  let mut examples := []
  let mut menu := ({} : WindowAudit).menu
  let mut openingRegret := 0.0
  let mut openingRestriction := 0.0
  let mut openingCommonCap := 0.0
  let mut failures := 0
  let mut matchedLate := 0
  let mut handoverLate := 0
  for (b,levels) in prices do
    for r in List.finRange R do
      let ok := meetsGrid cfg p r (fun k => cap.starts[k]!) (fun k => first[((cfg.host r).val,k)]?)
      if !ok b (gridSnap p (assocGet levels r 0)) then handoverLate := handoverLate + 1
  let onTime := List.replicate R (onTimeTable p.knobs.latGrid)
  let penalty := forecastMissPrice cfg p
  let mut scoreSaved := 0.0
  let mut capCredit := 0.0
  let mut holdCeiling := 0.0
  let mut bufferPrice := 0.0
  let mut jumpGain := 0.0
  let mut switchCap := 0.0
  let mut recoveryOffers := 0
  let mut deferredFill := 0.0
  let mut paidTotal := 0.0
  let mut paidTail := 0.0
  let mut proposalReserve := 0.0
  let mut renewalCredit := 0.0
  let mut holdCap := 0.0
  let mut pricedBound := 0.0
  let mut grossRise := 0.0
  let mut netRise := 0.0
  let mut riseLimit := 0.0
  let mut fullBuffer := 0.0
  let mut unpaid := 0.0
  let mut unpaidLimit := 0.0
  let mut fillLimit := 0.0
  let mut fillSaving := 0.0
  let mut roundSaving := 0.0
  let lastFrame := natFloor (w.stop * cfg.rate)
  let mut prefixAdded := 0.0
  let mut prefixUnpaid := 0.0
  let mut prefixDeferred := 0.0
  let mut prefixAllowance := 0.0
  let mut prefixRefund := 0.0
  let mut revisions := 0
  let mut acc := ({} : WindowAudit).terms
  for h : ix in [:ds.size] do
    let d := ds[ix]
    if let some prior := ds[ix-1]? then
      if prior.start > d.start then throw "Out of order sender commitments"
    let actual := (List.finRange R).map fun r => (r,d.levels.getD r.val 0)
    let added := addedDelay d.previous actual
    for r in List.finRange R do
      let old := assocGet d.previous r 0
      let proposed := d.raw.getD r.val 0
      let next := assocGet actual r 0
      if !allowDownwardJump cfg p then
        let spent := (revised d.previous actual).toNat.toFloat * drainStep p
        unless old ≤ next + spent + 1e-8 do
          throw s!"Command drained too quickly at {d.start}, speaker {r.val}"
      unless max 0 (next - old) == max 0 (proposed - old) do
        throw s!"Descent limiter changed the fill at {d.start}, speaker {r.val}"
    let net := totalDelay actual - totalDelay d.previous
    let delayCredit := delayBalance cfg p actual d.newSwitch - delayBalance cfg p d.previous d.oldSwitch
    unless net ≤ added + 1e-8 && added ≤ delayCredit + 1e-8 do
      throw s!"Unfunded delay change at {d.start}, added={added}, allowance={delayCredit}"
    unless 0 ≤ d.renewal && d.renewal ≤ renewalShare p.knobs.ermRoundDur &&
        startupShare cfg p ≤ openingShare cfg p d.renewal && openingShare cfg p d.renewal ≤ 1 do
      throw "Opening charge outside the prior or speed limits"
    let posted := largeStepPrice cfg p d.renewal d.previous (fun r => d.raw.getD r.val 0)
    let due := unpricedFill cfg p d.previous actual posted
    let residual := residualLimit cfg p d.previous actual (fun r => d.raw.getD r.val 0) d.renewal
    unless residual ≤ residualRise cfg p d.previous actual + 1e-8 do
      throw s!"Price limit increased the refill allowance at {d.start}"
    let capacity := residualBalance cfg p actual d.newSwitch - residualBalance cfg p d.previous d.oldSwitch
    unless residual ≤ capacity + 1e-8 && (allowDownwardJump cfg p || residual ≤ delayCredit + 1e-8) do
      throw s!"Inconsistent refill balance at {d.start}"
    let available := p.weights.missed * cfg.rate * residual
    let epsilon := 1e-8 * (1 + p.weights.missed * cfg.rate * added)
    unless due.isFinite && -epsilon ≤ due && due ≤ available + epsilon do
      throw s!"Unpriced increase at {d.start}, due={due}, allowance={available}"
    if d.previous.isEmpty && (available - due).abs > epsilon then
      throw s!"Uncredited opening payment at {d.start}, due={due}, allowance={available}"
    if d.newSwitch ≤ lastFrame then
      prefixAdded := prefixAdded + added
      prefixUnpaid := prefixUnpaid + due
      if d.previous != actual then
        prefixAllowance := prefixAllowance + available
      else
        unless due ≤ epsilon do throw s!"Unchanged levels incurred unpaid fill at {d.start}"
      if revised d.previous actual then revisions := revisions + 1
    -- Even a zero-length tenure can commit a new set of levels.
    let best := chooseBayesErmList cfg p d.factors d.target
    let score := evalBayesErmScoreList cfg p d.factors d.target
    if d.previous.isEmpty then
      let lim := openingLimit cfg p d.renewal d.target (fun r => d.factors.getD r.val [])
      let horizon := R.toFloat * p.knobs.maxLat
      unless lim.isFinite && d.levels.sum ≤ lim + 1e-8 && lim ≤ horizon + 1e-8 do
        throw s!"Initial fill outside forecast limit at {d.start}, fill={d.levels.sum} limit={lim}"
      let refund := openingRefund cfg p lim
      unless 0 ≤ refund && residual + refund ≤ capacity + 1e-8 do
        throw s!"Unfunded opening refund at {d.start}"
      if d.newSwitch ≤ lastFrame && !actual.isEmpty then
        prefixRefund := prefixRefund + p.weights.missed * cfg.rate * refund
    let threshold := capPrice cfg p d.renewal d.previous (fun r => best.getD r.val 0)
    let old := (List.finRange R).map (previousGrid p d.previous)
    let gain := score old - score best
    if !d.previous.isEmpty && !allowDownwardJump cfg p &&
        bufferCost cfg p d.previous (fun r => best.getD r.val 0) == 0 && gain > 0 then
      unless threshold == 0 && d.raw == best do
        throw s!"Profitable gradual descent stalled before the rate limiter at {d.start}"
    let base := chooseLevelsHystBaseList cfg p d.factors d.target d.previous best
    let (selected,credit) := refineLevelsList cfg p d.renewal d.factors d.target d.previous best base
    let initial := initialPrice cfg p d.renewal d.previous (fun r => base.getD r.val 0)
    let proposed := fun r : Fin R => best.getD r.val 0
    let statusQuo := fun r : Fin R => base.getD r.val 0
    let forecast := fun lv => score ((List.finRange R).map lv)
    let incumbent := proposalPrice cfg p d.renewal d.previous proposed statusQuo forecast
    let saved := score base + incumbent - score d.raw
    let hold := switchBudget d.previous.isEmpty initial threshold gain - saved
    let limit := commandLimit cfg p
    let ceiling := capPrice cfg p (renewalShare p.knobs.ermRoundDur) d.previous (fun _ => limit)
    let w := p.weights
    let grid := max 1 p.knobs.latGrid
    let bound j := deadlineCeiling cfg p d.target (gridPoint grid p.knobs.maxLat j)
    let budget := (List.range (grid+1)).foldl (fun acc j => min acc (bound j)) (bound 0)
    let charge x := w.latency * x + w.tracking * (max 0 (x - d.target))^2
    unless (best.all fun x => charge x ≤ budget + 1e-8 * (1 + budget.abs)) &&
        (d.levels.all fun x => x ≤ limit + 1e-8) do
      throw s!"Deadline at {d.start} exceeds the individual grid bound"
    let raw := fun r : Fin R => d.raw.getD r.val 0
    let spread := gridSpread p raw
    let spreadCap := missSpreadBudget cfg p + hold
    unless spread.isFinite && spread ≤ spreadCap + 1e-8 * (1 + spreadCap.abs) &&
        (d.levels.all fun x => d.levels.all fun y =>
          (x-y).abs ≤ 2 * commandRadius cfg p + 1e-8) do
      throw s!"Command spread at {d.start} exceeds the forecast allowance"
    let large := isLargeStep p d.previous raw
    let buffer := posted
    let full := bufferCost cfg p d.previous (fun r => d.levels.getD r.val 0)
    let reserve := if d.previous.isEmpty then 0 else retentionReserve cfg p d.previous proposed
    let relief := retentionCredit cfg p d.previous proposed gain
    let current := switchBudget d.previous.isEmpty initial threshold gain
    let fullCharge := switchBudget d.previous.isEmpty initial
      (threshold - retentionPrice cfg p d.previous proposed + reserve) gain
    unless relief.isFinite && 0 ≤ relief && relief ≤ reserve + epsilon &&
        (current + relief - fullCharge).abs ≤ 1e-8 * (1 + reserve + current.abs) do
      throw s!"Incorrect retention credit at {d.start}, charge={current}, relief={relief}, full={fullCharge}"
    let paid := paidRetention cfg p d.previous raw
    let tail := if 0 < paid then retentionShare p * retentionCenter (((List.finRange R).map fun r =>
      beyondWindow cfg p (raw r - assocGet d.previous r 0)).sum) else 0
    unless tail.isFinite && 0 ≤ tail && tail ≤ paid + epsilon do
      throw s!"Unfunded price beyond the history window at {d.start}, tail={tail}, price={paid}"
    let stepPrice := offerPrice cfg p d.renewal d.previous proposed forecast raw
    let fee := selectedFee credit incumbent stepPrice
    let deferred := fillShortfall buffer paid fee
    -- One payment per actual commitment, even when its scored tenure is zero.
    let roundDebt := p.knobs.ermRoundDur * deferred
    let share := retentionShare p
    unless roundDebt.isFinite && 0 ≤ roundDebt &&
        roundDebt ≤ (1-share) * p.knobs.ermRoundDur * posted + epsilon do
      throw s!"Deferred fill exceeds the unpaid fraction of the posted price at {d.start}"
    if d.newSwitch ≤ lastFrame then prefixDeferred := prefixDeferred + roundDebt
    let recover := recoveryOffer cfg p d.previous proposed forecast
    let budget := current - credit - paid + deferred
    unless paid.isFinite && 0 ≤ paid && hold + buffer ≤ budget + epsilon do
      throw s!"Unfunded retained delay at {d.start}, price={paid}, budget={budget}"
    let allowance := fillAllowance cfg p delayCredit residual budget hold
    unless allowance.isFinite && p.weights.missed * cfg.rate * added ≤ allowance + epsilon do
      throw s!"Switch allowance exceeded at {d.start}, increase={added}, allowance={allowance}"
    let saving := fillCredit cfg p delayCredit residual budget hold relief
    let gross := fillAllowance cfg p delayCredit residual (fullCharge - credit - paid + deferred) hold
    unless saving.isFinite && 0 ≤ saving && saving ≤ p.knobs.ermRoundDur * relief &&
        (allowance + saving - gross).abs ≤ 1e-8 * (1 + gross.abs + p.knobs.ermRoundDur * reserve) do
      throw s!"Incorrect credit for refill at {d.start}, net={allowance}, saving={saving}, gross={gross}"
    if start ≤ d.start && d.start < stop then
      fillSaving := fillSaving + saving
      roundSaving := roundSaving + p.knobs.ermRoundDur * relief
      fillLimit := fillLimit + allowance
      unpaid := unpaid + due
      unpaidLimit := unpaidLimit + available
      grossRise := grossRise + added
      netRise := netRise + net
      riseLimit := riseLimit + delayCredit
    let lo := max start d.start
    let hi := min stop ((ds[ix+1]?.map (·.start)).getD stop)
    if hi ≤ lo then continue
    let past := physicalTable cfg p cap first d.pastStart d.start
    let future := physicalTable cfg p cap first lo hi
    let alt := chooseBayesErmList cfg p future d.target
    -- Account separately for the change of the optimal grid anchor
    -- and the spread of the actual fractional commands.
    let grid := d.levels.map (gridSnap p)
    let snapped := fun r : Fin R => grid.getD r.val 0
    let levels := fun r : Fin R => d.levels.getD r.val 0
    let bins := gridSpread p snapped - gridSpread p raw
    let fractional := levelSpread p levels - levelSpread p snapped
    let lift := (grid.zipWith (floorPrice p d.target) d.levels).sum + fractional
    let v := compareWindow cfg p d.target d.factors d.reported past future grid best alt
    let index := fun L => gridFloorIdx p.knobs.latGrid p.knobs.maxLat L
    -- Compare prior and reported risks at identical prices. Restore the
    -- exact credit before switching to the physical arrival tables.
    let reported := d.reported.map (priceMisses cfg p d.target)
    let charge := ((List.finRange R).map fun r =>
      intervalCharge cfg p (reported.getD r.val [])
        (d.factors.getD r.val []) (index (grid.getD r.val 0)) (index (alt.getD r.val 0))).sum
    let movement := fun (a b : List (List Float)) => ((List.finRange R).map fun r =>
      intervalMovement cfg p (a.getD r.val []) (b.getD r.val [])
        (index (grid.getD r.val 0)) (index (alt.getD r.val 0))).sum
    let restore := movement reported d.reported
    let prior := movement d.factors reported + restore
    let reporting := movement d.reported past
    let drift := movement past future
    let bound := v.hysteresis + prior + reporting + drift - v.rejected
    let gap := v.applied - v.alternative
    let check := v.hysteresis + v.prior + v.reporting + v.drift - v.rejected
    let rawLoss := score d.raw - score best
    let raised := d.raw.zipWith (fun x y => y-x) d.levels
    let price := (d.raw.zipWith (floorPrice p d.target) d.levels).sum + bins + fractional
    let extra := ((List.finRange R).map fun r => retainedDelivery cfg p
      (d.factors.getD r.val []) (d.raw.getD r.val 0) (grid.getD r.val 0)).sum
    let stepGain := score old - score d.raw
    let priced := hold + (price - extra) + prior + reporting + drift - v.rejected
    let timely := evalBayesErmScoreList cfg p onTime d.target grid
    let command := timely + lift
    -- Check the actual list implementation against the full menu, even
    -- when the sender avoided the search by proving the incumbent unbeatable.
    let opt := minimumOffer cfg p d.renewal d.previous proposed statusQuo forecast
    let excess := offerExcess opt fee (score best) (score grid) (score d.raw)
    let later := fun lv => evalBayesErmScoreList cfg p future d.target ((List.finRange R).map lv)
    let rows := fun r : Fin R => future.getD r.val []
    let reachable := (List.finRange R).map (chooseReachable cfg p d.previous rows d.target)
    let caps := capMinima cfg p d.previous proposed statusQuo rows d.target
    let loss := menuLoss cfg p d.renewal d.previous proposed statusQuo raw forecast later fee
      caps (evalBayesErmScoreList cfg p future d.target reachable) v.alternative
    let net := excess + prior + reporting + drift - v.rejected + lift
    let lateLimit := loss.score v.alternative loss.regret - timely
    let pricedLimit := lateBudget priced v.alternative command
    let mut bad := 0
    for r in List.finRange R do
      let level := grid.getD r.val 0
      for b in [lo:hi] do
        let received := first[((cfg.host r).val,b)]?
        if !(received.any fun t => physicalDelay cfg p r cap.starts[b]! t ≤ level) then
          bad := bad + 1
          if let some atHandover := prices[b]? then
            if gridSnap p (assocGet atHandover r 0) == level then matchedLate := matchedLate + 1
    failures := failures + bad
    let debit := penalty * bad.toFloat / (hi-lo).toFloat
    let adjusted := bound + lift
    let tol := 1e-8 * (1 + v.applied + v.alternative)
    let compareTol := 1e-8 * (1 + opt.abs + (score base).abs + incumbent.abs)
    let err := compareTol + tol
    let wcost ← auditWaiting cfg p d past future proposed reachable loss.forecastCeiling err
    unless loss.regret.isFinite && loss.search.isFinite && loss.descent.isFinite &&
        loss.beforeMargin.isFinite && -err ≤ loss.descent &&
        -err ≤ loss.commonCap && -err ≤ loss.lowerEndpoint && -err ≤ loss.forecastCeiling &&
        (!d.previous.isEmpty || loss.lowerEndpoint.abs ≤ err) &&
        (!(d.previous.isEmpty || allowDownwardJump cfg p) || loss.descent.abs ≤ err) &&
        (lateLimit - lateBudget net v.alternative command).abs ≤ err &&
        -err ≤ loss.regret && loss.regret ≤ loss.beforeMargin + err &&
        -err ≤ loss.regret + loss.priceShift &&
        (loss.regret + loss.priceShift + loss.restriction - gap).abs ≤ err do
      throw s!"Inconsistent offer losses at {lo}, gap={gap}, regret={loss.regret}, search={loss.search}, descent={loss.descent}"
    unless opt.isFinite && fee.isFinite && (score d.raw + fee - opt).abs ≤ compareTol &&
        (score base + incumbent - credit - opt).abs ≤ compareTol && buffer + paid ≤ fee + deferred + compareTol &&
        (deferred ≤ compareTol || (credit > 0 && recover && forecast raw + fee < groupSilence cfg p)) &&
        (excess - v.hysteresis).abs ≤ compareTol do
      throw s!"Selected offer at {lo} differs from minimum {opt}, fee={fee}"
    unless (debit + command - (v.applied + lift)).abs ≤ tol &&
        (debit - lateLimit).abs ≤ tol + compareTol && lateLimit ≤ pricedLimit + tol + compareTol do
      throw s!"Invalid late-block allowance at {lo}, count={bad} debit={debit} cap={lateLimit}"
    unless d.raw.length == R && d.levels.length == R && price.isFinite &&
        priced.isFinite && adjusted ≤ priced + tol && raised.all (· ≥ -tol) &&
        -tol ≤ extra && (v.hysteresis + lift + extra - (rawLoss + price)).abs ≤ tol &&
        hold.isFinite && hold ≤ threshold + tol && rawLoss ≤ hold + tol &&
        threshold ≤ ceiling + tol && hold + buffer ≤ budget + tol && buffer ≤ full + tol &&
        gap + lift + buffer ≤ priced + (budget - hold) + tol &&
        selected == d.raw && credit ≥ 0 && saved + tol ≥ credit && hold ≥ -tol &&
        (d.raw == base || (credit > 0 && (saved - credit - stepPrice).abs ≤ tol)) &&
        (!large || (buffer ≤ fee + deferred + tol && fee < stepGain + tol)) do
      throw s!"Invalid switch price at block {lo}, raw={rawLoss}, hold={hold}, floor={price}, total={v.hysteresis}"
    unless gap.isFinite && check.isFinite && bound.isFinite && (gap-bound).abs ≤ tol &&
        (v.prior - prior).abs ≤ tol && (v.reporting - reporting).abs ≤ tol && (v.drift - drift).abs ≤ tol &&
        v.prior ≤ charge + restore + tol &&
        charge ≤ d.priorCap + tol && charge ≥ -tol && gap ≥ -tol && v.rejected ≥ -tol &&
        v.hysteresis ≥ -tol && (gap-check).abs ≤ tol do
      throw s!"Inconsistent window scores at block {lo}, gap={gap}, decomposition={check}"
    let f := (hi-lo).toFloat / ((stop-start)*R).toFloat
    let offer := commonOffer cfg p d.target d.factors d.risks
    let cost := fun j => commonCosts cfg p d.target future future j
    let improvement := (cost offer.ordinary).2 - (cost offer.covered).2
    let commonLevel := gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat offer.ordinary
    unless offer.priced compareTol && improvement.isFinite &&
        (score (List.replicate R commonLevel) - R.toFloat * offer.ordinaryCost).abs ≤ compareTol do
      throw s!"Common deadline accounting disagrees with the sender at {d.start}"
    let mass := (hi-lo).toFloat / (stop-start).toFloat
    common := {
      changed := common.changed + (if offer.ordinary != offer.covered then mass else 0)
      belowSilence := common.belowSilence +
        (if offer.coveredCost < cfg.rate * p.weights.missed then mass else 0)
      gain := common.gain + mass * offer.gain
      futureGain := common.futureGain + mass * improvement
      extraTiming := common.extraTiming + mass * offer.extraTiming
      alternativeTiming := common.alternativeTiming + mass * offer.alternativeTiming }
    holdCeiling := holdCeiling + f*ceiling
    bufferPrice := bufferPrice + f*buffer
    fullBuffer := fullBuffer + f*full
    if large then jumpGain := jumpGain + f*stepGain
    lateDebit := lateDebit + f*debit
    lateCap := lateCap + f*lateLimit
    pricedLateCap := pricedLateCap + f*pricedLimit
    waiting := waiting.add wcost f
    let x := (List.finRange R).map (projectOffer cfg p d.previous proposed)
    examples := ⟨x,⟨f,d.target,future⟩,wcost.joint⟩ :: examples
    menu := ⟨menu.regret + f*loss.regret, menu.priceShift + f*loss.priceShift,
      menu.commonCap + f*loss.commonCap, menu.lowerEndpoint + f*loss.lowerEndpoint,
      menu.forecastCeiling + f*loss.forecastCeiling, menu.descent + f*loss.descent,
      menu.beforeMargin + f*loss.beforeMargin⟩
    if d.previous.isEmpty then
      openingRegret := openingRegret + f*loss.regret
      openingRestriction := openingRestriction + f*loss.restriction
      openingCommonCap := openingCommonCap + f*loss.commonCap
    winningFee := winningFee + f*fee
    limiterShift := limiterShift + f*(score grid - score d.raw)
    scoreSaved := scoreSaved + f*saved
    capCredit := capCredit + f*credit
    switchCap := switchCap + f*budget
    if recover && hi > lo then recoveryOffers := recoveryOffers + 1
    deferredFill := deferredFill + f*deferred
    paidTotal := paidTotal + f*paid
    paidTail := paidTail + f*tail
    proposalReserve := proposalReserve + f*reserve
    renewalCredit := renewalCredit + f*relief
    holdCap := holdCap + f*hold
    pricedBound := pricedBound + f*priced
    rawGap := rawGap + f*rawLoss
    floorCap := floorCap + f*price
    gridShift := gridShift + f*bins
    fractionalShift := fractionalShift + f*fractional
    retained := retained + f*extra
    heldDelay := heldDelay + f*raised.sum
    priorCap := priorCap + f*d.priorCap
    excludedPrior := excludedPrior + f*d.excludedPrior
    restoredTiming := restoredTiming + f*restore
    intervalCap := intervalCap + f*charge
    directBound := directBound + f*adjusted
    acc := ⟨acc.applied + f*(v.applied+lift), acc.alternative + f*v.alternative,
      acc.hysteresis + f*(v.hysteresis+lift), acc.prior + f*v.prior, acc.reporting + f*v.reporting,
      acc.drift + f*v.drift, acc.rejected + f*v.rejected⟩
    uncovered := uncovered - (hi-lo)
  if matchedLate > handoverLate then throw "Counted a late handover twice"
  let outside := handoverLate - matchedLate
  let scale := cfg.capBlock.toFloat / ((w.stop-w.warm)*R.toFloat)
  -- Zero losses can leave negative roundoff after subtracting the command.
  let limit := lateBlockLimit penalty ((stop-start)*R) lateCap failures
  unless limit.isFinite && failures.toFloat ≤ limit + 1e-8 * (1 + failures.toFloat) do
    throw "The window allowance does not cover its late speaker-blocks"
  let extended := lateBlockLimit penalty ((stop-start)*R)
    (lateCap + (waiting.bound - menu.forecastCeiling)) failures
  let joint := lateBlockLimit penalty ((stop-start)*R)
    (lateCap + (waiting.joint - menu.forecastCeiling)) failures
  unless extended.isFinite && joint.isFinite && limit ≤ joint + 1e-8 * (1 + limit.abs) &&
      joint ≤ extended + 1e-8 * (1 + joint.abs) do
    throw "The joint waiting comparison must lie between the late count and the separate bounds"
  let grossLimit := R.toFloat * fillCap cfg p lastFrame
  let byRevisions := R.toFloat * (p.knobs.maxLat + fillStep cfg p * revisions.toFloat)
  unless prefixAdded ≤ byRevisions + 1e-8 * (1 + byRevisions) &&
      byRevisions ≤ grossLimit + 1e-8 * (1 + grossLimit) do
    throw s!"Inconsistent cumulative buffer increases at source frame {lastFrame}"
  let price := p.weights.missed * cfg.rate
  let recurring := price * residualStep cfg p * revisions.toFloat
  let capByChanges := R.toFloat * revisionCap cfg p revisions
  let netLimit := price * R.toFloat * residualCap cfg p lastFrame
  let tolerance := 1e-8 * (1 + netLimit)
  let share := retentionShare p
  let jointDue := share * prefixUnpaid + (1-share) * price * prefixAdded
  let opening := share * residualCap cfg p 0 + (1-share) * p.knobs.maxLat
  let jointCap := R.toFloat * price * (opening + outstandingFillStep cfg p * revisions.toFloat)
  unless prefixUnpaid + prefixDeferred ≤ jointDue + tolerance && jointDue ≤ jointCap + tolerance do
    throw s!"Outstanding nominal fill exceeded its allowance through source frame {lastFrame}"
  unless prefixAdded ≤ grossLimit + 1e-8 * (1 + grossLimit) &&
      prefixUnpaid ≤ prefixAllowance + tolerance && prefixAllowance + prefixRefund ≤ capByChanges + tolerance &&
      revisions ≤ lastFrame / levelSwitchCooldown cfg p.knobs && capByChanges ≤ netLimit + tolerance do
    throw s!"Commanded fill through source frame {lastFrame} exceeded the prefix allowance"
  let perSecond := cfg.rate / ((w.stop-w.warm)*R.toFloat)
  let prefixScale := w.stop * R.toFloat
  return ⟨acc,uncovered,priorCap,excludedPrior,restoredTiming,intervalCap,directBound,rawGap,floorCap,gridShift,fractionalShift,retained,heldDelay,
    lateDebit,max 0 lateCap,pricedLateCap,winningFee,limiterShift,waiting,menu,openingRegret,openingRestriction,openingCommonCap,
    scale*(max 0 limit),scale*(max 0 extended),scale*outside.toFloat,scoreSaved,capCredit,holdCeiling,
    bufferPrice,jumpGain,switchCap,recoveryOffers,deferredFill,paidTotal,paidTail,proposalReserve,renewalCredit,holdCap,pricedBound,
    grossRise*perSecond,netRise*perSecond,riseLimit*perSecond,fullBuffer,
    unpaid*perSecond/cfg.rate,unpaidLimit*perSecond/cfg.rate,fillLimit*perSecond/cfg.rate,
    fillSaving*perSecond/cfg.rate,roundSaving*perSecond/cfg.rate,
    revisions.toFloat/w.stop,recurring/w.stop,prefixUnpaid/prefixScale,prefixDeferred/prefixScale,
    prefixAllowance/prefixScale,prefixRefund/prefixScale,
    (ds[0]?).elim 0 (fun d => openingShare cfg p d.renewal),scale*(max 0 joint),examples,common⟩

/-- The proposal comparison can reserve a positive gain even when the
jump price paid is zero. Print both terms of the proof's hold charge. -/
private def jumpTrace (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float)
    (prev : List (Fin R × Float)) (best : Fin R → Float) (gain : Float) : String :=
  let threshold := jumpThreshold cfg p prev best
  s!"largeProposal={isLargeStep p prev best} gridGain={gain} jumpThreshold={threshold} " ++
    s!"holdCharge={holdCharge threshold gain} jumpPrice={acceptedPrice threshold gain}"

/-- Receiver evidence for replay only. Equal-time events use the cache
as seen before the request, so a later packet at that time cannot help. -/
private abbrev RequestLog := Array (Float × List (Nat × Nat))

private def firstRequest (calls : RequestLog) (arrival : Float) (frame : Nat) : Option Float :=
  Id.run do
    let mut lo := 0
    let mut hi := calls.size
    while lo < hi do
      let mid := (lo+hi)/2
      if calls[mid]!.1 < arrival then lo := mid+1 else hi := mid
    for i in [lo:calls.size] do
      let (t,held) := calls[i]!
      if frameHeld held frame then return some t
    return none

/-- Earliest eligible grid index. Running the exact deadline tests
avoids subtracting the reserved callback interval at a tie. -/
private def firstEligible (g : Nat) (fits : Nat → Bool) : Nat := Id.run do
  let mut lo := 0
  let mut hi := g+1
  while lo < hi do
    let mid := (lo+hi)/2
    if fits mid then hi := mid else lo := mid+1
  return lo

private structure EligibleRow where
  hits : Array Nat
  late : Array Nat
  deriving Inhabited

/-- Attribute an eligible block to the tail using its first transport
authorization, including repairs. The callback can be later than the
cutoff even for a timely packet. Both histograms use the same requests. -/
private def eligibleCounts (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float)
    (next n : Nat) (limit : Float) (cap : Timeline) (first : FirstReceipts)
    (calls : Array RequestLog) (budgets : Fin R → Float) : Option (Array EligibleRow) := do
  guard (next+n < cap.starts.size)
  let g := max 1 p.knobs.latGrid
  let level := gridPoint g p.knobs.maxLat
  let mut rows := #[]
  for r in List.finRange R do
    let mut bins := Array.replicate (g+1) 0
    let mut late := Array.replicate (g+1) 0
    for b in [next:next+n] do
      let start := cap.starts[b]!
      let delay := physicalDelay cfg p r start
      match first[((cfg.host r).val,b)]? with
      | none => guard (level g < delay limit)
      | some t =>
        if delay t ≤ level g then
          match firstRequest calls[r.val]! t (b*cfg.capBlock) with
          | none => guard (!requestFits cfg p r start limit (level g))
          | some atT =>
            let fits := fun j => delay t ≤ level j && requestFits cfg p r start atT (level j)
            let j := firstEligible g fits
            if j ≤ g then
              bins := bins.modify j (· + 1)
              let stamp := cap.time ((b+1)*cfg.capBlock-1)
              if supplyDeadline cfg.rate cfg.capBlock stamp (budgets r) < t then
                late := late.modify j (· + 1)
    for j in [:g] do
      bins := bins.set! (j+1) (bins[j]! + bins[j+1]!)
      late := late.set! (j+1) (late[j]! + late[j+1]!)
    rows := rows.push ⟨bins,late⟩
  return rows

/-- Reuse the current forecast and the actual cost of the proposed
command in the timer comparison. Rates are per speaker-second. -/
private def higherForecast (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float)
    (old st : AlgState (Fin H) R Float) : Nat → Higher.Bill Float :=
  let rows := timerRows cfg p old st
  let cost := fun r : Fin R => fun j =>
    forecastMissPrice cfg p * (rows.getD r.val []).getD j 1
  fun j => Higher.bill cfg p old.levels (Higher.levels p st.levels j) st.lastTarget cost

/-- Compare every strictly higher shared deadline with the posted
command. Reprice service only, holding the requests and subsequent
motion price fixed. A separate fork measures actual playback. -/
private def higherTrace (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float)
    (old st : AlgState (Fin H) R Float) (limit : Float) (cap : Timeline)
    (first : FirstReceipts) (calls : Array RequestLog) (budgets : Fin R → Float) :
    Except String String := do
  let g := max 1 p.knobs.latGrid
  let n := Higher.reviewBlocks cfg p.knobs
  let indices := List.range (g+1)
  let active := indices.filter (Higher.eligible p st.levels)
  if active.isEmpty then return " higherCount=0"
  let level := gridPoint g p.knobs.maxLat
  let forecast := higherForecast cfg p old st
  let issued := forecast 0
  let pred := fun j => issued.total - (forecast j).total
  let chosen := Higher.best g pred
  let info := s!" higherCount={active.length} higherPick={chosen} higherPred={pred chosen}"
  let some hits := eligibleCounts cfg p st.capCount n limit cap first calls budgets |
    return info ++ " higherNet=unresolved"
  let cost := fun r : Fin R => fun j =>
    receiptPrice cfg p st.lastTarget j * (n-hits[r.val]!.hits[j]!).toFloat/n.toFloat
  let book := fun j => Higher.bill cfg p old.levels (Higher.levels p st.levels j) st.lastTarget cost
  let base := book 0
  let gain := fun j => base.total - (book j).total
  let gross := fun j => gain j + ((book j).motion - base.motion)
  let best := Higher.best g gain
  let free := Higher.best g gross
  let net := gain best
  let regret := net - gain chosen
  let correction := (gain best - pred best) - (gain chosen - pred chosen)
  let margin := pred chosen - pred best
  let tol := 1e-8 * (1 + base.total.abs + issued.total.abs + (book chosen).total.abs + (forecast best).total.abs)
  unless indices.all (fun j => gain j ≤ net && pred j ≤ pred chosen && gross j ≤ gross free) &&
      net.isFinite && (pred chosen).isFinite && 0 ≤ net && 0 ≤ margin && 0 ≤ regret &&
      (regret - (correction - margin)).abs ≤ tol do
    throw "Higher deadline comparison lost the forecast margin"
  -- Compare both rankings with the same realized eligibility and bill.
  -- The bound pays for the late blocks once, even when the winner changes.
  let m := forecastMissPrice cfg p
  let tail := levelMean fun r : Fin R => m * hits[r.val]!.late[g]!.toFloat / n.toFloat
  let extra := fun j => levelMean fun r : Fin R =>
    let bin := timerBin p r (Higher.levels p st.levels j)
    receiptPrice cfg p st.lastTarget bin * hits[r.val]!.late[bin]!.toFloat / n.toFloat
  let held := extra 0
  let short := fun j => Higher.shortSignal m (gain j) held (extra j)
  let signal := fun j => receiptSignal m (gain j)
  let reduced := Higher.best g short
  let tailRegret := signal best - signal reduced
  let diff := fun j => signal j - short j
  unless tail.isFinite && 0 ≤ tail && tail ≤ m + tol &&
      indices.all (fun j => -held-tol ≤ diff j && diff j ≤ tail-held+tol &&
        short j ≤ short reduced && signal j ≤ signal best) &&
      -tol ≤ tailRegret && tailRegret ≤ tail + tol do
    throw "Late receipts exceeded the shared price of one round of blocks"
  let part := s!" tailEligible={hits.foldl (fun n a => n+a.late[g]!) 0} tailCap={tail}" ++
    s!" shortBest={reduced} shortNet={short reduced} tailRegret={tailRegret}"
  return info ++ part ++ s!" higherBest={best} higherNet={net} higherRealizedPick={gain chosen}" ++
    s!" higherMargin={margin} higherCorrection={correction} higherRegret={regret}" ++
    s!" higherGrossBest={free} higherGross={gross free} higherMove={(book free).motion - base.motion}" ++
    s!" higherAtGross={gain free} higherGrossMs={1000 * level free}" ++
    s!" higherTiming={(book free).timing - base.timing} higherUnavailable={base.unavailable - (book free).unavailable}"

structure CallbackPrice where
  gain : Float
  unavailable : Float
  added : Float
  lost : Float
  shared : Float

private def CallbackPrice.report (x : CallbackPrice) : String :=
  s!"callbackGain={x.gain} unavailableGain={x.unavailable} addedService={x.added} " ++
    s!"lostService={x.lost} sharedTiming={x.shared}"

/-- Both bins use one transport path and one sequence of receiver
requests. The inner result stays unresolved if only the earlier packet
deadline has expired. Equal bins need no future evidence. -/
private def timerReceiptGain (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float)
    (old st : AlgState (Fin H) R Float) (limit : Float) (cap : Timeline)
    (first : FirstReceipts) (calls : Array RequestLog) : Option (Float × Option CallbackPrice) := do
  let next := st.capCount
  let n := Higher.reviewBlocks cfg p.knobs
  let prop := timerProposal cfg p old st
  let level := gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat
  let receipt := fun (r : Fin R) b => first[((cfg.host r).val,b)]?
  let mut resolved := true
  for r in List.finRange R do
    let i := timerBin p r st.levels
    let j := timerBin p r prop
    if i != j then
      guard (next + n ≤ cap.starts.size)
      let last := level (max i j)
      for b in [next:next+n] do
        let start := cap.starts[b]!
        match receipt r b with
        | none => guard (last < physicalDelay cfg p r start limit)
        | some t =>
          if physicalDelay cfg p r start t ≤ last && requestFits cfg p r start limit last &&
              (firstRequest calls[r.val]! t (b*cfg.capBlock)).isNone then
            resolved := false
  let closed := fun r j k =>
    !meetsGrid cfg p r (fun b => cap.starts[b]!) (receipt r) (next+k) (level j)
  let packet := receiptGain cfg p old st closed n
  if !resolved then return (packet,none)
  let rejected := fun r j k =>
    let b := next+k
    closed r j k || !((receipt r b).bind fun t =>
      firstRequest calls[r.val]! t (b*cfg.capBlock)).any fun atT =>
        requestFits cfg p r cap.starts[b]! atT (level j)
  let gain := receiptGain cfg p old st rejected n
  let base := receiptGain cfg p old st (fun _ _ _ => true) n
  let price := receiptPrice cfg p st.lastTarget
  let mut added := 0.0
  let mut lost := 0.0
  let mut shared := 0.0
  for r in List.finRange R do
    let i := timerBin p r st.levels
    let j := timerBin p r prop
    if i != j then
      let (more,less,both) := receiptChanges (price i) (price j) (rejected r i) (rejected r j) n
      added := added + more
      lost := lost + less
      shared := shared + both
  let scale := (n * max 1 R).toFloat
  return (packet,some ⟨gain,base,added/scale,lost/scale,shared/scale⟩)

/-- Only retained state enters this calculation, including on an
incomplete round. Compare the frozen review against both extreme
patterns of eligible requests at the two deadlines. -/
private def receiptReviewRange (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float)
    (old st : AlgState (Fin H) R Float) (v : BufferReview Float) : Float × Float :=
  let f := fun high => reviewSignal v (p.weights.missed * cfg.rate)
    (receiptEndpoint cfg p old st high)
  (f false, f true)

private def inReviewRange (lo hi gain tol : Float) : Bool :=
  lo.isFinite && hi.isFinite && gain.isFinite && lo ≤ gain + tol && gain ≤ hi + tol

/-- Replay only. The receipt table is filled by the transport, including
coded repairs. An unobserved receipt counts as late only after the
later test has expired. The event loop stops strictly before limit. -/
private def scoreTimerDelivery (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float)
    (old st : AlgState (Fin H) R Float) (limit : Float) (cap : Timeline)
    (first : FirstReceipts) (calls : Array RequestLog) : Except String String := do
  let next := st.capCount
  if next ≥ cap.starts.size then return " nextDelivery=unresolved"
  let prop := timerProposal cfg p old st
  let level := gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat
  let receipt := fun (r : Fin R) b => first[((cfg.host r).val,b)]?
  for r in List.finRange R do
    let i := timerBin p r st.levels
    let j := timerBin p r prop
    if i != j && (receipt r next).isNone &&
        physicalDelay cfg p r cap.starts[next]! limit ≤ level (max i j) then
      return " nextDelivery=unresolved"
  let late := fun r j =>
    if meetsGrid cfg p r (fun b => cap.starts[b]!) (receipt r) next (level j) then 0.0 else 1.0
  let err := timerDiscrepancy cfg p old st prop late
  let paid := timerForecastScale cfg p old st prop * err
  let predicted := timerGain cfg p old st prop
  let excess := timerDecisionRounding predicted paid
  let shift := deliveryShift cfg p old st prop late
  let regret := deliveryRegret predicted shift
  let missed := missedSwitch predicted shift
  unless shift.isFinite && regret.isFinite && missed.isFinite && 0 ≤ missed && missed ≤ regret &&
      regret ≤ excess + 1e-8*(1+paid) && shift.abs ≤ paid + 1e-8*(1+paid) do
    throw "Signed delivery correction exceeded the two-deadline variation bound"
  let detail := s!" nextDelivery={next} observedVariation={err} observedCharge={paid} observedExcess={excess}" ++
    s!" deliveryShift={shift} deliveryRegret={regret} missedSwitch={missed}"
  -- Compare one entire review interval. Do not shorten a difficult
  -- window, fill its missing tail, or count an unresolved test as late.
  let n := Higher.reviewBlocks cfg p.knobs
  let pending := detail ++ s!" receiptBlocks={n} receiptGain=unresolved"
  let some (gain,adjusted) := timerReceiptGain cfg p old st limit cap first calls | return pending
  let review := bufferReview cfg p old st prop
  let m := p.weights.missed * cfg.rate
  let repriced := reviewSignal review m gain
  let best := reviewCeiling review m gain
  unless best.isFinite && repriced.isFinite && repriced ≤ best && best ≤ m do
    throw "Buffer review exceeded the feasible switching price"
  let signal := receiptSignal (p.weights.missed * cfg.rate) gain
  let packet := detail ++ s!" receiptBlocks={n} receiptGain={gain} receiptSignal={signal}" ++
    s!" receiptOpportunity={max 0 signal} receiptReview={repriced} receiptCeiling={best}"
  let some x := adjusted | return packet ++ " callbackGain=unresolved"
  let frozen := reviewSignal review m x.gain
  let ceiling := reviewCeiling review m x.gain
  let (lo,hi) := receiptReviewRange cfg p old st review
  unless inReviewRange lo hi frozen (1e-8*(1+m+x.gain.abs)) do
    throw "The replayed review lies outside the sender's eligibility limits"
  unless x.gain.isFinite && frozen.isFinite && ceiling.isFinite && frozen ≤ ceiling && ceiling ≤ m &&
      0 ≤ x.added && 0 ≤ x.lost &&
      (x.gain - (x.unavailable + x.added - x.lost + x.shared)).abs ≤ 1e-8*(1+m+x.gain.abs) do
    throw "Callback prices disagree with the two deadline tests"
  let empty := reviewSignal review m x.unavailable
  let predictedNet := predicted - x.unavailable
  let actualNet := x.added - x.lost + x.shared
  let rank := serviceRank lo hi empty predictedNet
  let exactRank := serviceRank lo hi empty actualNet
  let error := serviceRegret lo hi empty predictedNet actualNet
  let regret := if 0 < rank then max 0 (-frozen) else max 0 frozen
  let tol := 1e-8 * (1 + m + predicted.abs + x.unavailable.abs)
  unless rank.isFinite && exactRank.isFinite && error.isFinite &&
      (if 0 < exactRank then -frozen else frozen) ≤ tol && (regret - error).abs ≤ tol &&
      actualNet.abs ≤ m + tol do
    throw "Net eligible service failed to recover the whole-round review ranking"
  return packet ++ s!" {x.report} callbackReview={frozen} callbackCeiling={ceiling}" ++
    s!" emptyReview={empty} forecastNet={predictedNet} eligibleNet={actualNet}" ++
    s!" serviceRank={rank} serviceRegret={error}"

/-- Inspect a committed level decision through the controller's own grid routines.
Only sender-visible inputs enter this diagnostic. It does not change the trajectory. -/
def levelTrace (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float)
    (t : Float) (old st : AlgState (Fin H) R Float) : String := Id.run do
  let stats := (List.finRange R).map (decisionStats p old st)
  let empty := AlgSpeakerStats.empty p.knobs.latGrid
  let win (r : Fin R) := stats.getD r.val empty
  let factors := (List.finRange R).map fun r =>
    speakerMissFactor cfg p st.edges st.lastTarget r (win r)
  let best := chooseBayesErmList cfg p factors st.lastTarget
  let base := chooseLevelsHystBaseList cfg p factors st.lastTarget old.levels best
  let raw := chooseLevelsHystRawList cfg p st.edges st.lastTarget win old.levels
  let chosen := (List.finRange R).map fun r => assocGet st.levels r 0
  let score := evalBayesErmScoreList cfg p factors st.lastTarget
  let share := openingShare cfg p (probeRenewal cfg p st.edges)
  let risks := (List.finRange R).map fun r => speakerMissRisk cfg p st.edges r (win r)
  let offer := commonOffer cfg p st.lastTarget factors risks
  -- The cheapest common deadline is a feasible alternative at the same
  -- history. Separate its miss price from the price of timing and sync.
  let riskAt (levels : List Float) := levelMean fun r : Fin R =>
    let j := gridFloorIdx (max 1 p.knobs.latGrid) p.knobs.maxLat (levels.getD r.val 0)
    (risks.getD r.val []).getD j 1
  let price := p.weights.missed * cfg.rate
  let count := (max 1 R).toFloat
  let applied := riskAt chosen
  let rawRisk := riskAt raw
  let reference := levelMean fun r : Fin R => (risks.getD r.val []).getD offer.ordinary 1
  let rawTiming := score raw / count - price * rawRisk
  let commonTiming := offer.ordinaryCost - price * reference
  let renewal := probeRenewal cfg p st.edges
  let proposed := fun r : Fin R => best.getD r.val 0
  let forecast := fun lv => score ((List.finRange R).map lv)
  let gain := score ((List.finRange R).map (previousGrid p old.levels)) - score best
  let threshold := jumpThreshold cfg p old.levels proposed
  let gross := if old.levels.isEmpty then initialPrice cfg p renewal old.levels proposed
    else holdCharge threshold gain + acceptedPrice threshold gain
  let incumbent := proposalPrice cfg p renewal old.levels proposed (fun r => base.getD r.val 0) forecast
  let net := (gross - (score base + incumbent - score raw)) / count
  let ceiling := if price > 0 then
      toString (cfg.rate * (reference + (commonTiming - rawTiming + net) / price))
    else "n/a"
  let deadlineMs j := 1000 * gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat j
  let mut msg := s!"t={t} initialShare={share} targetMs={1000*st.lastTarget} bestScore={score best} " ++
    s!"rawScore={score raw} lowerGridScore={score (chosen.map (gridSnap p))} " ++
    s!"commonMs={deadlineMs offer.ordinary} coveredMs={deadlineMs offer.covered} " ++
    s!"forecastMissPerSec={cfg.rate*applied} commonMissPerSec={cfg.rate*reference} " ++
    s!"rawTiming={rawTiming} commonTiming={commonTiming} grossHold={gross/count} netHold={net} " ++
    s!"forecastMissCapPerSec={ceiling} " ++
    s!"coveredCost={offer.coveredCost} forecastGain={offer.gain} nominalSilence={cfg.rate*p.weights.missed}"
  if old.levels.isEmpty then
    let lim := openingLimit cfg p renewal
      st.lastTarget (fun r => factors.getD r.val [])
    msg := msg ++ s!" openingLimitMs={1000*lim/(max 1 R).toFloat}"
  else
    let jump := jumpTrace cfg p old.levels proposed gain
    let (_,credit) := refineLevelsList cfg p renewal factors st.lastTarget old.levels best base
    let selected := fun r : Fin R => raw.getD r.val 0
    let fee := selectedFee credit incumbent (offerPrice cfg p renewal old.levels proposed forecast selected)
    let posted := largeStepPrice cfg p renewal old.levels selected
    let carry := retentionPrice cfg p old.levels (fun r => best.getD r.val 0)
    let chosenCarry := retentionPrice cfg p old.levels (fun r => chosen.getD r.val 0)
    let paid := paidRetention cfg p old.levels (fun r => raw.getD r.val 0)
    let reserve := retentionReserve cfg p old.levels (fun r => best.getD r.val 0)
    let relief := retentionCredit cfg p old.levels (fun r => best.getD r.val 0) gain
    let tail := fun (lv : List Float) => if allowDownwardJump cfg p then 0 else
      retentionShare p * retentionCenter (((List.finRange R).map fun r => beyondWindow cfg p (lv.getD r.val 0 - assocGet old.levels r 0)).sum)
    let recovery := recoveryOffer cfg p old.levels proposed forecast
    let deferred := fillShortfall posted paid fee
    msg := msg ++ s!" {jump} " ++
      s!"netSaving={credit} recovery={recovery} fee={fee} deferredFill={deferred} groupSilence={groupSilence cfg p}" ++
      s!" proposedCarry={carry} chosenCarry={chosenCarry} paidCarry={paid}" ++
      s!" fullReserve={reserve} renewalCredit={relief} proposedTail={tail best} chosenTail={tail chosen} drainMs={1000*drainStep p}"
    if timerCommitted old st then
      let alt := timerProposal cfg p old st
      let altFee := offerPrice cfg p renewal old.levels proposed forecast proposed
      let a := capPrices cfg p old.levels forecast selected (fun r => chosen.getD r.val 0) fee
      let b := capPrices cfg p old.levels forecast proposed (fun r => assocGet alt r 0) altFee
      msg := msg ++ s!" capMargin={b.menu-a.menu} limiterEffect={a.limiter b}" ++
        s!" feeEffect={a.repricing b} capAllowance={a.allowance b price}"
  -- This matches the sender interval charged in Bellman.Timer. A
  -- target update or clock reply outside a rollover incurs no margin.
  if timerCommitted old st then
    let alternative := timerProposal cfg p old st
    let predicted := timerGain cfg p old st alternative
    let rounding := timerRounding cfg p old st alternative
    msg := msg ++ s!" timerGain={predicted} timerMargin={timerMargin price predicted} timerRounding={rounding} timerDecisionRounding={timerDecisionRounding predicted rounding}"
    let scale := timerForecastScale cfg p old st alternative
    let stable := if scale > 0 then min 1 (predicted.abs / scale) else 1
    msg := msg ++ s!" forecastScale={scale} forecastRadius={stable}"
    let radius := timerCarryRadius cfg p old st alternative
    let opportunity := timerMargin price (-(predicted + radius))
    let increment := opportunity - timerMargin price (-predicted)
    msg := msg ++ s!" carryRadius={radius} carryRegret={timerDecisionRounding predicted radius}" ++
      s!" carryOpportunity={opportunity} carryIncrement={increment}"
    let current := paceCredit cfg p old.levels st.levels
    let other := paceCredit cfg p old.levels alternative
    let benefit := paceOpportunity price predicted current other
    let review := bufferReview cfg p old st alternative
    msg := msg ++ s!" reviewService={review.service} reviewExit={review.exit} " ++
      s!"toProposal={review.toProposal.1} proposalCost={review.toProposal.2} " ++
      s!"toIssued={review.toIssued.1} issuedCost={review.toIssued.2} reviewValue={review.value} " ++
      s!"reviewGain={review.gain predicted} reviewCredit={review.credit price predicted}"
    let (lo,hi) := receiptReviewRange cfg p old st review
    let risks := receiptRegrets lo hi
    msg := msg ++ s!" reviewLo={lo} reviewHi={hi} reviewRobust={min risks.1 risks.2} " ++
      s!"reviewSignGap={receiptSignGap (review.gain predicted) risks}"
    let worst := timerRegrets predicted current other
    msg := msg ++ s!" keepRegret={worst.1} switchRegret={worst.2} keepGap={timerKeepGap worst} preferProposal={preferProposal worst}"
    msg := msg ++ s!" paceIssued={current} paceProposed={other} paceOpportunity={benefit}"
  for r in List.finRange R do
    let idx := gridFloorIdx p.knobs.latGrid p.knobs.maxLat (chosen.getD r.val 0)
    let row := risks.getD r.val []
    let rtt := ((lookupEdge st.edges (cfg.host r)).map (·.minRtt)).getD 0
    let blocked := coldSyncBlocked cfg p st.edges r (win r)
    let charge := decisionPriorCharge cfg p st.edges st.lastTarget r (win r)
    let n := (win r).total
    let priorCount := forecastBlocks cfg p r n
    let weight := n.toFloat / (n+priorCount).toFloat
    msg := msg ++ s!" r{r.val}[n={(win r).total} minRttMs={1000*rtt} " ++
      s!"bestMs={1000*best.getD r.val 0} baseMs={1000*base.getD r.val 0} rawMs={1000*raw.getD r.val 0} " ++
      s!"chosenMs={1000*chosen.getD r.val 0} risk0={row.getD 0 0} riskChosen={row.getD idx 0} " ++
      s!"missFactor={(factors.getD r.val []).getD idx 0} reportWeight={weight} coldBlocked={blocked} priorCharge={charge}]"
    if blocked then
      let q := deliveryPrediction cfg p st.edges r (win r) idx
      let L := gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat idx
      let x := forecastMissPrice cfg p * missPriceShare cfg p st.lastTarget L
      msg := msg ++ s!" r{r.val}DeliveryRisk={q} r{r.val}ColdCredit={x * (1 - row.getD idx 1)}"
  return msg

/-- Disjoint snapshots at requests without fresh synchronization. These
describe the sender's state, without assuming a message could arrive in time. -/
inductive SyncWait where
  | noEdge | expired | capture | schedule | budget | ready
  deriving BEq

def syncWait (p : DerivedParams Float) (sender : AlgState (Fin H) R Float)
    (h : Fin H) (now : Float) : SyncWait :=
  match lookupEdge sender.edges h with
  | none => .noEdge
  | some edge =>
    if p.fenceAge < now - edge.refTime then .expired
    else if sender.levels.isEmpty then
      if sender.capCount == 0 then .capture else .schedule
    else if (syncInfoFor p sender h now).ready then .ready else .budget

structure SyncWaitCounts (α : Type) where
  noEdge : α
  expired : α
  capture : α
  schedule : α
  budget : α
  ready : α
  deriving Inhabited

def SyncWaitCounts.add (a : SyncWaitCounts Nat) (reason : SyncWait) (n : Nat) : SyncWaitCounts Nat :=
  match reason with
  | .noEdge => {a with noEdge := a.noEdge+n}
  | .expired => {a with expired := a.expired+n}
  | .capture => {a with capture := a.capture+n}
  | .schedule => {a with schedule := a.schedule+n}
  | .budget => {a with budget := a.budget+n}
  | .ready => {a with ready := a.ready+n}

def SyncWaitCounts.rates (a : SyncWaitCounts Nat) (rate : Nat → Float) : SyncWaitCounts Float :=
  ⟨rate a.noEdge, rate a.expired, rate a.capture, rate a.schedule, rate a.budget, rate a.ready⟩

/-- Allocate the joint floor to compulsory missed samples first.
The balance includes all later deadline and synchronization gains.
This is a signed accounting identity, not a separate lower bound for
each objective. Add the independent static mean to timing once, after
averaging the likelihood-weighted draws. -/
private structure PrefixGap where
  compulsory : Float
  missed : Float
  timing : Float

private def prefixGap (w : EvalWeights Float) (v : CostVec Float)
    (a : ArrivalAudit) (staticEnvelope : Float) : PrefixGap :=
  let compulsory := min a.floorFromZero
    (max 0 (a.forced - w.missed * a.beforeZero))
  let missed := w.missed * (v.missed - a.beforeZero)
  let timing := {v with sync := v.sync - staticEnvelope, missed := 0}
  ⟨compulsory, missed - compulsory, timing.weightedSum w - (a.floorFromZero - compulsory)⟩

/-- Exact number of output slots that a silent speaker would miss.
Include negative startup times only in a full prefix, just as in scoreSpeaker. -/
private def outputSlots (line : Timeline) (w : Window) : Nat :=
  line.before w.stop - (if w.warm == 0 then 0 else line.before w.warm)

/-- Values of the receiver masks on the same trace. Each rejected slot
costs one miss. The delivery relaxation opens only timely slots denied
by the network, holding all other decisions fixed. -/
structure GapAudit where
  callback : Float := 0
  restricted : Float := 0
  other : Float := 0
  gridValue : Float := 0
  earlyCost : Float := 0
  slackCost : Float := 0
  scheduledValue : Float := 0
  errorCap : Float := 0
  priceSlack : Float := 0
  riseValue : Float := 0
  riseBill : Float := 0
  coreValue : Float := 0
  coreBill : Float := 0
  deriving Inhabited

def GapAudit.add (x y : GapAudit) : GapAudit :=
  ⟨x.callback+y.callback,x.restricted+y.restricted,x.other+y.other,
    x.gridValue+y.gridValue,x.earlyCost+y.earlyCost,x.slackCost+y.slackCost,
    x.scheduledValue+y.scheduledValue,x.errorCap+y.errorCap,x.priceSlack+y.priceSlack,
    x.riseValue+y.riseValue,x.riseBill+y.riseBill,x.coreValue+y.coreValue,x.coreBill+y.coreBill⟩

def GapAudit.scale (x : GapAudit) (f : Float) : GapAudit :=
  ⟨x.callback*f,x.restricted*f,x.other*f,
    x.gridValue*f,x.earlyCost*f,x.slackCost*f,x.scheduledValue*f,x.errorCap*f,x.priceSlack*f,
    x.riseValue*f,x.riseBill*f,x.coreValue*f,x.coreBill*f⟩

/-- Reprice the actual requests at the posted grid deadlines. All
other rejections stay closed. Count each disagreement once.
The earliest possible callback gives a second upper price which can
recover grid misses even before the actual request time is known.
This replay uses eventual receipts and never supplies them to stepHost. -/
private def auditDeadline (c : EvalWeights Float) (ys : FloatArray) (start slots : Nat)
    (differences : List DeadlineDifference) (g : GapAudit) : Except String GapAudit := do
  let mut pending := differences
  let mut actual := 0.0
  let mut posted := 0.0
  let mut early := 0.0
  let mut slack := 0.0
  let mut scheduled := 0.0
  let mut over := 0.0
  let m := c.missed
  for k in [start:start+slots] do
    let closed := decide (ys[k]! < 0)
    let mut grid := closed
    let mut byFloor := closed
    if let q :: rest := pending then
      if q.firstSlot ≤ k then
        unless k < q.firstSlot+q.count && (!q.delivery || (closed && q.scheduled)) do
          throw "Invalid deadline disagreement"
        grid := (closed && !q.delivery) || q.grid
        byFloor := (closed && !q.delivery) || q.scheduled
        if k+1 == q.firstSlot+q.count then pending := rest
    if closed then actual := actual+m
    if grid then posted := posted+m
    if byFloor then scheduled := scheduled+m
    if byFloor && !closed then over := over+m
    if closed && !grid then early := early+m
    if grid && !closed then slack := slack+m
  let tol := 1e-8*(1+g.restricted+posted)
  let unused := min (posted+early) scheduled - actual
  let width := min (early+slack) over
  unless pending.isEmpty && (actual-g.restricted).abs ≤ tol && posted.isFinite &&
      scheduled.isFinite && over.isFinite && unused.isFinite && width.isFinite &&
      -tol ≤ unused && unused ≤ width+tol && scheduled ≤ actual+over+tol &&
      early.isFinite && slack.isFinite && g.other ≤ posted+tol &&
      actual ≤ posted+early+tol && posted ≤ actual+slack+tol do
    throw "Ordered deadline prices disagree with the receiver Bellman value"
  return { g with
    gridValue := posted, earlyCost := early, slackCost := slack
    scheduledValue := scheduled, errorCap := width, priceSlack := unused}

/-- Bellman values on the realized information states, holding subsequent
buffers and positions fixed. A later change of state is a separate cost. -/
structure PositionPrice where
  minimum : Float := 0
  missedOpportunity : Float := 0
  deriving Inhabited

private def inRise (d : Device) (bands : List (Nat × Nat)) (k : Nat) : Bool :=
  d.callbacks[k/d.line.block]!.atT < d.line.time k && bands.any (fun (a,b) => a ≤ k && k < b)

/-- Recompute the binary service value after opening only the union
of the specified slot intervals. Preserve compulsory callback mutes.
This is an offline pass over the scored slots. -/
private def relaxedValue (c : EvalWeights Float) (d : Device) (ys : FloatArray)
    (w : Window) (bands : List (Nat × Nat)) : Float := Id.run do
  let stop := d.line.before w.stop
  let mut cost := 0.0
  for i in [:outputSlots d.line w] do
    let k := stop-1-i
    let mute := ys[k]! < 0
    if !mute then continue
    if !inRise d bands k then cost := cost+c.missed
  return cost

/-- Compare the realized change in the binary value with the sum of
physical interval prices and its affine bound. Include every command
through the source cutoff, even if lost or outside the scored window. -/
private def auditRises (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float) (r : Fin R)
    (w : Window) (cap : Timeline) (d : Device) (ys : FloatArray) (ds : Array (Decision R))
    (g : GapAudit) (h : Float) : Except String (Float × Float × List (Nat × Nat)) := do
  let last := natFloor (Float.exp maxClockLogRateK * w.stop * cfg.rate)
  let density := p.weights.missed * (Float.exp maxClockLogRateK * cfg.rate)
  let mut bands := []
  let mut charge := 0.0
  let mut count := 0
  for cmd in ds do
    if last < cmd.newSwitch then continue
    let levels := (List.finRange R).map fun i => (i,cmd.levels.getD i.val 0)
    if !revised cmd.previous levels then continue
    count := count+1
    let old := assocGet cmd.previous r 0
    let step := assocGet levels r 0 - old
    charge := charge + riseCharge density p.weights.missed h step
    if h < step && cmd.newSwitch < (cap.starts.size-1)*cap.block then
      let t := cap.time cmd.newSwitch + old + h/2
      let lo := d.line.before t
      let hi := d.line.before (t+(step-h))
      if lo < hi then bands := (lo,hi) :: bands
  let value := if bands.isEmpty then g.restricted else relaxedValue p.weights d ys w bands
  let (slope,fee) := switchPrices cfg p h
  let limit := slope*p.knobs.maxLat + fee*count.toFloat
  let tol := 1e-8*(1 + g.restricted + charge)
  unless value.isFinite && charge.isFinite && g.callback ≤ value+tol &&
      value ≤ g.restricted+tol && g.restricted-value ≤ charge+tol && charge ≤ limit+tol do
    throw s!"Inconsistent rise costs on speaker {r.val}, width {h}, value {value}, charge {charge}"
  return (g.restricted-value,charge,bands)

private def auditGapsWithPositions (c : EvalWeights Float) (d : Device) (ys : FloatArray)
    (w : Window) (s : SpeakerScore) (late : Nat)
    (delivery : List (Nat × Nat)) (expected : Nat)
    (offers : List (Nat × Nat)) (expectedOffers : Nat) : Except String (GapAudit × PositionPrice) := do
  let stop := d.line.before w.stop
  let slots := outputSlots d.line w
  let start := stop-slots
  unless stop ≤ ys.size do throw "Output trace ends inside the gap audit"
  let mut holes := delivery
  let mut rooms := offers
  let mut roomCount := 0
  let mut failures := 0
  let mut count := 0
  let mut mutes := 0
  for i in [:slots] do
    let k := stop-1-i
    let mute := ys[k]! < 0
    let closed := d.line.time k ≤ d.callbacks[k/d.line.block]!.atT
    if closed then
      unless mute do throw "Playback after the device deadline"
      count := count+1
    if mute then mutes := mutes+1
    if let (lo,hi) :: rest := holes then
      if lo ≤ k && k < hi then
        unless start ≤ lo && hi ≤ stop && mute && !closed do throw "Invalid delivery failure"
        failures := failures+1
        if lo == k then holes := rest
    if let (lo,hi) :: rest := rooms then
      if lo ≤ k && k < hi then
        unless start ≤ lo && hi ≤ stop && mute && !closed do throw "Invalid position offer"
        roomCount := roomCount+1
        if lo == k then rooms := rest
  unless count == late && mutes == s.muted && count ≤ mutes do
    throw "The receiver mask disagrees with physical misses or late callbacks"
  unless holes.isEmpty && failures == expected && count+failures ≤ mutes do
    throw "Delivery mask disagrees with the receiver"
  unless rooms.isEmpty && roomCount == expectedOffers && count+roomCount ≤ mutes do
    throw "Position mask disagrees with the receiver"
  let price (n : Nat) := c.missed*n.toFloat
  unless (price mutes).isFinite do throw "Nonfinite miss price"
  return ({callback := price count, restricted := price mutes, other := price (mutes-failures)},
    ⟨price (mutes-roomCount),price roomCount⟩)

private def auditGaps (c : EvalWeights Float) (d : Device) (ys : FloatArray)
    (w : Window) (s : SpeakerScore) (late : Nat)
    (delivery : List (Nat × Nat)) (expected : Nat) : Except String GapAudit :=
  Prod.fst <$> auditGapsWithPositions c d ys w s late delivery expected [] 0

/-- Rates in the scored interval. The extra callback cost is measured
against the same binary optimum as the Bellman receiver charge. -/
structure CommandAudit where
  muted : Float := 0
  predictedMuted : Float := 0
  price : Float := 0
  callbackPrice : Float := 0
  refund : Float := 0
  squared : Float := 0
  persistence : Float := 0
  disagreement : Float := 0
  unseen : Float := 0
  commandFloor : Float := 0
  commandCeiling : Float := 0
  deriving Inhabited

/-- Only commands seen by the drain get definite credit. Any missing
suffix is late, but its commands could be either plays or mutes. -/
private def CommandAudit.issuedCredit (a : CommandAudit) (m slots : Float) : Float × Float :=
  let possible := slots - a.muted
  (m * (possible - a.unseen), m * possible)

private def CommandAudit.accumulate (x y : CommandAudit) (f : Float) : CommandAudit :=
  ⟨x.muted+f*y.muted, x.predictedMuted+f*y.predictedMuted,
    x.price+f*y.price, x.callbackPrice+f*y.callbackPrice,
    x.refund+f*y.refund, x.squared+f*y.squared,
    x.persistence+f*y.persistence, x.disagreement+f*y.disagreement, x.unseen+f*y.unseen,
    x.commandFloor+f*y.commandFloor, x.commandCeiling+f*y.commandCeiling⟩

/-- Read the prediction before the command. True device times are used
only to audit the separate compulsory callback mask. A scoring suffix
not requested by the drain consists entirely of compulsory mutes. -/
private def auditCommands (c : EvalWeights Float) (mass : Nat) (commands : ByteArray)
    (slots : Nat) (late : Nat → Bool) (paid : Float) : Except String CommandAudit := do
  unless commands.size ≤ slots do throw "Too many receiver commands"
  let mut q : CommandRisk Float := .init
  let mut playing := false
  let mut missing := 0
  let mut closed := 0
  let mut predicted := 0.0
  let mut price := 0.0
  let mut squared := 0.0
  let mut persistence := 0
  let mut disagreement := 0.0
  let mut refund := 0.0
  for i in [:slots] do
    if h : i < commands.size then
      let risk := q.read playing
      predicted := predicted + risk
      price := price + q.price c.missed playing
      let mute := commands[i] == 0
      let err := risk - (if mute then 1 else 0)
      squared := squared + err*err
      if playing == mute then persistence := persistence+1
      let diff := risk - (if playing then 0 else 1)
      disagreement := disagreement + diff*diff
      if mute then
        missing := missing+1
      q := q.observe mass playing mute
      playing := !mute
    let failed := late i
    if failed then
      closed := closed+1
      -- A mute that missed its device deadline counts once.
      if i < commands.size && !playing then refund := refund+c.missed
    else
      unless i < commands.size do throw "Unobserved command before a timely callback"
  let m := c.missed
  let bill := m * missing.toFloat
  let callback := m * closed.toFloat
  -- Compare the predictions with the fixed persistence rule. Both
  -- start with exactly the same two predictions, so the initial
  -- squared distance in CommandRisk.score_balance is zero.
  let lambda := (mass+1).toFloat
  let dist := q.afterPlay*q.afterPlay + (q.afterMute-1)*(q.afterMute-1)
  let score := squared + disagreement + lambda*dist
  let budget := persistence.toFloat + squared/lambda
  unless score.isFinite && (score-budget).abs ≤ 1e-7*(1+budget) do
    throw "Command prediction squared error disagrees with the online score identity"
  let switchBudget := (commandScoreFactor mass : Float) * persistence.toFloat
  let half := (commandScoreFactor mass : Float) / 2
  let uniformBudget := half*half*commands.size.toFloat + lambda
  unless squared ≤ min uniformBudget switchBudget + 1e-7*(1+switchBudget) do
    throw "Command forecast exceeded its squared error bound"
  let correction := lambda * m * (q.afterPlay + q.afterMute - 1)
  let tol := 1e-7*(1+bill+callback+price+correction.abs)
  unless price.isFinite && q.afterPlay ≥ 0 && q.afterPlay ≤ 1 &&
      q.afterMute ≥ 0 && q.afterMute ≤ 1 && -tol ≤ refund && (bill+callback-refund-paid).abs ≤ tol &&
      (bill-price-correction).abs ≤ tol &&
      (price - m*predicted).abs ≤ tol do
    throw "Command forecast or callback overlap disagrees with receiver service"
  -- Both completions of an unseen suffix yield the same physical mutes.
  let unseen := slots-commands.size
  let upper := bill + m*unseen.toFloat
  return ⟨missing.toFloat,predicted,price,callback,refund,
    squared,persistence.toFloat,disagreement,unseen.toFloat,bill,upper⟩

/-- Most recent sender prediction at each request. The receiver may still
be using an older command. Before the first commitment there is no
prediction and the entire cost remains in the residual. -/
private def issuedForecast (p : DerivedParams Float) (d : Decision R) (r : Fin R) : Float :=
  let g := max 1 p.knobs.latGrid
  let j := gridFloorIdx g p.knobs.maxLat (d.levels.getD r.val 0)
  (d.risks.getD r.val []).getD j 1

/-- Individual charges per second on the recorded schedule. Sync is
the only pairwise cost. Keep it in the group score. -/
structure SpeakerAccount where
  costs : CostVec Float
  slots : Float
  coverage : Float
  pending : Nat

private def speakerAccount (cap : Timeline) (target : Field) (out : Timeline)
    (s : SpeakerScore) (w : Window) : SpeakerAccount :=
  let m := scoreTrace cap target #[s] w #[0]
  ⟨m.costs, (outputSlots out w).toFloat / (w.stop-w.warm), m.coverage, m.pending⟩

/-- Replay settles source crossings. Keep the original output charges
and the allowance for the last unresolved change of speed. -/
private def replayedCosts (old new : CostVec Float) : CostVec Float :=
  {old with sync := new.sync, latency := new.latency, tracking := new.tracking}

private def SpeakerAccount.replay (old new : SpeakerAccount) : SpeakerAccount :=
  {old with costs := replayedCosts old.costs new.costs, coverage := new.coverage}

/-- Savings over that device's silent output slots. Muting all other
outputs eliminates every sync pair. That schedule saves this amount
divided by the original speaker count, including any silent devices. -/
private def SpeakerAccount.saving (s : SpeakerAccount) (c : EvalWeights Float)
    (tailPerSecond : Float) : Float :=
  c.missed * s.slots - s.costs.weightedSum c - c.roughness * tailPerSecond * s.pending.toFloat

/-- Prices for covering every scored source frame at a single speaker.
Choose the delay of each frame independently. This relaxation ignores
sync, changes of speed and misses, even when playing everything
would require them. Neither price describes an executable schedule. -/
structure FullTiming where
  unconstrained : Float
  requested : Float
  slots : Nat
  duration : Float
  expensive : Float

private def fullTiming (cap : Timeline) (target : Field) (out : Timeline)
    (times : FloatArray) (lookahead : Nat) (step : Float) (w : Window)
    (c : EvalWeights Float) : Except String FullTiming := do
  let mut free := 0.0
  let mut cost := 0.0
  let mut duration := 0.0
  let mut expensive := 0.0
  let start := if w.warm == 0 then 0 else cap.before w.warm
  let stop := cap.before w.stop
  -- Timeline.time interpolates using the next block boundary even
  -- for the right endpoint of the final scored source interval.
  if start < stop then
    unless stop < (cap.starts.size-1)*cap.block && (stop-1+lookahead-1)/cap.block < times.size do
      throw "Incomplete source or request history for full coverage"
  for n in [start:stop] do
    let t := cap.time n
    let dt := cap.time (n+1) - t
    let delay := times[(n+lookahead-1)/cap.block]! - step - t
    let price := arrivalPrice c.latency c.tracking (target t)
    let paid := price delay * dt
    free := free + price 0 * dt
    cost := cost + paid
    duration := duration + dt
    if paid ≥ c.missed then expensive := expensive + dt
  unless free ≤ cost && cost.isFinite && expensive ≤ duration do
    throw "Inconsistent timing costs for full coverage"
  return ⟨free,cost,outputSlots out w,duration,expensive⟩

private def priceCoverage (cfg : AlgConfig (Fin H) R Float) (world : Sample H R)
    (lookahead : Nat) (w : Window) (c : EvalWeights Float) : Except String (List FullTiming) := do
  let cap := world.cap
  let blocks := (cap.line.before w.stop + lookahead - 1 + cfg.capBlock - 1) / cfg.capBlock
  let step := Float.exp maxClockLogRateK / cfg.rate
  (List.finRange R).mapM fun r => do
    let times ← requestBounds cap world.outs[r] (world.earliest cfg.sender (cfg.host r))
      blocks (w.stop + w.drain)
    fullTiming cap.line world.target world.outs[r].line times lookahead step w c

/-- One-way network transit from audio send to receiver interface.
Receiver scheduling delay is separate. Lost packets have no transit time. -/
structure WireSample where
  delivered : Nat
  lost : Nat
  median : Option Float
  p95 : Option Float

private def wireSample (delays : Array Float) (lost : Nat) : WireSample :=
  let sorted := delays.qsort (· < ·)
  let nearestRank (percent : Nat) := sorted[(percent * sorted.size + 99) / 100 - 1]?
  ⟨sorted.size, lost, nearestRank 50, nearestRank 95⟩

/-- Count a buffered slot in full. Only a slot relying on an overdue
original spends one unit of that block's allowance. -/
structure WindowCredits where
  missing : Std.HashMap Nat Nat := ∅
  ready : Nat := 0
  charged : Nat := 0
  excess : Nat := 0
  outside : Nat := 0
  deriving Inhabited

def WindowCredits.add (a : WindowCredits) (size : Nat) : WindowClaim → WindowCredits
  | .ready => {a with ready := a.ready + 1}
  | .outside => {a with outside := a.outside + 1}
  | .missing b =>
    let n := a.missing.getD b 0
    if n < size then {a with missing := a.missing.insert b (n+1), charged := a.charged + 1}
    else {a with excess := a.excess + 1}

/-- Consecutive denials with the same witness share a run in this offline
audit. The event history is available only after all requests are scored. -/
private abbrev Denials := List (Nat × Nat × WindowClaim)

private def recordDenial (xs : Denials) (k : Nat) (w : WindowClaim) : Denials :=
  if w == .ready then xs else
    match xs with
    | (i,j,old) :: rest =>
      if j == k && old == w then (i,k+1,w) :: rest else (k,k+1,w) :: xs
    | [] => [(k,k+1,w)]

/-- Remove the union of on-time rise intervals *before* applying the
per-original cap. A removed request can free a charge for another slot. -/
private def afterRises (size : Nat) (xs : Denials) (released : Nat → Bool) : WindowCredits :=
    Id.run do
  let mut out : WindowCredits := {}
  for (i,j,w) in xs do
    for k in [i:j] do
      if !released k then out := out.add size w
  return out

/-- Cap claims on each original at its frame count. A packet that
arrives late can contribute visible slots later in the same block.
The gross count includes lost and overwritten blocks as if available.
Subtract their full-prior ceilings before using it as play credit. -/
structure BlockClaims where
  windows : WindowCredits := {}
  pendingClaims : Nat := 0
  denials : Denials := []
  remaining : WindowCredits := {}
  counts : Std.HashMap Nat (Nat × Nat × Nat) := ∅
  mature : Nat := 0
  offered : Nat := 0
  gross : Nat := 0
  visible : Nat := 0
  deriving Inhabited

def BlockClaims.add (a : BlockClaims) (size b : Nat) (absent seen : Bool)
    (pastDeadline : Bool := false) : BlockClaims :=
  let (n,m,l) := a.counts.getD b (0,0,0)
  let i := (decide (n < size)).toNat
  let j := (seen && m < size).toNat
  let k := (pastDeadline && l < size).toNat
  { a with
    counts := a.counts.insert b (n+i,m+j,l+k)
    mature := a.mature + k
    offered := a.offered + i
    gross := a.gross + (if absent then i else j)
    visible := a.visible + j }

/-- Divide the possible upper bounds on forward share evenly from
one half to one. The fallback covers the open end of the range.
For each share, vary the RTT gate across the usable time budget. -/
private def transitGates (pi τ : Float) (pairs : Nat) : Transit.Gates Float :=
  let best (s : Float) := Id.run do
    let cut (k : Nat) := τ * (k+1).toFloat / (pairs+2).toFloat / s
    let mut b := cut 0
    let mut best := Transit.leg pi τ s b pairs
    for k in [1:pairs+1] do
      let price := Transit.leg pi τ s (cut k) pairs
      if price < best then
        b := cut k
        best := price
    return b
  let n := (pairs+1).toFloat
  let steps := (List.range (pairs+1)).map fun k =>
    let z := Float.log ((n+k.toFloat)/(n-k.toFloat)) / population.splitCap
    (z, best (Transit.forwardShare z))
  ⟨best 1, steps⟩

/-- Per-speaker cutoff shared by the population sweep and the replay.
Only the analysis sees these cutoffs and the physical round trip. -/
private def probeCut (maxRtt d : Float) (steps i : Nat) : Float :=
  min maxRtt (d * steps.toFloat / (steps.toFloat+1)) * ((i+1).toFloat / steps.toFloat)

/-- The same physical handover under two packet indices. The fixed
index is the block number. No state or messages are changed. -/
structure DirectAudit where
  blocks : Nat := 0
  overwritten : Nat := 0
  fixed : Nat := 0
  original : Nat := 0
  fixedOnly : Nat := 0
  originalOnly : Nat := 0
  onTimeShare : Float := 0
  deriving Inhabited

def DirectAudit.record (a : DirectAudit) (kept : Bool) (handed deadline : Float)
    (fixed actual : Option Float) (share : Float := 0) : DirectAudit :=
  let x := directBy kept handed deadline fixed
  let y := directBy kept handed deadline actual
  { blocks := a.blocks+1
    overwritten := a.overwritten + (!kept).toNat
    fixed := a.fixed + x.toNat
    original := a.original + y.toNat
    fixedOnly := a.fixedOnly + (x && !y).toNat
    originalOnly := a.originalOnly + (y && !x).toNat
    onTimeShare := a.onTimeShare + (if y then share else 0) }

private def directArrival (p : Option (Original Float)) : Option Float :=
  match p with
  | some (.delivered _ t) => some t
  | _ => none

/-- Source blocks with handovers inside the scored interval. Measure
arrival at the kernel separately from first authorization, which may
include repairs. The example uses the known request lead as τ. -/
structure ReceiptAudit where
  direct : DirectAudit := {}
  -- True only for a remote beyond every cutoff in the wire calculation.
  coveredRoute : Bool := false
  -- Offline inputs to the clipped delivery calculation, absent for a local speaker.
  route : Option (Float × Float) := none
  blocks : Nat := 0
  timely : Nat := 0
  kernelLate : Nat := 0
  shortLate : Nat := 0
  forwardFitsLate : Nat := 0
  quietLate : Nat := 0
  stalledLate : Nat := 0
  usedSlack : Nat := 0
  -- Request counts cover the scored output slots, including requests
  -- against packets sent before warm-up ended.
  atRequest : Nat := 0
  shortfall : Nat := 0
  early : Nat := 0
  deriving Inhabited

private def lateOriginal (limit : Float) (packet : Option (Original Float)) : Bool :=
  match packet with
  | some (.delivered reach _) => decide (limit < reach)
  | _ => false

def ReceiptAudit.record (a : ReceiptAudit) (τ stampLimit handover rtt forward : Float)
    (packet : Option (Original Float)) (first : Option Float) (charged stalled : Bool := false) : ReceiptAudit :=
  let late := lateOriginal stampLimit packet
  let quiet := late && forward ≤ τ && !charged
  { a with
    blocks := a.blocks+1
    timely := a.timely + (first.any (fun t => decide (t ≤ stampLimit))).toNat
    kernelLate := a.kernelLate + late.toNat
    shortLate := a.shortLate + (late && rtt ≤ τ).toNat
    forwardFitsLate := a.forwardFitsLate + (late && forward ≤ τ).toNat
    quietLate := a.quietLate + quiet.toNat
    stalledLate := a.stalledLate + (quiet && stalled).toNat
    usedSlack := a.usedSlack + (lateOriginal (handover+τ) packet && !late).toNat }

/-- Offline check at the real request. The cursor is the capture boundary
at or just before the shifted output time. Zero means no block is due. -/
private def dueBoundary (d : Timeline) (lag output : Float) (start : Nat) : Nat := Id.run do
  let mut i := start
  while i+1 < d.starts.size && d.starts[i+1]! + lag ≤ output do
    i := i+1
  return i

structure BufferAudit where
  cursor : Nat := 0
  firstSlot : Nat := 0
  lastReady : Option Nat := none
  closed : Nat := 0
  available : Nat := 0
  idle : Nat := 0
  selected : Nat := 0
  confirmed : Nat := 0
  byProbes : Nat := 0
  stale : Nat := 0
  freshIdle : Nat := 0
  deriving Inhabited

/-- Process each capture boundary once, including the history preceding
the scoring window. Later arrivals and repairs do not reset this clock. -/
private def BufferAudit.record {H R : Nat} (a : BufferAudit) (cfg : AlgConfig (Fin H) R Float)
    (p : DerivedParams Float) (h : Fin H) (st : AlgState (Fin H) R Float)
    (handed : Nat) (cap : Device) (packets : Originals) (lag τ asked output : Float)
    (fits played : Bool) (r : Fin R) (line : Timeline) (k : Nat) (fresh : Bool) :
    Except String BufferAudit := do
  if output ≤ asked then return {a with closed := a.closed + 1}
  let i := dueBoundary cap.line lag output a.cursor
  if i == 0 then return a
  unless i+1 < cap.line.starts.size do throw "Missing end of capture interval in buffer audit"
  let b := i-1
  let start := b*cfg.capBlock
  let cached := frameHeld st.held start
  let deadline (j : Nat) := supplyDeadline cfg.rate cfg.capBlock (cap.line.time ((j+1)*cfg.capBlock-1)) τ
  let timely (j : Nat) :=
    let hand := cap.callbacks[j]!.atT
    let arrival := if h == cfg.sender then some hand
      else directArrival (packets[(h.val,j)]?.map OriginalRecord.packet)
    directBy (cap.kept cfg.capBuffer j) hand (deadline j) arrival
  let mut last := a.lastReady
  for j in [a.cursor:i] do
    if timely j && (h == cfg.sender || packets[(h.val,j)]?.any (·.ready)) then last := some j
  let first := if i == a.cursor then a.firstSlot else line.before (cap.line.starts[i]! + lag)
  let selected := cached && timely b && RequestBuffer.inQuota cfg.rate cfg.capBlock first k
  let byProbes := h == cfg.sender || (packets[(h.val,b)]?.any (·.byProbes) &&
    decide (RequestBuffer.syncAge cfg p r τ 0 ≤ p.knobs.syncWin))
  let confirmed := h == cfg.sender || last.any fun j => decide (RequestBuffer.syncAge cfg p r τ (b-j) ≤ p.knobs.syncWin)
  if fits then
    if timely b then
      unless deadline b < asked && handed ≤ b+2*p.cacheCap && cached do
        throw s!"Missing timely block {b} in the receiver cache at {asked}"
    if cached then
      unless candPlayableK p.lookahead st.held (start+(p.lookahead-1)).toFloat &&
          candPlayableK p.lookahead st.held (i*cfg.capBlock-p.lookahead).toFloat do
        throw s!"Incomplete resampling interval in block {b}"
  if selected && byProbes && !confirmed then throw s!"Missing clock despite probe coverage at {asked}"
  if confirmed && !fresh then throw s!"Stale clock despite a timely ready original at {asked}"
  if !fresh && played then throw s!"Playback without a fresh clock at {asked}"
  return {a with
    cursor := i, firstSlot := first, lastReady := last
    available := a.available + cached.toNat
    idle := a.idle + (cached && !played).toNat
    selected := a.selected + selected.toNat
    confirmed := a.confirmed + (selected && confirmed).toNat
    byProbes := a.byProbes + (selected && byProbes).toNat
    stale := a.stale + (selected && !fresh).toNat
    freshIdle := a.freshIdle + (selected && fresh && !played).toNat}

/-- Use one synchronization window per restart of the proof calculation.
Reserve half the speed margin on each side of unit pace. If there is no
speed margin, use one frame per window. Neither choice affects playback. -/
private def serviceWindow (rate : Float) (p : DerivedParams Float) : Nat × Float :=
  let count := max 1 (rate * p.knobs.syncWin).ceil.toUInt64.toNat
  let margin := 1 - OfferCone.slow p.knobs.speedBound
  (count, if 0 < margin then margin/2 else 1/count.toFloat)

/-- The count uses request information alone. Keep the actual commands
only to check the claim on every disjoint interval in the native run. -/
structure ServiceAudit where
  center : Option Float := none
  band : Option (Float × Float) := none
  fitted : Option (Float × Float) := none
  directFee : Float := 0
  motionFee : Float := 0
  motionOpen : Float := 0
  motionCount : Nat := 0
  motionLost : Nat := 0
  motionSelected : Nat := 0
  recovery : Option (Float × Float) := none
  recoverySlots : Float := 0
  recoveryCount : Nat := 0
  recoveryLost : Nat := 0
  recoverySelected : Nat := 0
  recoveryIdle : Nat := 0
  extraRecovery : Nat := 0
  selectedExtra : Nat := 0
  scan : ServiceScan Float := {}
  envelope : RestartReach Float := .empty
  series : RestartSeries Float := .initial
  seriesPlayed : Bool := false
  cone : Option (Float × Float) := none
  fromCone : Nat := 0
  selectedCone : Nat := 0
  window : OfferCone.Window Float := ⟨(0,0),none⟩
  retryWindow : RetryWindow Float := .initial 0
  windowDebt : Float := 0
  extraCandidates : Nat := 0
  windowCount : Nat := 0
  windowSelected : Nat := 0
  windowLost : Nat := 0
  confirmedCount : Nat := 0
  confirmedSelected : Nat := 0
  pendingCandidates : Nat := 0
  windowOpening : Float := 0
  windowCharge : Float := 0
  forced : Nat := 0
  additional : Nat := 0
  selectedForced : Nat := 0
  possible : Nat := 0
  selectedPossible : Nat := 0
  claims : BlockClaims := {}
  receipts : ReceiptAudit := {}
  buffer : BufferAudit := {}
  witnessed : Bool := false
  credited : Nat := 0
  issued : Nat := 0
  deriving Inhabited

def ServiceAudit.certified (a : ServiceAudit) : Nat :=
  max a.credited a.series.count

def ServiceAudit.block {H R : Nat} (a : ServiceAudit) (cfg : AlgConfig (Fin H) R Float)
    (p : DerivedParams Float) (h : Fin H) (st : AlgState (Fin H) R Float) (now : Float)
    (r : Fin R) (orig : Float) (b lo hi : Nat) (commands : List (Nat × Float))
    (handed cutoff : Nat) (held : Held) (cap : Device) (line : Timeline) (packets : Originals) (asked τ : Float) :
    Except String ServiceAudit := do
  let bs := cfg.outBlock r
  let mut rest := commands
  let mut out := a
  let lag := RequestBuffer.lag cfg r τ
  let fits := RequestBuffer.fits cfg p r τ
  let (period,step) := serviceWindow cfg.rate p
  let mut last := assocGet st.lastPlayed r none
  -- Use the receiver's order of operations at Float boundaries. Solving
  -- the delay inequalities for x before testing x can round differently.
  let guard : Nat → Float → Bool :=
    if syncIsFresh cfg p.knobs h st now && stepAskedFenceOk cfg p h st now then
      match st.capRef with
      | some (ref,read,_) => stepAskedGuard cfg p h st r orig ref read
      | none => fun _ _ => false
    else fun _ _ => false
  for k in [b*bs:min hi ((b+1)*bs)] do
    let played := rest.head?.any (fun q => q.1 == k)
    let o := serviceOffer cfg p h st now r orig k
    let next := out.scan.step p.knobs.speedBound p.playout.jumpRefill k o
    let direct := out.envelope.pace.forces p.knobs.speedBound p.playout.gain o
    let forced := direct || out.envelope.forces p.knobs.speedBound p.playout o
    let certified := OfferCone.forces out.cone p.knobs.speedBound p.playout.gain o
    if certified && !direct then
      throw s!"Earlier-offer bound exceeded the feedback guarantee on speaker {r.val}, slot {k}"
    let d := PaceEnvelope.radius p.knobs.speedBound p.playout.gain
    let width := max (3*d) (cfg.rate * p.knobs.lqrGateFrac * p.syncErrGate / 2)
    let center := OfferCone.follow d width o out.center
    let band := OfferCone.guideBand d o out.band (center.map fun x => (x-width,x+width))
    let directFee := OfferCone.motionFee p.knobs.speedBound step o out.band band
    -- Start the tighter calculation at the scoring boundary with
    -- the same reference and the same opening charge as the direct one.
    let (fitted,fee) := if lo ≤ k then OfferCone.fit p.knobs.speedBound step d o out.fitted band
      else (band,0)
    let claim := OfferCone.forces out.band p.knobs.speedBound p.playout.gain o
    let initial := if k == lo then out.band.elim 0 (fun x => OfferCone.opening step x out.cone)
      else out.motionOpen
    let u := p.knobs.speedBound
    let recoveryClaim := lo ≤ k && OfferCone.recoveryTest u p.playout.gain step o out.recovery
    let (recovery,cost) := if lo ≤ k then OfferCone.recover u step d o out.recovery band
      else (band,0)
    let debit := if k == lo then OfferCone.recoveryCost u step out.band out.cone
      else out.recoverySlots
    let cone := OfferCone.add out.cone p.knobs.speedBound p.playout.gain o
    let replay := if k == 0 then RetryWindow.initial period else out.retryWindow
    let interval := OfferCone.forces (some out.window.bounds) p.knobs.speedBound p.playout.gain o
    let localTest := replay.candidate p.knobs.speedBound p.playout o out.window.bounds
    let confirmed := RetryWindow.confirmed localTest certified out.windowDebt
    unless (!interval || localTest) && (!confirmed || played) do
      throw s!"Invalid finite service claim on speaker {r.val}, slot {k}"
    let anchor := if (k+1) % period == 0 then some (cap.line.before (line.time k)).toFloat else none
    let (window,correction) := out.window.advance p.knobs.speedBound p.playout.gain step o anchor
    let replay' := replay.advance p.knobs.speedBound p.playout o period step window.bounds anchor.isSome
    let debt := RetryWindow.remaining step out.windowDebt correction
    let opening := if k == lo then RetryWindow.opening step out.windowDebt else out.windowOpening
    -- Forget playback history for the optimistic count. A nonempty
    -- offer need not be reachable from the last issued position.
    let possible := (o.firstIn p.knobs.speedBound p.playout none k).isSome
    if (localTest || claim || recoveryClaim) && !possible then
      throw s!"Finite service claim outside current guard on speaker {r.val}, slot {k}"
    if played && !possible then
      throw s!"Receiver issued a command outside every service band on speaker {r.val}, slot {k}"
    if forced && !played then
      throw s!"Regulator envelope claimed a withheld command on speaker {r.val}, slot {k}"
    let envelope := out.envelope.advance p.knobs.speedBound p.playout o
    let mut claims := out.claims
    if let some (j,x) := firstSourceRequest p cfg.capBlock k o.target last then
      if lo ≤ k && j < cutoff && serviceFromBlock cfg p h st now r orig k handed j x then
        let seen := held.contains (h.val,j)
        if seen && (!played || !rest.head?.any (fun q => q.2 == x)) then
          throw s!"Receiver lost a guaranteed play at speaker {r.val}, slot {k}, source block {j}"
        let lost := match packets[(h.val,j)]? with
          | some ⟨.lost _,_,_,_,_,_⟩ => h != cfg.sender
          | _ => false
        let stamp := cap.line.time ((j+1)*cfg.capBlock-1)
        let ready := supplyDeadline cfg.rate cfg.capBlock stamp τ
        claims := claims.add cfg.capBlock j (!cap.kept cfg.capBuffer j || lost) seen (ready < asked)
    if lo ≤ k then
      -- The proof counts a prefix. Start the scored suffix with a snapshot
      -- of all possible receiver states, without spending warm-up commands.
      let prior := if k == lo then ⟨out.envelope,k,0⟩ else out.series
      let series := prior.step p.knobs.speedBound p.playout o k forced envelope
      let seen := out.seriesPlayed || played
      let closed := series.count > prior.count
      if closed && !seen then
        throw s!"No command on speaker {r.val} in restart interval [{prior.start},{k}]"
      let buffer ← out.buffer.record cfg p h st handed cap packets lag τ asked (line.time k) fits played
        r line k (syncIsFresh cfg p.knobs h st now)
      let selected := buffer.selected > out.buffer.selected
      out := {out with
        buffer := buffer, series, seriesPlayed := !closed && seen
        motionSelected := out.motionSelected + (selected && claim).toNat
        recoverySelected := out.recoverySelected + (selected && recoveryClaim).toNat
        recoveryIdle := out.recoveryIdle + (selected && !played && recoveryClaim).toNat
        selectedForced := out.selectedForced + (selected && forced).toNat
        selectedExtra := out.selectedExtra + (selected && recoveryClaim && !forced).toNat
        selectedCone := out.selectedCone + (selected && certified).toNat
        windowSelected := out.windowSelected + (selected && localTest).toNat
        confirmedSelected := out.confirmedSelected + (selected && confirmed).toNat
        possible := out.possible + possible.toNat
        selectedPossible := out.selectedPossible + (selected && possible).toNat}
      let overdue (j : Nat) := j < cutoff && !held.contains (h.val,j) &&
        let stamp := cap.line.time ((j+1)*cfg.capBlock-1)
        supplyDeadline cfg.rate cfg.capBlock stamp τ < asked
      let owner := windowOwner cfg p h st now r orig k handed overdue
      let prior := windowClaim p o.target k last (guard k) owner
      let hit := pendingClaim p o.target k last prior (pendingOwner cfg p h st now r orig k handed overdue)
      if let .missing j := hit then
        unless overdue j && decide (handed ≤ j) == (prior == .outside) do
          throw s!"Invalid deadline assignment at speaker {r.val}, slot {k}, source block {j}"
      unless (hit == .ready) == played do
        throw s!"Buffered window and play disagree at speaker {r.val}, slot {k}, claim={repr hit}, played={played}"
      claims := {claims with
        pendingClaims := claims.pendingClaims + (prior == .outside && hit != .outside).toNat
        windows := claims.windows.add cfg.capBlock hit
        denials := recordDenial claims.denials k hit}
    -- Carry the actual command into the following slot, including
    -- retry balance and pace. A muted slot leaves memory unchanged.
    if played then
      let expected := rest.head?.map Prod.snd
      let (mem,y) := playSampleStep p.knobs.speedBound p.playout (fun x => some x == expected)
        o.target last k
      unless y == expected do throw s!"Cannot recover play memory at speaker {r.val}, slot {k}"
      last := mem
      rest := rest.tail
    let hit := next.count != out.scan.count
    let witness := out.witnessed || played
    if hit && !witness then
      throw s!"No command on speaker {r.val} in certified interval [{out.scan.start},{k}]"
    out := {out with
      center,band,fitted, motionOpen := initial, motionFee := out.motionFee + fee
      directFee := out.directFee + (if lo ≤ k then directFee else 0)
      motionCount := out.motionCount + (lo ≤ k && claim).toNat
      motionLost := out.motionLost + (lo ≤ k && claim && !certified).toNat
      recovery, recoverySlots := debit + cost
      recoveryCount := out.recoveryCount + recoveryClaim.toNat
      extraRecovery := out.extraRecovery + (recoveryClaim && !forced).toNat
      recoveryLost := out.recoveryLost + (recoveryClaim && !played).toNat
      scan := next, envelope, claims, witnessed := !hit && witness
      cone, fromCone := out.fromCone + (certified && lo ≤ k).toNat
      window, windowOpening := opening, windowDebt := debt, retryWindow := replay'
      extraCandidates := out.extraCandidates + (localTest && !interval && lo ≤ k).toNat
      windowCount := out.windowCount + (localTest && lo ≤ k).toNat
      windowLost := out.windowLost + (localTest && !played && lo ≤ k).toNat
      confirmedCount := out.confirmedCount + (confirmed && lo ≤ k).toNat
      pendingCandidates := out.pendingCandidates + (localTest && !confirmed && lo ≤ k).toNat
      windowCharge := out.windowCharge + (if lo ≤ k then correction else 0)
      forced := out.forced + (forced && lo ≤ k).toNat
      additional := out.additional + (forced && !direct && lo ≤ k).toNat
      credited := out.credited + (hit && lo ≤ out.scan.start).toNat
      issued := out.issued + (played && lo ≤ k).toNat}
  return out

/-- A separate check from the trace of actual mutes. Each counted block
intersects the score window, but only slots in the window earn credit. -/
structure CallbackAudit where
  service : ServiceAudit := {}
  positions : PositionCounts := {}
  price : PositionPrice := {}
  coveredSlots : Nat := 0
  ready : Nat := 0
  inactive : Nat := 0
  entry : Nat := 0
  gap : Nat := 0
  switch : Nat := 0
  timing : Nat := 0
  credit : Nat := 0
  empty : Nat := 0
  deriving Inhabited

def CallbackAudit.add (a : CallbackAudit) (test : RunCheck) (slots : Nat) : CallbackAudit :=
  match test with
  | .ready => { a with ready := a.ready+1, credit := a.credit+slots }
  | .inactive => { a with inactive := a.inactive+1 }
  | .entry => { a with entry := a.entry+1 }
  | .gap => { a with gap := a.gap+1 }
  | .switch => { a with switch := a.switch+1 }
  | .timing => { a with timing := a.timing+1 }

def CallbackAudit.timely (a : CallbackAudit) : Nat :=
  a.ready + a.inactive + a.entry + a.gap + a.switch + a.timing

def callbackCount (lo hi bs : Nat) : Nat :=
  if lo < hi then (hi-1)/bs + 1 - lo/bs else 0

/-- Counts in one speaker's scored output window. A missed device deadline
precludes playback at that slot regardless of the sender's decision. -/
structure OutputGaps where
  -- The first covering step for these source frames can occur during drain.
  heardFrames : Nat
  slots : Nat
  muted : Nat
  skipped : Nat
  breaks : Nat
  runs : Nat
  longest : Nat
  late : Nat
  noSync : Nat
  causes : FreshCounts Nat
  barriers : Nat
  shortage : Nat
  pace : PaceAudit
  callbackBill : Float
  serviceReserve : Float
  exitBreak : Bool
  checked : CallbackAudit
  callbacks : Nat
  -- Unlike the window above these fields include preceding output slots.
  prefixSkipped : Nat
  issuedAdvance : Float
  peakDraw : Float
  erasedPlays : Nat
  unseenPrefix : Nat

/-- Only frame coverage changes when settling later crossings.
Keep all output counts and the receiver audit at the original horizon. -/
def OutputGaps.replay (old new : OutputGaps) : OutputGaps :=
  {old with heardFrames := new.heardFrames}

def OutputGaps.uninterrupted (g : OutputGaps) : Bool :=
  g.slots > 0 && g.muted == 0 && g.skipped == 0 && g.breaks == g.exitBreak.toNat

private def outputGaps (s : SpeakerScore) (slots late stale : Nat) (causes : FreshCounts Nat)
    (barriers : Nat := 0) (callbackBill : Float := 0) (serviceReserve : Float := 0)
    (checked : CallbackAudit := {}) (callbacks : Nat := 0)
    (playback : Playback := {}) (unseen : Nat := 0) (pace : PaceAudit := {}) : OutputGaps :=
  ⟨s.heardFrames,slots,s.muted,s.skipped,s.breaks,s.muteRuns,s.longestMute,late,stale,causes,barriers,
    playback.buffer.extra,pace,callbackBill,serviceReserve,s.exitBreak,checked,callbacks,s.prefixSkipped,playback.issuedAdvance,
    playback.peakDraw,playback.erasedPlays,unseen⟩

/-- Fraction of the scoring window covered by subsequent nominal
rounds, with the survival probability applied at each transition. -/
private def holdExposure (w : Window) (start period survival : Float) : Float := Id.run do
  if w.stop ≤ start || period ≤ 0 || w.stop ≤ w.warm then return 0
  let mut total := 0.0
  let mut weight := survival
  for j in [:natFloor ((w.stop-start)/period)] do
    let t := start + (j+1).toFloat*period
    total := total + weight * max 0 (min w.stop (t+period) - max w.warm t)
    weight := weight * survival
  return total/(w.stop-w.warm)

inductive PriceRequest where
  | epoch (n : Nat)
  | rise (n : Nat)
  | higher (epoch index : Nat)
  | admission (block speaker : Nat)
  deriving BEq

/-- Both prices are computed before forking the replay. Keep the forecast
at the one-round optimum to distinguish prediction from action selection. -/
structure RiseAudit where
  additional : Float
  move : Float
  held : Float
  firstStep : Float
  firstMove : Float
  firstHeld : Float
  deriving BEq

inductive SenderChoice where
  | levels (issued proposed : List Float) (gain margin : Float) (review : BufferReview Float)
  | higher (issued proposed : List Float) (forecast : Float)
  | rise (issued proposed : List Float) (room step linear quadratic gain : Float) (audit : RiseAudit)
  | admission (ready : Bool) (radius margin switchUpper interval error : Float)
  deriving BEq

def SenderChoice.changed : SenderChoice → Bool
  | .levels issued proposed .. | .rise issued proposed .. | .higher issued proposed .. => issued != proposed
  | .admission .. => true

/-- Log the decision independently of its outcome. The physical time is
used only to check the common history of two replays. -/
structure DecisionVisit where
  atT : Float
  block : Nat
  decision : SenderChoice
  deriving BEq

/-- One opportunity per speaker per handover. An offer can be priced
even when the sender has no packet to that destination. -/
structure AdmissionAudit where
  total : Nat := 0
  eligible : Nat := 0
  declined : Nat := 0
  longPath : Nat := 0
  largestDeclinedBase : Float := 0
  largestDeclinedRadius : Float := 0
  positive : Nat := 0
  regret : Float := 0
  dependent : Float := 0
  decisionGap : Float := 0
  crossTerm : Float := 0
  largest : Float := 0
  excess : Float := 0
  moment : Float := 0
  inflation : Float := 0
  violation : Float := 0
  deriving Inhabited

private def AdmissionAudit.addOffer (a : AdmissionAudit) (count : Nat) (rate : Float)
    (p : DerivedParams Float) (offer : Option (Bool × Float)) (baseRtt : Float) : AdmissionAudit :=
  let next := {a with total := a.total + 1}
  match offer with
  | none => next
  | some (ready,x) =>
    let loss (bit : Bool) := max 0 (admissionSwitchUpper count bit rate p.knobs.syncRisk
      p.syncBudget x p.weights)
    let cost := loss ready
    let wider (bit : Bool) := dependentRegret count bit rate p.knobs.syncRisk
      p.syncBudget x p.weights
    let joint := wider ready
    let gap := max 0 (joint - wider (!ready))
    -- Audit only. The sender never receives the propagation floor.
    let price := peerPrice count p.weights * p.knobs.syncRisk
    let observed := min (square x) (square p.syncBudget)
    let cap := price * observed
    let cross := if ready then 2 * price * x * p.syncBudget else 0
    {next with
      dependent := a.dependent + joint
      decisionGap := a.decisionGap + gap
      crossTerm := a.crossTerm + cross
      moment := a.moment + cap
      inflation := a.inflation + price * max 0 (observed - square (baseRtt / 2))
      violation := max a.violation (max (cost - cap)
        (max (joint - cost - cross) (gap - (joint - cost))))
      eligible := a.eligible + 1
      declined := a.declined + (!ready).toNat
      longPath := a.longPath +
        (!ready && decide (baseRttCeiling p.syncBudget p.knobs.maxReplyLag < baseRtt)).toNat
      largestDeclinedBase := max a.largestDeclinedBase (if ready then 0 else baseRtt)
      largestDeclinedRadius := max a.largestDeclinedRadius (if ready then 0 else x)
      positive := a.positive + (decide (0 < cost)).toNat
      regret := a.regret + cost
      largest := max a.largest cost
      excess := max a.excess (cost - loss (!ready))}

structure Trial where
  gaps : List OutputGaps
  gapRates : GapAudit
  blockedRates : GapAudit
  extraBlocked : Float
  forecast : Float
  commands : CommandAudit
  result : Measured
  silenceRate : Float
  transit : WireSample
  switches : Nat
  outliers : Nat
  rounds : Nat
  maxNet : Float
  weight : Float
  sent : Nat
  lost : Nat
  retries : Nat
  copies : Nat
  scheduledCopies : Nat
  skippedCopies : Nat
  largestBatch : Nat
  late : Float
  unavailable : Float
  stale : Float
  beforeSync : Float
  preProbe : Float
  forcedMute : Float
  inGateStale : Float
  staticSq : Float
  probeMoment : Float
  receiverMoment : Float
  excessMoment : Float
  senderMoment : Float
  atCeiling : Float
  staticEnvelope : Float
  wait : SyncWaitCounts Float
  offers : AdmissionAudit
  policy : Float
  duringRise : Float
  causes : FreshCounts Float
  decisions : Array String
  audit : WindowAudit
  supply : ServiceCounts Float
  demand : DemandCounts Float
  physical : PhysicalCounts Float
  arrival : ArrivalAudit
  addedFrameCost : Float
  fullTiming : List FullTiming
  accounts : List SpeakerAccount
  visit : Option DecisionVisit
  receipt : Option (Float × Option CallbackPrice)
  continuation : Option Measured
  continuationGaps : List OutputGaps
  commandSeconds : Float
  extraCommandSeconds : Float
  laterReplays : List (Option Measured)

/-- Subdivide the first block and each successive doubling at the
requested CDF resolution. Stop at the admission price or the first
infeasible exchange. The proof allows any finite list per speaker. -/
private def probeDeadlines (p : DerivedParams Float) (block : Float) (pairs : Nat) : List Float := Id.run do
  let mut ds := #[]
  let mut lo := 0.0
  let mut hi := block
  while lo < hi && hi.isFinite && 2 < p.pingMsgs do
    for i in [1:pairs+2] do
      let d := lo + (hi-lo) * (i.toFloat / (pairs+1).toFloat)
      let rtt := ProbeGrid.roundTrip p d
      if d ≤ 0 || p.tick + (rtt + p.tick) ≥ ProbeGrid.maxPongAge p ||
          ProbeGrid.replyLag p d > p.knobs.maxReplyLag || rtt > 2*p.knobs.maxLat ||
          ProbeGrid.exchangePrice p d ≥ p.syncBudget then
        return ds.toList
      ds := ds.push d
    lo := hi
    hi := hi + hi
  return ds.toList

/-- Only the offline price uses the RMS target from the population.
Use a block for the sync scale. The proof permits any two positive
ratios. A unit ratio keeps the split defined at zero device noise. -/
private def readingSplit (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float) :
    Float × Float × Float :=
  let rms := Float.sqrt (Readout.deviceSq cfg p.knobs)
  let ratio (x : Float) := if 0 < rms && 0 < x then x / rms else 1
  (ratio cfg.blockDur, ratio (Float.sqrt targetSecond), rms)

private def guardBudget (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float)
    (pairs : Nat) (travel : Fin H → Float × Float) : GuardBudget :=
  let ds := probeDeadlines p cfg.blockDur pairs
  let b := ProbeGrid.guardFloor cfg p pairs (fun _ => ds)
  let g := syncRadius cfg p
  let paid := (List.finRange R).foldl (fun a r =>
    let (f,v) := travel (cfg.host r)
    let radius := if cfg.host r == cfg.sender then 0 else
      let offset := gatedOffset (ProbeGrid.exclusionThreshold p) f v
      ProbeGrid.guardPath b (ProbeGrid.gridIntercept cfg p r pairs ds) (ProbeGrid.gridSlope pairs)
        (if offset.isSome then f+v else 0) (offset.getD 0)
    a + square (g + radius)) 0
  ⟨g,b,paid⟩

private def timelyProbes (cfg : AlgConfig (Fin H) R Float) (deadline sent : Float)
    (act : AlgAction (Fin H) R Float) : Bool :=
  sent ≤ deadline && cfg.remotes.all (fun dst => act.sends.any (fun x =>
    x.1 == dst && match x.2.1 with | .ping _ => true | _ => false))

set_option maxHeartbeats 600000 in
/-- Run the shared controller on a single chronologically ordered queue.
Priorities match State.key. Serial numbers break equal-rank ties in send order. -/
def simulateCell (cfg : AlgConfig (Fin H) R Float) (params : DerivedParams Float)
    (world : Sample H R) (w : Window) (budgets : Fin R → Float) (pairs : Nat)
    (traceLevels windows : Bool) (account : Bool := false)
    (request : Option PriceRequest := none) (takeProposal : Bool := false)
    (replayTiming : Bool := false) :
    Except String (Trial × Array FloatArray) := do
  let timingAudit := windows || replayTiming
  let mut visit : Option DecisionVisit := none
  let priceTimer := !takeProposal && (request matches some (.epoch _))
  let mut receipt : FirstReceipts → Array RequestLog → Option (Float × Option CallbackPrice) := fun _ _ => none
  let mut calls : Array RequestLog := Array.replicate R #[]
  let mut first : FirstReceipts := ∅
  let mut prices : SenderPrices R := ∅
  let mut packets : Originals := ∅
  let mut wire : WireGroups := ∅
  let mut epochs := [0]
  let mut snapshots := #[]
  let mut forecasts := Array.replicate R (0 : Float)
  let mut accrued := Array.replicate R (0 : Float)
  let spans := world.outs.map fun d =>
    let stop := d.line.before w.stop
    (stop-outputSlots d.line w,stop)
  let mut decisions := #[]
  let mut checks : Array (Nat × (FirstReceipts → Array RequestLog → Except String String)) := #[]
  let mut commandSeconds := 0.0
  let limit := w.stop + w.drain
  let mut queue : Calendar H R := ∅
  queue := queue.insert (world.cap.callbacks[0]!.atT,0,0) (.cap 0)
  for r in List.finRange R do
    queue := queue.insert (world.outs[r].callbacks[0]!.atT,1+r.val,0) (.out r 0)
  let mut states : Vector (AlgState (Fin H) R Float) H :=
    Vector.replicate H (AlgState.init params.knobs.latGrid)
  let mut traces := Array.replicate R ({} : Playback)
  let mut checked := Array.replicate R ({} : CallbackAudit)
  let mut bands := Vector.replicate H (none : Option (Float × Float))
  -- A separate view of the very same probes from the sending host.
  -- Built for the paired decision audit even on the alternate replay.
  let mut peerBands := Vector.replicate H (none : Option (Float × Float))
  -- Evaluation only. Probe arrivals use sender time and never enter the receiver.
  let mut history := Vector.replicate H ([] : List (Float × Float))
  -- Hidden oscillator and path data enter only the post-hoc timing check.
  let rates := world.hosts.map fun host =>
    ProbeBand.pairDrift world.hosts[cfg.sender].envelope host.envelope
  let mut offline := Vector.replicate H (none : Option (Float × Float))
  let travel := fun h : Fin H =>
    ((world.links[cfg.sender][h].map (·.base)).getD 0,
      (world.links[h][cfg.sender].map (·.base)).getD 0)
  let mut directed := Array.replicate R FloatArray.empty
  let mut senderRadii := Array.replicate R FloatArray.empty
  let mut radii := Array.replicate R FloatArray.empty
  let mut latencyInputs : Array (Array LatencyInput) := Array.replicate R #[]
  let mut symbols : Std.HashMap (Nat × Nat) (List Nat) := ∅
  let mut held : Held := ∅
  let mut serial := 0
  let mut sent := 0
  let mut lost := 0
  let mut transit := #[]
  let mut audioLoss := 0
  let mut retries := 0
  let mut copies := 0
  let mut scheduledCopies := 0
  let mut skippedCopies := 0
  let spareWindow := spareWindowFits cfg params
  let mut largestBatch := 0
  let mut outliers := 0
  let mut counts := Array.replicate (H*H) 0
  let handover := world.cap.callbacks[0]!.atT
  let probeBy := handover + probeWaitSeconds (initialTick cfg params)
  let mut probed := false
  let mut wait : SyncWaitCounts Nat := default
  let mut offers : AdmissionAudit := {}
  let mut prev := -(1.0/0)
  while let some (key,ev) := queue.minEntry? do
    let t := key.1
    if !t.isFinite || t < prev then throw "Non-finite or reversed event time"
    if t >= limit then break
    prev := t
    queue := queue.erase key
    let (h,obs) ← match ev with
      | .cap b => do
        let d := world.cap
        let bs := cfg.capBlock
        let cb := d.callbacks[b]!
        if cb.outlier && w.inside t then outliers := outliers + 1
        if b+1 < d.callbacks.size then
          queue := queue.insert (d.callbacks[b+1]!.atT,0,b+1) (.cap (b+1))
        let kept := d.kept cfg.capBuffer b
        if kept then
          held := held.insert (cfg.sender.val,b)
          if windows || priceTimer then first := first.insert (cfg.sender.val,b) t
        let frames := if kept then (List.range' (b*bs) bs).map fun n =>
            (n,world.target (d.line.time n))
          else []
        pure (cfg.sender,AlgObs.handed frames cb.report)
      | .out r b => do
        let d := world.outs[r]
        let cb := d.callbacks[b]!
        if cb.outlier && w.inside t then outliers := outliers + 1
        if b+1 < d.callbacks.size then
          queue := queue.insert (d.callbacks[b+1]!.atT,1+r.val,b+1) (.out r (b+1))
        let bs := cfg.outBlock r
        pure (cfg.host r,AlgObs.asked r (List.range' (b*bs) bs) cb.report)
      | .timer h => pure (h,AlgObs.timer)
      | .msg src dst msg sym reach => do
        let mut frames := []
        if let some (g,i) := sym then
          let k := params.fecK
          let seen := symbols.getD (dst.val,g) []
          let seen := if seen.contains i then seen else i :: seen
          symbols := symbols.insert (dst.val,g) seen
          let blocks := (recovered k seen).map (g*k+·)
          for b in blocks do
            if (windows || priceTimer) && !held.contains (dst.val,b) then
              first := first.insert (dst.val,b) t
            held := held.insert (dst.val,b)
          frames := blocks.flatMap fun b => List.range' (b*cfg.capBlock) cfg.capBlock
        pure (dst,AlgObs.received src msg frames (world.hosts[dst].clk.read reach))
    let clk := world.hosts[h].clk
    let now := clk.read t
    if h == cfg.sender && (request matches some (.admission ..)) then
      if let .received peer _ _ _ := obs then
        peerBands := peerBands.set peer (ProbeBand.update ProbeBand.drift peer peerBands[peer] ⟨now,obs⟩)
    if timingAudit then
      bands := bands.set h (ProbeBand.update ProbeBand.drift cfg.sender bands[h] ⟨now,obs⟩)
      offline := offline.set h (ProbeBand.update rates[h] cfg.sender offline[h] ⟨now,obs⟩)
      if h == cfg.sender then
        if let .received peer (.pong t1 t2 t3) _ stamp := obs then
          let ps := assocGet states[h].peerSync peer PeerSyncState.empty
          if (updatePeerSync params.knobs params.syncSlopeCap now t1 t2 t3 stamp ps).2.isSome then
            let rtt := (t2-t1) + (stamp-t3)
            history := history.set peer ((now,rtt) :: history[peer])
    let (issued,action) := stepHost cfg params h states[h] ⟨now,obs⟩
    let mut st := issued
    let mut act := action
    let rise := request == some (.rise issued.epochId)
    let higher := match request with
      | some (.higher epoch j) => if epoch == issued.epochId then some j else none
      | _ => none
    if h == cfg.sender && (higher.isSome || rise || request == some (.epoch issued.epochId)) &&
        timerCommitted states[h] issued then
      unless obs matches .timer do throw "An epoch changed outside a timer"
      unless visit.isNone do throw "Sender committed the same epoch twice"
      let (levels,choice) ← if let some j := higher then do
          let levels := Higher.levels params issued.levels j
          let forecast := higherForecast cfg params states[h] issued
          let gain := (forecast 0).total - (forecast j).total
          unless j ≤ max 1 params.knobs.latGrid && gain.isFinite do
            throw "Invalid higher deadline index or price"
          pure (levels,SenderChoice.higher (issued.levels.map Prod.snd) (levels.map Prod.snd) gain)
        else if rise then do
          let (start,hold) := riseParts cfg params states[h] issued
          let rounds := holdRounds params
          let q := start.extend hold rounds
          let x := q.step
          let levels := raisedLevels issued.levels x
          let gain := q.gain x
          unless q.room.isFinite && q.linear.isFinite && q.quadratic.isFinite &&
              0 ≤ x && x ≤ q.room && q.room ≤ max 0 (drainStep params) &&
              q.quadratic ≥ 0 && gain.isFinite && gain ≥ 0 &&
              0 ≤ rounds && rounds.isFinite && start.room == hold.room &&
              (gain - (start.gain x + rounds * hold.gain x)).abs ≤
                1e-8*(1+gain+(start.gain x).abs) &&
              gain ≥ q.gain start.step - 1e-8*(1+gain) &&
              gain ≥ q.gain q.room - 1e-8*(1+gain) &&
              levels.all (fun item => item.2 ≤ params.knobs.maxLat) do
            throw "Invalid common change to a held schedule"
          pure (levels,SenderChoice.rise (issued.levels.map Prod.snd) (levels.map Prod.snd)
            q.room x q.linear q.quadratic gain
            ⟨rounds,start.gain x,hold.gain x,start.step,start.gain start.step,hold.gain start.step⟩)
        else do
          let levels := timerProposal cfg params states[h] issued
          let predicted := timerGain cfg params states[h] issued levels
          let margin := timerMargin (params.weights.missed*cfg.rate) predicted
          let review := bufferReview cfg params states[h] issued levels
          let value := review.value
          let again := review.step value
          unless predicted.isFinite && 0 ≤ margin && margin ≤ params.weights.missed*cfg.rate &&
              value.isFinite && 0 ≤ review.additional && 0 ≤ review.survive && review.survive ≤ 1 &&
              (review.gain predicted).isFinite && (again-value).abs ≤ 1e-8*(1+value.abs) &&
              (issued.levels != levels || (predicted == 0 && value == 0)) do
            throw "Invalid timer forecast or buffer continuation value"
          pure (levels,SenderChoice.levels (issued.levels.map Prod.snd) (levels.map Prod.snd)
            predicted margin review)
      visit := some ⟨t,issued.capCount,choice⟩
      if priceTimer then
        receipt := timerReceiptGain cfg params states[h] issued limit world.cap.line
      if takeProposal then
        (st,act) := useTimerProposal levels issued action
    if let some (.admission block speaker) := request then
      if let .cap b := ev then
        if b == block then
          let some r := (List.finRange R).find? (·.val == speaker) | throw "Speaker index out of range"
          let dst := cfg.host r
          if let some (ready,radius) := admissionOffer params issued dst now then
            let bits := action.sends.filterMap fun (d,msg,_) => match msg with
              | .audio _ _ _ _ _ info => if d == dst then some info.ready else none
              | _ => none
            unless bits.all (· == ready) do throw "Admission disagrees with sender packets"
            if !bits.isEmpty then
              unless visit.isNone do throw "Sender repeated the same handover"
              let margin := admissionMargin R cfg.rate params.knobs.syncRisk params.syncBudget radius params.weights
              let upper := admissionSwitchUpper R ready cfg.rate params.knobs.syncRisk params.syncBudget radius params.weights
              unless radius.isFinite && margin.isFinite && upper.isFinite do
                throw "Non-finite sender admission price"
              let some (l,u) := peerBands[dst] | throw "Clock estimate without a returned probe"
              let offset := (syncInfoFor params issued dst now).off
              let interval := ProbeBand.distance ProbeBand.drift l u now offset
              -- Only this offline check reads the other clock.
              let error := (offset - (world.hosts[dst].clk.read t - now)).abs
              unless interval.isFinite && error ≤ interval + 1e-9*(1+now.abs+offset.abs) do
                throw "Clock estimate outside sender timestamp interval"
              visit := some ⟨t,b,.admission ready radius margin upper interval error⟩
              if takeProposal then act := setAdmission dst (!ready) action
    if windows && h == cfg.sender then
      if !probed && 2 < params.pingMsgs then
        if let .timer _ := ev then
          unless timelyProbes cfg probeBy t act do
            throw "First sender timer failed to offer timely probes"
          probed := true
      -- Audit the finite sum in pacedFrames against the gated traffic.
      -- Use physical capture retention, independently of the sender cache.
      if let .cap b := ev then
        if w.inside t then
          offers := (List.finRange R).foldl (fun a r => a.addOffer R cfg.rate params
            (admissionOffer params issued (cfg.host r) now)
            (world.channelBase cfg.sender (cfg.host r) + world.channelBase (cfg.host r) cfg.sender)) offers
        let k := params.fecK
        let prevGroup := b / k - 1
        for dst in cfg.remotes do
          let rows := min params.fecParities (assocGet states[h].fecPar dst 0)
          let due := (pacedParitySlot k rows b).filter fun _ =>
            world.cap.kept cfg.capBuffer b && (List.range k).all fun m =>
              world.cap.kept cfg.capBuffer (prevGroup * k + m)
          let sentHere := act.sends.filter fun x => x.1 == dst
          let fresh := sentHere.filter fun x => laneOfMsg x.2.1 x.2.2 == .audioFresh
          let batch := fresh.map (·.2.2)
          let slots := repairSlots cfg params now (assocGet states[h].log (.audioRetx,dst) [])
          let dueCopy := world.cap.kept cfg.capBuffer b &&
            decide (params.arqReserve + params.cacheCap < slots)
          let sentOrder := sentHere.map fun x => (laneOfMsg x.2.1 x.2.2,x.2.2)
          let sym := some (b/k,b%k)
          let lag := copyLag cfg params states[h] dst
          let scheduled := dueCopy && decide (params.arqReserve + params.cacheCap + 1 + freshSpan cfg < slots)
            && decide (0 < lag ∧ lag ≤ b) && world.cap.kept cfg.capBuffer (b-lag)
          let expected := (batch.map fun s => (AlgLane.audioFresh,s)) ++
            (if dueCopy then [(.audioRetx,sym)] else []) ++
            (if scheduled then [(.audioRetx,some ((b-lag)/k,(b-lag)%k))] else [])
          unless sentOrder == expected do
            throw s!"Unexpected copy or changed lane order at block {b} for host {dst.val}"
          if spareWindow && world.cap.kept cfg.capBuffer b then
            unless batch.head? == some sym do
              throw s!"Missing fresh symbol under the spare budget at block {b} for host {dst.val}"
            if !dueCopy then
              let log := assocGet states[h].log (.audioRetx,dst) []
              let active := log.filter fun x => now - physRateBoundK < x.1
              let used := active.foldl (fun n x => n + x.2) 0
              let span := freshSpan cfg
              unless span < active.length || span * cfg.capBlock < used do
                throw s!"Spare denied below both traffic limits at block {b} for host {dst.val}"
              if w.inside t then skippedCopies := skippedCopies + 1
          if dueCopy then
            let free := repairSlots cfg params now (assocGet st.log (.audioRetx,dst) [])
            unless authorize held h.val k sym == sym && params.arqReserve + params.cacheCap ≤ free &&
                repairQuota params free == params.cacheCap do
              throw s!"Unauthorized copy or depleted repair quota at block {b} for host {dst.val}"
            if scheduled then
              unless params.arqReserve + params.cacheCap + freshSpan cfg ≤ free do
                throw "Scheduled copy depleted the handover reserve"
              if w.inside t then scheduledCopies := scheduledCopies + 1
            if w.inside t then copies := copies + 1
          match due with
          | some j =>
            let row := some (prevGroup,k+j)
            unless batch == [some (b/k,b%k),row] && authorize held h.val k row == row do
              throw s!"Missing or unauthorized parity row {j} at block {b} for host {dst.val}"
          | none =>
            if batch.any (fun s => s.any (fun i => k ≤ i.2)) then
              throw s!"Unscheduled parity at block {b} for host {dst.val}"
      if let .received origin (.feedback epoch gaps stats) _ _ := obs then
        let offered := (receiveFeedback cfg params origin states[h] now epoch gaps stats).2
        let requests := offered.map fun a => (a.1, some a.2.2)
        unless act.sends.map (fun x => (x.1, x.2.2)) == requests do
          throw "Retransmission batch changed at the outbound gate"
        if w.inside t then
          retries := retries + requests.length
          largestBatch := max largestBatch requests.length
    if let .out r b := ev then
      let (lo,hi) := spans[r]
      let bs := cfg.outBlock r
      let n := min hi ((b+1)*bs) - max lo (b*bs)
      if windows then
        accrued := accrued.modify r.val fun x => x + forecasts[r.val]! * n.toFloat
      let fresh := syncIsFresh cfg params.knobs h states[h] now
      let beforeStale := traces[r.val]!.stale
      -- A higher commanded delay opens an interval between the old and new
      -- presentation times of the same capture boundary. Measure overlap with
      -- fresh-sync mutes, without feeding any physical times to the controller.
      let rx := states[h]
      if priceTimer || (windows && traceLevels) then
        let lastOutput := world.outs[r].line.time ((b+1)*bs-1)
        let cache := requestCache cfg params h rx now t lastOutput
        if !cache.isEmpty then calls := calls.modify r.val (·.push (t,cache))
      let mut fullRun := false
      let last := act.plays.getLast?.any (fun q => q.1 + 1 == (b+1)*bs)
      let orig := Unisono.Solutions.Tight.stepAskedOrig1 cfg params rx now r
        (List.range' (b*bs) bs) world.outs[r].callbacks[b]!.report
      if windows && b*bs < hi then
        let cutoff := supplyPrefix cfg.rate w.stop cfg.capBlock cfg.capBuffer
        let service ← checked[r.val]!.service.block cfg params h rx now r orig b lo hi act.plays
          states[cfg.sender].capCount cutoff held world.cap world.outs[r].line packets t (budgets r)
        checked := checked.modify r.val (fun a => {a with service})
      if timingAudit then
        let sp := Unisono.Solutions.Tight.stepAskedSyncPair cfg h rx orig
        let width := ProbeBand.radius ProbeBand.drift cfg params r b now orig sp bands[h]
        unless radii[r.val]!.size == b && width.isFinite && 0 ≤ width do
          throw "Invalid probe interval or callback order"
        radii := radii.modify r.val (·.push width)
        let (fwd,rev) := travel h
        let narrow := ProbeBand.directed cfg params r b now orig sp bands[h] fwd rev rates[h] offline[h]
        unless narrow.isFinite && 0 ≤ narrow && narrow ≤ width do
          throw "Invalid propagation correction to the receiver interval"
        directed := directed.modify r.val (·.push narrow)
        let a := match rx.sync with
          | some info =>
            let xs := history[h].takeWhile (fun x => info.refTime - ProbeGrid.span params ≤ x.1)
            ProbeGrid.allowance params info.refTime xs
          | none => params.syncBudget
        let sr := ProbeGrid.radius cfg params r a
        unless sr.isFinite && 0 ≤ a && a ≤ params.syncBudget do
          throw "Invalid sender probe allowance"
        senderRadii := senderRadii.modify r.val (·.push sr)
        let adj := ProbeBand.adjustment cfg params r b now orig sp bands[h]
        let requestOffset := world.hosts[cfg.sender].clk.read t - now
        let arm := Readout.requestDrift cfg r
        latencyInputs := latencyInputs.modify r.val (·.push ⟨sp, rx.capRef, adj, orig, requestOffset, arm⟩)
        -- Only this audit sees the true clocks. Neither the interval
        -- nor the controller observes an output time or a true offset.
        for (k,_) in act.plays do
          let atK := world.outs[r].line.time k
          if t < atK then
            let correction := sp.1 + sp.2 * (k.toFloat / cfg.rate) - (orig + k.toFloat / cfg.rate)
            let truth := world.hosts[cfg.sender].clk.read atK - clk.read atK
            unless (correction-truth).abs ≤ narrow + 1e-9*(1+now.abs+orig.abs) do
              throw s!"Clock correction outside probe bound on speaker {r} at slot {k}"
            let tol := 1e-9*(1+now.abs+orig.abs)
            let shift := Readout.requestShift cfg.rate k sp orig requestOffset
            unless shift.isFinite && (correction-truth+shift).abs ≤ arm + tol do
              throw s!"Relative clock drift escaped the callback on speaker {r} at slot {k}"
            unless adj.1.isFinite && adj.2.isFinite && adj.2 ≥ 0 && adj.1.abs + adj.2 ≤ width + tol &&
                (correction+adj.1-truth).abs ≤ adj.2 + tol do
              throw s!"Adjusted clock interval failed on speaker {r} at slot {k}"
            -- A forced change of the admission bit can violate the original gate.
            if !(takeProposal && (request matches some (.admission ..))) then
              let terms := clockTerms cfg params r
              let dev := (orig + k.toFloat / cfg.rate - clk.read atK).abs
              let bound := sr + terms.driftArm * ProbeBand.drift + terms.readFactor * dev
              unless (correction-truth).abs ≤ bound + 1e-9*(1+now.abs+orig.abs) do
                throw s!"Clock correction outside sender allowance on speaker {r} at slot {k}"
      if 0 < n then
        let test := callbackCheck cfg params h rx now r orig (b*bs) bs
        let onTime := decide (t < world.outs[r].line.time (b*bs))
        if onTime then
          fullRun := test == .ready
          checked := checked.modify r.val (·.add test n)
        let empty := match test with
          | .inactive => true
          | .entry => !callbackOffer cfg params h rx now r orig (b*bs) bs
          | _ => false
        unless empty == act.plays.isEmpty do
          throw s!"First possible offer disagrees with the receiver on speaker {r.val}, block {b}"
        let firstIssued := act.plays.head?.any (fun q => q.1 == b*bs)
        unless firstIssued == (test != .entry && test != .inactive) && (!fullRun || last) do
          throw s!"Boundary commands disagree with the callback check on speaker {r.val}, block {b}"
        if empty then checked := checked.modify r.val (fun a => {a with empty := a.empty+1})
      let sw := rx.switchFrame / world.cap.line.block
      let rise := if sw < world.cap.line.starts.size then
          let boundary := world.cap.line.starts[sw]!
          (boundary + assocGet rx.prevLevels r 0, boundary + assocGet rx.levels r 0)
        else (0,0)
      let reason := freshMuteAt cfg params h rx now r (assocGet st.outOrigin r 0)
        (playableAt held h.val cfg.capBlock params.lookahead)
      let probe := if windows then
          some (requestAt cfg params h rx now r (assocGet st.outOrigin r 0))
        else none
      -- The queue processes every same-time request before a timer, so
      -- probed means strictly earlier here, as in probedBefore.
      let awaiting := if windows && h != cfg.sender && 2 < params.pingMsgs && !probed then
          some handover else none
      traces := traces.modify r.val (fun tr => recordBlock world.outs[r].line t h.val cfg.capBlock
        params.lookahead held act.plays w fresh (startupCutoff cfg params r) rise
        (assocGet rx.lastPlayed r none) reason tr probe awaiting
        (Unisono.Solutions.Tight.switchGuardGap cfg params h rx r (assocGet st.outOrigin r 0))
        (some params.knobs.speedBound) fullRun
        (positionAllowed cfg params h rx now r (assocGet st.outOrigin r 0))
        (some (fun k x => callbackReach cfg params h rx r orig k ((b+1)*bs) x))
        (· == assocGet st.lastPlayed r none) params.playout
        (if windows then some (serviceOffer cfg params h rx now r (assocGet st.outOrigin r 0))
          else none))
      if !fresh then
        let n := traces[r.val]!.stale - beforeStale
        let atSender := world.hosts[cfg.sender].clk.read t
        wait := wait.add (syncWait params states[cfg.sender] h atSender) n
    -- Integrate the stored command by parts. The true time is used
    -- only after the sender's choice, never for the duration forecast.
    if request.isSome && h == cfg.sender && committed states[h] st then
      let remaining := max 0 (w.stop - max t w.warm)
      commandSeconds := commandSeconds + remaining * (totalDelay st.levels - totalDelay states[h].levels)
    if (windows || traceLevels) && h == cfg.sender then
      if st.capCount == 0 && !st.levels.isEmpty then
        throw "Sender committed a schedule before the first capture handover"
      -- Check the Float controller against the sender deadline at the
      -- actual handover. Keep this separate from receipt and playout.
      if let .cap b := ev then
        if 0 < R && st.levels.isEmpty &&
            min params.knobs.maxReplyLag params.knobs.maxLat ≤ b.toFloat * cfg.blockDur then
          throw s!"No sender schedule after handover {b}"
      if windows && w.inside t then
        if let .cap b := ev then prices := prices.insert b st.levels
      unless timerCommitted states[h] st ==
          (states[h].epochId != st.epochId && !states[h].levels.isEmpty && committed states[h] st) do
        throw "Epoch and capture counters disagree at a timer commitment"
      if st.epochId != states[h].epochId then
        unless st.epochCap == states[h].capCount && states[h].epochCap < st.epochCap &&
            params.knobs.ermRoundDur ≤ (st.epochCap-states[h].epochCap).toFloat*cfg.blockDur do
          throw "A sender round closed without its capture budget"
        epochs := pushBounded (max 1 params.knobs.ermWindow + 1) st.epochCap epochs
        let old := states[h]
        if traceLevels && !old.levels.isEmpty &&
            old.switchFrame + levelSwitchCooldown cfg params.knobs ≤ old.capCount * cfg.capBlock then
          let offer := computeLevelList cfg params st.edges st.lastTarget st.roundHist old.levels
          if reviewNeeded params old.levels offer then
            let band := reviewBand cfg params st.edges st.lastTarget st.roundHist old.levels offer
            let take := preferRevision band
            unless band.1 ≤ band.2 && take == committed old st &&
                (if take then st.levels == offer else
                  st.levels == old.levels && st.prevLevels == old.prevLevels &&
                    st.switchFrame == old.switchFrame) do
              throw "Fractional deadline review disagrees with the issued schedule"
            decisions := decisions.push (s!"t={t} reviewLow={band.1} reviewHigh={band.2} " ++
              s!"reviewAccepted={take} heldLevels={old.levels} offeredLevels={offer}")
      if committed states[h] st then
        -- Compare with the most recent capture only after stepHost has acted.
        -- Lost blocks do not reveal their targets to the controller.
        let latest := st.capCount - 1
        let kept := world.cap.kept cfg.capBuffer latest
        let target := world.target (world.cap.line.time (latest * cfg.capBlock))
        if kept && st.lastTarget != target then
          throw s!"Sender used a stale target after kept block {latest}"
        if traceLevels then
          if windows && timerCommitted states[h] st then
            checks := checks.push (decisions.size,
              fun first calls => do
                let pair ← scoreTimerDelivery cfg params states[h] st limit world.cap.line first calls
                let higher ← higherTrace cfg params states[h] st limit world.cap.line first calls budgets
                pure (pair ++ higher))
          decisions := decisions.push (levelTrace cfg params t states[h] st ++
            s!" latestBlock={latest} kept={kept} targetErrorMs={1000 * (st.lastTarget - target)}")
        if windows then
          let d := snapshot cfg params (epochs.head?.getD 0) states[h] st
          forecasts := (List.finRange R).toArray.map (issuedForecast params d)
          snapshots := snapshots.push d
    states := states.set h st
    for alarm in act.timers do
      if now < alarm then
        let fire := clk.timeAt alarm
        if fire ≤ t then throw "Timer failed to advance"
        serial := serial + 1
        queue := queue.insert (fire,1+R+(R+2),serial) (.timer h)
    let mut wanted : List (Fin H × Nat) := []
    -- An output request or a source prefix in the scored window can
    -- refer to an original sent during warm-up. Keep its packet too.
    if windows then
      if let .cap b := ev then
        for dst in cfg.remotes do
          let start := counts[h.val*H + dst.val]!
          if let some q := systematicIndex dst (b / params.fecK,b % params.fecK) start act.sends then
            wanted := (dst,q) :: wanted
    for (dst,msg,sym) in act.sends do
      let some path := world.links[h][dst] | throw "Unexpected self-send"
      let idx := h.val*H + dst.val
      let q := counts[idx]!
      counts := counts.set! idx (q+1)
      let base := world.channelBase h cfg.sender
      if w.inside t then sent := sent+1
      let draw := path.reach t base q
      if w.inside t && h == cfg.sender then
        if let .audio _ _ _ _ true _ := msg then
          match draw.outcome with
          | .ok reach => transit := transit.push (reach - t)
          | .error _ => audioLoss := audioLoss + 1
      let authorized := authorize held h.val params.fecK sym
      if let .audio b _ _ _ false _ := msg then
        -- Capture copies use the current header and the exact symbol
        -- checked in sentOrder above. Feedback retries use their own header.
        let expected := match ev with
          | .cap n => if b == n then sym else none
          | _ => some (b / params.fecK,b % params.fecK)
        unless authorized.isSome && authorized == expected do
          throw s!"Wrong or unauthorized retry for block {b} at packet {q}"
      let packet ← match draw.outcome with
        | .ok reach => do
          let arrival := released world.hosts[dst].pauseFinish reach
          serial := serial + 1
          let event := Due.msg h dst msg authorized reach
          queue := queue.insert (arrival,1+R+hostRank cfg h,serial) event
          pure (Original.delivered reach arrival)
        | .error why => do
          if w.inside t then lost := lost+1
          pure (.lost why)
      if windows && h == cfg.sender then
        if let some (g,i) := authorized then
          let obs := match packet with
            | .delivered _ t => some t
            | _ => none
          let handed := match ev with | .cap b => some b | _ => none
          wire := wire.insert (dst.val,g)
            (⟨q,i,obs,handed,draw.timelyMass⟩ :: wire.getD (dst.val,g) [])
      if wanted.contains (dst,q) then
        let .cap b := ev | throw "Systematic packet outside a capture handover"
        unless authorized == some (b / params.fecK,b % params.fecK) do
          throw "Wrong or unauthorized systematic symbol at predicted packet index"
        let .audio _ _ _ _ _ info := msg | throw "Systematic symbol without a clock header"
        let xs := history[dst].takeWhile fun x => now - ProbeGrid.span params ≤ x.1
        let byProbes := ProbeGrid.admits cfg params b (ProbeGrid.allowance params now xs)
        let forced := takeProposal && (request matches some (.admission ..))
        if byProbes && !info.ready && !forced then
          throw s!"Probe coverage failed to open the clock header at block {b}, peer {dst.val}"
        packets := packets.insert (dst.val,b) ⟨packet,draw.inputs,q,draw.retry,info.ready,byProbes && !forced⟩
        wanted := wanted.erase (dst,q)
    unless wanted.isEmpty do throw "Systematic packet index missing from actual sends"
  let mut scores := #[]
  let mut gaps := []
  let mut requestsBySpeaker := #[]
  let mut gapPrices : GapAudit := {}
  let mut blockedPrices : GapAudit := {}
  let mut commandPrices : CommandAudit := {}
  let mut extraBlocked := 0
  let mut accounts := []
  let mut outputs := #[]
  let mut late := 0
  let mut unavailable := 0
  -- Only a release can widen the audit ceiling, only on its host.
  -- The bound on the original controller is always audited unchanged.
  let releasedHost := match takeProposal, request, visit with
    | true, some (.admission _ speaker), some ⟨_,_,.admission false ..⟩ =>
        if hs : speaker < R then some (cfg.host ⟨speaker,hs⟩) else none
    | _, _, _ => none
  let mut forced := 0
  let mut residual := 0
  let mut staticSq := 0.0
  let mut offsets := Array.replicate R (0.0 : Float)
  if windows && 2 < params.pingMsgs && probeBy < limit && !probed then
    throw "No sender timer by the first probe deadline"
  let mut stale := 0
  let mut policy := 0
  let mut supply : ServiceCounts Nat := default
  let mut demand : DemandCounts Nat := default
  let mut physical : PhysicalCounts Nat := default
  let mut duringRise := 0
  -- The repair comparison requires every member of a group to have
  -- a scored handover. Only the request and deadline checks need history.
  let scoredPackets := packets.filter fun key _ => prices.contains key.2
  for r in List.finRange R do
    let d := world.outs[r]
    let p := traces[r.val]!
    let mut differences := []
    if windows then
      if cfg.host r != cfg.sender && 2 < params.pingMsgs then
        let mut committed := 0
        for b in [:d.callbacks.size] do
          if d.callbacks[b]!.atT > probeBy then break
          for i in [:d.line.block] do
            if handover ≤ d.line.time (b*d.line.block + i) then committed := committed+1
        unless p.preProbe ≤ committed && committed.toFloat ≤ probeCommittedFrames cfg r (initialTick cfg params) do
          throw "Too many outputs committed by the first probe deadline"
      let h := cfg.host r
      let τ := budgets r
      let maxRtt := (transitGates (Float.acos (-1)) τ pairs).longest
      let forward := world.channelBase cfg.sender h
      let rtt := world.channelBase h cfg.sender + forward
      let mut receipts : ReceiptAudit := {}
      let cutoff := supplyPrefix cfg.rate w.stop cfg.capBlock cfg.capBuffer
      let claims := checked[r.val]!.service.claims
      let fromBlock := supplyPrefix cfg.rate w.warm cfg.capBlock cfg.capBuffer
      let mut direct : DirectAudit := {}
      for j in [fromBlock:cutoff] do
        let handed := world.cap.callbacks[j]!.atT
        let kept := world.cap.kept cfg.capBuffer j
        let stamp := world.cap.line.time ((j+1)*cfg.capBlock-1)
        let ddl := supplyDeadline cfg.rate cfg.capBlock stamp τ
        let packet := packets[(h.val,j)]?.map OriginalRecord.packet
        if h != cfg.sender && freshCapacity cfg params && kept && packet.isNone then
          if handed < limit then
            throw s!"Missing fresh original at speaker {r.val}, block {j}, handover {handed}"
          if handed ≤ ddl then
            throw "Increase the drain to observe the original for this deadline"
        let actual := if h == cfg.sender then some handed else directArrival packet
        let fixed ← if h == cfg.sender then pure (some handed) else do
          let some path := world.links[cfg.sender][h] | throw "Missing physical audio link"
          let draw := path.reach handed (world.channelBase cfg.sender cfg.sender) j
          match draw.outcome with
          | .ok t => pure (some (released world.hosts[h].pauseFinish t))
          | .error _ => pure none
        if directBy kept handed ddl actual then
          if ddl < limit then
            unless first[(h.val,j)]?.any (fun t => t ≤ ddl) do
              throw "On-time original did not authorize the block by its deadline"
          let (_,visible,mature) := claims.counts.getD j (0,0,0)
          unless !claims.windows.missing.contains j do
            throw "An on-time original was charged for an absent window"
          unless mature ≤ visible do
            throw "A mature proposal missed audio from an on-time original"
        let share := match packet with
          | some (.delivered reach _) =>
            if h == cfg.sender then 0 else
              Transit.wireFraction maxRtt τ rtt forward (reach - handed - forward)
          | _ => 0
        unless 0 ≤ share && share ≤ 1 do throw "Invalid share of the wire budget"
        direct := direct.record kept handed ddl fixed actual share
      unless direct.blocks == cutoff - fromBlock &&
          direct.fixed + direct.originalOnly == direct.original + direct.fixedOnly &&
          max direct.fixed direct.original + direct.overwritten ≤ direct.blocks do
        throw "Inconsistent direct delivery totals"
      let covered := h != cfg.sender && decide (maxRtt < rtt)
      unless !covered || direct.onTimeShare == direct.original.toFloat do
        throw "A path above the last cutoff lost its full wire credit"
      let route := if h == cfg.sender then none else some (maxRtt,rtt)
      receipts := {receipts with direct, coveredRoute := covered, route}
      for j in [:cutoff] do
        let handed := world.cap.callbacks[j]!.atT
        let (_,visible,mature) := claims.counts.getD j (0,0,0)
        if w.inside handed || visible + mature > 0 then
          let stamp := world.cap.line.time ((j+1)*cfg.capBlock-1)
          let ddl := supplyDeadline cfg.rate cfg.capBlock stamp τ
          -- With no spill or host pause the FIFO input, clipped time
          -- and handover agree. Only then inspect the other queues.
          let charged := world.cap.callbacks[j]!.paused ||
            supplyDeadline cfg.rate cfg.capBlock stamp 0 < handed ||
            world.links[cfg.sender][h].any (fun path => path.busyAtSender handed) ||
            world.hosts[h].pause ddl > 0
          let packet := packets[(h.val,j)]?.map OriginalRecord.packet
          if w.inside handed then
            let stalled := world.links[cfg.sender][h].any (fun path => path.stallAtRelease handed)
            receipts := receipts.record τ ddl handed rtt forward packet first[(h.val,j)]? charged stalled
          let quiet := h != cfg.sender && lateOriginal ddl packet && forward ≤ τ && !charged
          let count := requestClaims quiet mature visible
          receipts := {receipts with
            atRequest := receipts.atRequest + count
            shortfall := receipts.shortfall + (mature - count)
            early := receipts.early + (count - mature)}
      let wc := claims.windows
      unless claims.mature + receipts.early ≤ wc.ready + wc.charged do
        throw "A previously credited request was lost in the full resampling window"
      unless claims.visible ≤ receipts.atRequest && receipts.atRequest ≤ claims.offered &&
          receipts.atRequest + receipts.shortfall == claims.mature + receipts.early do
        throw "Receiver credits disagree with capped proposals at the actual requests"
      checked := checked.modify r.val fun a => {a with service := {a.service with receipts}}
      let before := supply.grid
      let earliest := world.earliest cfg.sender (cfg.host r)
      let (updated,diff) ← auditRequests cfg params r limit world.cap.line first p.runs supply
        (fun b => earliest world.cap.callbacks[b]!.atT)
      supply := updated
      differences := diff
      demand ← auditDemand cfg params r limit world.cap.line first prices p.runs
        (supply.grid - before) demand
      let unused (b q : Nat) : Except String (Option Float) := do
        let dst := cfg.host r
        let some path := world.links[cfg.sender][dst] | throw "Missing remote link"
        let sentAt := world.cap.callbacks[b]!.atT
        match (path.reach sentAt (world.channelBase cfg.sender cfg.sender) q).outcome with
        | .error _ => return none
        | .ok t => return some (released world.hosts[dst].pauseFinish t)
      physical ← auditPhysical cfg params r world.cap prices first scoredPackets wire demand.nominal physical
        earliest unused
    let mut ys := p.samples
    let mut missedDeadline := p.late
    -- A callback past the drain cannot authorize any earlier output.
    unless d.line.starts[d.line.starts.size-1]! ≥ limit do
      throw "Output timeline ends before the drain"
    let capacity := (d.line.starts.size-1) * d.line.block
    while ys.size < capacity && d.line.time ys.size < limit do
      if w.inside (d.line.time ys.size) then missedDeadline := missedDeadline+1
      ys := ys.push (-1)
    let score := scoreSpeaker cfg.rate world.cap.line d.line ys w radii[r.val]! latencyInputs[r.val]!
      senderRadii[r.val]! (ProbeGrid.radius cfg params r params.syncBudget) directed[r.val]!
      (ProbeGrid.coveredPath cfg params r (travel (cfg.host r)).1 (travel (cfg.host r)).2)
    if account then
      accounts := speakerAccount world.cap.line world.target d.line score w :: accounts
    outputs := outputs.push ys
    unless score.validResume do
      throw s!"Resume bound failed on speaker {r.val}, skipped={score.skipped}, limit={score.resumeLimit}"
    let prefixSlots := d.line.before w.stop
    let jumpLimit := skipLimit params.knobs.speedBound params.playout.jumpCap
      params.playout.jumpRefill prefixSlots.toFloat score.prefixMissed.toFloat
    unless jumpLimit.isFinite && score.prefixSkipped.toFloat ≤ jumpLimit + 1e-8 * (1 + jumpLimit) do
      throw s!"Excess forward jumps on speaker {r.val}, skipped={score.prefixSkipped} > {jumpLimit}"
    unless score.restartFits params.knobs.speedBound prefixSlots do
      throw s!"Excess restart skips on speaker {r.val}, skipped={score.prefixSkipped}"
    -- A request beyond the drain can only erase its own trailing positions.
    -- The observed prefix already contains every pair of audible endpoints.
    let upper := p.issuedAdvance + erasedSkipPrice params.knobs.speedBound 1 * p.erasedPlays.toFloat
    unless upper.isFinite && score.prefixSkipped.toFloat ≤ upper + 1e-8 * (1 + upper) do
      throw s!"Issued positions underprice speaker {r.val} skips, {score.prefixSkipped} > {upper}"
    if w.warm == 0 && score.prefixMissed != score.muted + score.skipped then
      throw "Prefix score omitted missed outputs"
    if score.muted != missedDeadline + p.unavailable + p.stale + p.policy then
      throw "Mute totals disagree with the scored playback"
    let slots := outputSlots d.line w
    unless score.muted ≤ slots && score.muteRuns ≤ score.muted && score.longestMute ≤ score.muted &&
        score.muted ≤ score.muteRuns * score.longestMute do
      throw s!"Invalid output gaps on speaker {r.val}"
    unless p.barriers + score.exitBreak.toNat ≤ score.breaks &&
        missedDeadline + max p.barriers p.buffer.extra ≤ score.muted + score.skipped do
      throw s!"Buffer lower count exceeds playback boundaries or misses on speaker {r.val}"
    let (values,price) ← auditGapsWithPositions params.weights d ys w score missedDeadline
      p.deliveryRuns p.causes.delivery
      p.positionRuns p.positions.offered
    let (values,claims) ← if windows then do
      let (riseValue,riseBill,riseBands) ← auditRises cfg params r w world.cap.line d ys snapshots values 0
      let (coreValue,coreBill,_) ← auditRises cfg params r w world.cap.line d ys snapshots values
        (gateSpan params)
      unless coreValue ≤ riseValue + 1e-8*(1+values.restricted) do
        throw "Opening a larger interval reduced service credit"
      let claims := checked[r.val]!.service.claims
      let before := claims.windows
      let left := afterRises cfg.capBlock claims.denials (inRise d riseBands)
      let removed := before.charged + before.excess + before.outside -
        (left.charged + left.excess + left.outside)
      let paid := params.weights.missed * removed.toFloat
      unless left.charged ≤ before.charged && left.excess ≤ before.excess &&
          left.outside ≤ before.outside && paid ≤ riseValue + 1e-8*(1+values.restricted) do
        throw s!"Inconsistent deadline and buffer rise charges on speaker {r.val}"
      pure ({values with riseValue,riseBill,coreValue,coreBill},
        {claims with denials := [], remaining := {left with missing := ∅}})
    else pure (values,checked[r.val]!.service.claims)
    let c := params.weights
    let pace ← if windows then do
        let frames := world.cap.line.before w.stop
        let blocks := (frames + params.lookahead - 1 + cfg.capBlock - 1) / cfg.capBlock
        let times ← requestBounds world.cap d (world.earliest cfg.sender (cfg.host r)) blocks w.stop
        requestsBySpeaker := requestsBySpeaker.push times
        let speed := 1 - params.knobs.speedBound
        let scan ← auditPace d times ys cfg.capBlock params.lookahead (prefixSlots - slots) prefixSlots speed
        let reviews := snapshots.toList.filterMap fun v =>
          if v.start == 0 then none else
          let t := world.cap.callbacks[v.start-1]!.atT
          if t < w.stop then some (s!"block{v.start-1}", d.line.before t) else none
        let cuts := [("origin",0),("window",prefixSlots-slots)] ++ reviews
        let rows ← auditBufferCuts d times ys cfg.capBlock params.lookahead prefixSlots speed
          (cuts.filter (fun x => x.2 < prefixSlots)) score.prefixMissed
        pure {scan with cuts := rows}
      else pure ({} : PaceAudit)
    unless pace.forward ≤ score.muted do
      throw s!"Forward demand exceeds silent slots on speaker {r.val}"
    let paid := max (missedDeadline + max p.barriers p.buffer.extra) (max pace.paid pace.forward)
    unless paid ≤ score.muted + score.skipped do
      throw s!"Physical demand exceeds misses on speaker {r.val}"
    let reserve := c.missed * paid.toFloat
    let bill := c.missed * (score.muted+score.skipped).toFloat
    unless reserve.isFinite && reserve ≤ bill + 1e-8*(1+bill) do
      throw s!"Buffer reserve exceeds service cost on speaker {r.val}"
    let a := { checked[r.val]! with
      service := {checked[r.val]!.service with claims}
      positions := p.positions, coveredSlots := p.coveredSlots, price }
    let count := callbackCount spans[r].1 spans[r].2 (cfg.outBlock r)
    let rejected := count - a.ready
    if windows then
      let wc := claims.windows
      let observed := wc.ready + wc.charged + wc.excess + wc.outside
      let unseen := min slots (prefixSlots - p.samples.size)
      unless wc.ready == a.service.issued && observed + unseen == slots do
        throw s!"Incomplete window partition for speaker {r.val}, observed={observed}, unseen={unseen}, slots={slots}"
    unless claims.visible ≤ claims.gross && claims.gross ≤ claims.offered && claims.mature ≤ claims.offered &&
        claims.offered ≤ slots && claims.visible ≤ a.service.issued &&
        a.service.certified ≤ a.service.issued && a.service.issued ≤ slots &&
        a.timely ≤ count && a.credit ≤ a.coveredSlots && a.coveredSlots + score.muted ≤ slots &&
        slots ≤ a.credit + rejected * cfg.outBlock r && a.empty ≤ rejected do
      throw s!"Invalid callback credit on speaker {r.val}"
    gaps := outputGaps score slots missedDeadline p.stale p.causes p.barriers values.callback reserve a
      count p (prefixSlots - p.samples.size) pace :: gaps
    if windows then
      extraBlocked := extraBlocked + p.extraBlocked
      if p.extraBlocked == 0 then
        blockedPrices := blockedPrices.add values
      else
        let both ← auditGaps params.weights d ys w score missedDeadline p.blockedRuns
          (p.causes.delivery + p.extraBlocked)
        unless both.other ≤ values.other + 1e-8 * (1+values.other) do
          throw "Clearing the transition mask raised the remaining opportunity loss"
        blockedPrices := blockedPrices.add both
      let paid := c.missed * score.muted.toFloat
      let start := d.line.before w.stop - slots
      let lateAt (i : Nat) := decide (d.line.time (start+i) ≤ d.callbacks[(start+i)/d.line.block]!.atT)
      let mass := cfg.capBlock * params.knobs.priorBlocks
      let audit ← auditCommands params.weights mass p.commands slots lateAt paid
      let eps := 1e-7*(1+paid+values.callback+audit.commandCeiling)
      unless audit.commandFloor ≤ audit.commandCeiling && audit.commandCeiling.isFinite &&
          audit.commandCeiling ≤ values.restricted + eps &&
          values.restricted ≤ audit.commandFloor + values.callback + eps do
        throw "Late callbacks changed command service by more than their own binary cost"
      commandPrices := commandPrices.accumulate audit 1
      gapPrices := gapPrices.add (← auditDeadline c ys start slots differences values)
    else gapPrices := gapPrices.add values
    -- stepAsked_proposed_playable rules out unauthorized proposals in
    -- the real model. Refuse to report the input bounds on a divergent run.
    unless p.consistent && p.unavailable == 0 && p.causes.total == p.policy do
      throw s!"Playback input checks failed on speaker {r.val}, unauthorized={p.unavailable}"
    late := late + missedDeadline
    unavailable := unavailable + p.unavailable
    -- Evaluator only. Both directions already include their complementary
    -- fractions of the propagation floor. No latent values enter stepHost.
    if let some f := world.links[cfg.sender][cfg.host r] then
      let some b := world.links[cfg.host r][cfg.sender] | throw "Missing reverse link"
      let budget := if releasedHost == some (cfg.host r) then params.knobs.maxLat else params.syncBudget
      let ceiling := baseRttCeiling budget params.knobs.maxReplyLag
      if let some offset := gatedOffset ceiling f.base b.base then
        residual := residual + p.stale
        offsets := offsets.set! r.val offset
        staticSq := staticSq + square offset * score.coveredSeconds / (w.stop - w.warm)
      else
        for y in ys do
          if y ≥ 0 then throw "Playback above the physical RTT ceiling"
        forced := forced + score.muted
    stale := stale + p.stale
    policy := policy + p.policy
    duringRise := duringRise + p.duringRise
    scores := scores.push score
  for (i,check) in checks do
    decisions := decisions.set! i (decisions[i]! ++ (← check first calls))
  let budget := if timingAudit then some (guardBudget cfg params pairs travel) else none
  let price := if timingAudit then
    let (a,b,_) := readingSplit cfg params
    some (params.weights,a,b)
  else none
  let result := scoreTrace world.cap.line world.target scores w offsets budget price
  let (spread, delay, tracking) := result.readout
  if timingAudit then
    let (s,l,t) := result.matched
    let covers (actual bound : Float) := bound.isFinite && actual ≤ bound + 1e-10 * (1+bound)
    unless covers result.costs.sync s && covers result.costs.latency l &&
        covers result.costs.tracking t && covers result.errorSq s && covers result.estimateSpreadSq s do
      throw "First-cover estimates failed to bound the timing terms"
    let (a,b,c) := result.pairParts
    let (err,cross,total) := result.requestParts
    unless covers result.requestReading result.jointReading &&
        [err,total].all (fun x => x.isFinite && 0 ≤ x) &&
        (a+err+cross-total).abs ≤ 1e-10*(1+a+err) do
      throw "Signed request errors failed to reproduce the pair spread"
    unless covers a result.estimateSpreadSq && covers b result.errorSq &&
        (a+b+c-result.costs.sync).abs ≤ 1e-10*(1+a+b) &&
        covers result.costs.sync (Readout.pairCeiling a b b) do
      throw "Relative timing and receiver estimates disagree on jointly played frames"
  unless spread.isFinite && delay.isFinite && tracking.isFinite do
    throw "Covered frame without a finite receiver delay and clock interval"
  -- All unordered pairs, including unplayed ones. The prior moment
  -- integrates this exact quantity before selection by playback.
  let envelope := (frameCosts (offsets.map some) 0 0 1).1
  let rate (n : Nat) := n.toFloat / ((w.stop-w.warm)*R.toFloat)
  let count (get : FreshCounts Nat → Nat) := rate (traces.foldl (fun n p => n + get p.causes) 0)
  let causes : FreshCounts Float :=
    ⟨count (·.fence), count (·.startup), count (·.delivery), count (·.cache),
      count (·.timing), count (·.catchup)⟩
  let audit ← if windows then auditWindows cfg params w world.cap.line first snapshots prices else pure {}
  if windows && rate demand.nominal > audit.pricedFrames + audit.outsideFrames + 1e-6 then
    throw "A late handover was omitted by the commitment bound"
  unless wait.noEdge + wait.expired + wait.capture + wait.schedule + wait.budget + wait.ready == stale do
    throw "Incomplete accounting of requests without fresh synchronization"
  let arrival ← if windows then auditArrival cfg params world w.stop scores requestsBySpeaker else pure {}
  let silenceRate := rate (gaps.map OutputGaps.slots).sum
  unless result.muted ≤ silenceRate do throw "Mute count exceeds output slots"
  let gapRates := gapPrices.scale (rate 1)
  let forecast := accrued.foldl (· + ·) 0 * rate 1
  if windows then
    let expected := params.weights.missed * forecast
    let forecastResidual := params.weights.missed * (result.muted - forecast)
    let tol := 1e-8 * (1 + gapRates.restricted + expected)
    unless 0 ≤ forecast && forecast ≤ silenceRate + tol &&
        (expected + forecastResidual - gapRates.restricted).abs ≤ tol do
      throw "The sender forecast and its residual disagree with the receiver's muted slots"
  return (⟨gaps.reverse,gapRates,blockedPrices.scale (rate 1),rate extraBlocked,
    forecast,CommandAudit.accumulate {} commandPrices (rate 1),result,silenceRate,wireSample transit audioLoss,
    world.switches,outliers,states[cfg.sender].epochId,world.maxNet,world.weight,sent,lost,
    retries, copies, scheduledCopies, skippedCopies, largestBatch,
    rate late,rate unavailable,rate stale,rate (traces.map (·.beforeSync)).toList.sum,
    rate (traces.map (·.preProbe)).toList.sum,rate forced,rate residual,staticSq / (max 1 R).toFloat,
    (scores.foldl (fun x s => x+s.probeEnergy) 0) / ((w.stop-w.warm)*R.toFloat),
    (scores.foldl (fun x s => x+s.receiverEnergy) 0) / ((w.stop-w.warm)*R.toFloat),
    (scores.foldl (fun x s => x+s.excessEnergy) 0) / ((w.stop-w.warm)*R.toFloat),
    (scores.foldl (fun x s => x+s.senderEnergy) 0) / ((w.stop-w.warm)*R.toFloat),
    (scores.foldl (fun x s => x+s.atCeiling) 0) / ((w.stop-w.warm)*R.toFloat),envelope,
    wait.rates rate,offers,rate policy,rate duringRise,causes,
    decisions,audit,⟨rate supply.grid, rate supply.early, rate supply.slack,
      rate supply.lower, rate supply.upper, rate supply.floorEarly, rate supply.floorSlack,
      rate supply.scheduled,
      ⟨rate supply.waits.blockedBlock, rate supply.waits.blockedLater, rate supply.waits.blockedBeyond,
        rate supply.waits.openBlock, rate supply.waits.openLater, rate supply.waits.openBeyond⟩⟩,
    ⟨rate demand.nominal, rate demand.unused, rate demand.excess, rate demand.credit,
      rate demand.boundary, rate demand.unpositioned, rate demand.reprice, rate demand.fringe,
      rate demand.overlap, rate demand.unfilled, rate demand.upper⟩,
    ⟨rate physical.capture, rate physical.handover, rate physical.gate, rate physical.outage,
      rate physical.storm, rate physical.mac, rate physical.drop, rate physical.transit,
      rate physical.receiver, rate physical.recoveredLoss, rate physical.recoveredOther,
      rate physical.copy, rate physical.decode, rate physical.lostOnWire, rate physical.repairedOnWire,
      rate physical.overrun, rate physical.overrunSaved, rate physical.residualLate,
      physical.overrunRisk / ((w.stop-w.warm)*R.toFloat),
      physical.risk / ((w.stop-w.warm)*R.toFloat), physical.disruption / ((w.stop-w.warm)*R.toFloat),
      physical.overlap / ((w.stop-w.warm)*R.toFloat),
      rate physical.priorRepair, rate physical.attempts, physical.copyMass / ((w.stop-w.warm)*R.toFloat),
      physical.rankMass / ((w.stop-w.warm)*R.toFloat),
      physical.initialMiss / ((w.stop-w.warm)*R.toFloat), physical.laterCopy / ((w.stop-w.warm)*R.toFloat),
      physical.handoverCopy / ((w.stop-w.warm)*R.toFloat), physical.scheduledCopy / ((w.stop-w.warm)*R.toFloat),
      physical.requestedCopy / ((w.stop-w.warm)*R.toFloat),
      physical.laterParity / ((w.stop-w.warm)*R.toFloat), physical.laterRank / ((w.stop-w.warm)*R.toFloat), rate physical.outside,
      rate physical.impossible, rate physical.openLoss, rate physical.openDelay,
      physical.protectionCounts.map (·.scale (rate cfg.capBlock)),
      physical.groups.map (·.scale (rate cfg.capBlock)), physical.rank.scale (rate cfg.capBlock)⟩,
    arrival,0,[],accounts.reverse,visit,receipt first calls,none,[],
    commandSeconds / ((w.stop-w.warm)*(max 1 R).toFloat),0,[]⟩,outputs)

/-- Check all observed outputs, including silence, on one device timeline. -/
def samePlayback (xs ys : FloatArray) (n : Nat) : Bool := Id.run do
  if xs.size < n || ys.size < n then return false
  for k in [:n] do
    if xs[k]! != ys[k]! then return false
  return true

/-- Preserve all binary significand bits when passing a computed scale to
the JSON decoder. The default Float serializer rounds to six decimals. -/
private def positiveNumber (x : Float) : Lean.Json :=
  let (fraction, exponent) := x.frExp
  let bits := (fraction * 2 ^ 53).toUInt64.toNat
  let places := 53 - exponent
  if places < 0 then .num ⟨bits * 2 ^ (-places).toNat, 0⟩
  else .num ⟨bits * 5 ^ places.toNat, places.toNat⟩

def fmtF (x : Float) (dec : Nat := 3) : String :=
  if x.isNaN then "NaN"
  else if x.isInf then "Inf"
  else
    let neg := x < 0.0
    let ax := Float.abs x
    let mult := (Nat.pow 10 dec).toFloat
    -- A wide population can put a finite fourth moment or cost outside
    -- the fixed-point range. Converting to UInt64 would silently cap it.
    let rounded := ax * mult + 0.5
    let sign := if neg then "-" else ""
    if rounded ≥ UInt64.size.toFloat then sign ++ (positiveNumber ax).compress
    else
      let scaled := rounded.toUInt64.toNat
      let p := Nat.pow 10 dec
      let ip := scaled / p
      let fp := scaled % p
      let fpStr := toString fp
      let pad := String.ofList (List.replicate (dec - fpStr.length) '0')
      sign ++ toString ip ++ (if dec > 0 then "." ++ pad ++ fpStr else "")


private def floats (xs : List Float) := xs.foldl FloatArray.push FloatArray.empty

private def checkArrivalMisses (check : Bool → String → IO Unit) : IO Unit := do
  let arrivals : Device := ⟨⟨1,floats [1,2,3]⟩,#[⟨0.5,0,false,false⟩,⟨1.5,0,false,false⟩]⟩
  check (firstPossible arrivals 0.5 3 == 1 && firstPossible arrivals 0.6 3 == 2 &&
    firstPossible arrivals 1.6 3 == 3 && arrivals.line.before 2 == 1)
    "an arrival after the request must wait for another block"
  let stalled := {arrivals with callbacks := #[⟨1,0,false,false⟩,⟨2.5,0,false,false⟩]}
  check (forcedOutputs arrivals 2 1 == (0,0,0) && forcedOutputs stalled 1 0 == (1,0,0) &&
    forcedOutputs stalled 2 2 == (2,1,1) && forcedOutputs arrivals 2 2 == (1,1,0))
    "callback equality forces a miss, first-use equality allows playback, overlap counts once"
  let gaps : Device := ⟨⟨2,floats [0,2,4,6]⟩,#[⟨0,0,false,false⟩,⟨2,0,false,false⟩,⟨5,0,false,false⟩]⟩
  check (forcedOutputs gaps 6 1 == (4,1,1) && forcedOutputs gaps 5 3 == (4,3,2) &&
    forcedPrice (5 : Float) 2 4 3 == 18 && forcedPrice (5 : Float) 2 4 0 == 12)
    "separate runs cannot share the restart credit, only pre-source mutes refund the advance price"
  let openLine := {gaps with callbacks := #[⟨-1,0,false,false⟩,⟨1,0,false,false⟩,⟨3,0,false,false⟩]}
  let suffix := {gaps with callbacks := #[⟨-1,0,false,false⟩,⟨1,0,false,false⟩,⟨5,0,false,false⟩]}
  let (_,low) := arrivalMisses openLine 6 6 2 2 1 0 (#[0,1,3].map openLine.line.before)
  let (_,high) := arrivalMisses openLine 6 6 2 2 1 0 (#[0,6,6].map openLine.line.before)
  let (forced,extra) := arrivalMisses suffix 6 6 2 2 1 0 (#[0,4,6].map suffix.line.before)
  check (low == 0 && high == 3 && forced.count == 2 && forced.adjacent == 1 && extra == 2)
    "one frame cannot feed six outputs, and later callback failures cannot pay an earlier deficit"
  let (closed,already) := arrivalMisses gaps 6 6 2 2 1 1 (#[1,4,5,6].map gaps.line.before)
  check (closed.count == 4 && closed.adjacent == 1 && already == 0 &&
    shortageCount (1 : Float) 3 4 0 == 1 && shortageCount (0.5 : Float) 3 4 0 == 0)
    "the first usable instant is excluded, binding speed is strict and forced misses are counted once"

  -- A play at 3 followed by four slots before frame 5 can arrive
  -- requires strictly more than (3 + 4 - 5)/2 = 1 misses.
  let anchor := (PaceScan.mk 0 (0 : Float)).step 1 0 false (some 5) (some 3)
  let overlap := anchor.step 1 4 true (some 5) none
  let again := overlap.step 1 5 false none (some 8)
  check (overlap.paid == 2 && (overlap.step 1 5 false (some 5) none).paid == 2 &&
      (again.step 1 7 false (some 10) none).paid == 3 &&
      (again.step 1 7 true none none).paid == 3 &&
      (anchor.step 0.25 4 false (some 5) none).paid == 0)
    "a later played position can commit prior credit, overlapping shortages and late slots cannot"
  let sound := floats [0,1,2,-1,-1,4]
  let stalledPace ← IO.ofExcept (auditPace openLine (floats [0,1,5]) sound 2 2 0 6 1)
  let earlier ← IO.ofExcept (auditPace openLine (floats [0,1,3]) sound 2 2 0 6 1)
  let reset ← IO.ofExcept (auditPace openLine (floats [0,1,5]) sound 2 2 3 6 1)
  -- At slots 3 and 4 the boundary at 3 excludes both plays from position 2.
  -- A replay at slot 3 can stay behind that boundary without any silence.
  let replay ← IO.ofExcept (auditPace openLine (floats [0,1,5]) (floats [0,1,2,0,1,4]) 2 2 0 6 1)
  let still ← IO.ofExcept (auditPace openLine (floats [0,1,5]) sound 2 2 0 6 0)
  check (stalledPace.forward == 2 && earlier.forward == 0 && reset.forward == 0 &&
      replay.forward == 0 && replay.paid == 1 && still.forward == 0)
    "forward credit counts only silence and discards demand across a backward step"
  check (stalledPace.paid == 1 && stalledPace.peak == 1 && earlier.paid == 0 && reset.paid == 0 &&
      (auditPace openLine (floats [0,1,5]) (floats [0,1,2,3,4,5]) 2 2 0 6 1).toOption.isNone)
    "deadlines include only earlier slots and reject a trace using an unreachable position"
  let cuts := [("play",3),("gap",4)]
  let bills ← IO.ofExcept (auditBufferCuts openLine (floats [0,1,5]) sound 2 2 6 1 cuts 2)
  let available ← IO.ofExcept (auditBufferCuts openLine (floats [0,1,3]) sound 2 2 6 1 cuts 2)
  -- From position 2, both of the next two slots precede frame 3.
  -- One mute followed by a fractional restart below frame 3 suffices.
  check (bills.map (·.shortage) == [1,0] && available.all (·.shortage == 0) &&
      (auditBufferCuts openLine (floats [0,1,5]) (floats [0,1,2,3,4,5]) 2 2 6 1 cuts 0).toOption.isNone)
    "committed positions require future misses and reject a zero-cost infeasible continuation"
  -- A half-frame rewind pays one repeat and releases another half
  -- frame of demand. It fits two plays below 3 where the live receiver
  -- has to mute twice. Releasing the same boundary early removes both.
  let rewind ← IO.ofExcept (auditBufferCuts openLine (floats [0,1,5])
    (floats [0,1,2,1.5,2.5,4]) 2 2 6 1 cuts 1)
  check (bills.map (·.advancePrice) == [2,1] && bills.all (·.reliefFrames == 0) &&
      available.all (·.advancePrice == 0) && rewind.map (·.advancePrice) == [1,0] &&
      rewind.map (·.reliefFrames) == [0.5,0])
    "an advance through a gap cannot borrow the step a different receiver saves by replaying"
  let held := (BufferLimit.mk 0 (some (3 : Float))).prependAdvance 1 true (some 2) 0
  check (held.priceBy 1 2 == 1 && held.priceBy 1 3 == 2)
    "a forced slot neither advances the position nor waives a step on resumption"
  let tail := (BufferLimit.mk 0 (none : Option Float)).prepend 1 true true (some 3)
  let pair := tail.prepend 1 true false none
  check (pair.price 1 3 == 2 && pair.price 1 4 == 3 && pair.price 1 6 == 4)
    "a forced run waives one restart step and equality at a closed boundary costs a miss"

private def testProbePrice (cfg : AlgConfig (Fin 3) 2 Float) (p : DerivedParams Float)
    (check : Bool → String → IO Unit) (close : Float → Float → Bool)
    (old : List (Fin 2 × Float)) (full : Fin 2 → Float) : IO Float := do
  -- Fourteen cells of length one starting at zero. The last has a
  -- longer round trip, with a faster observation in the previous cell.
  let probe := { p with
    knobs := { p.knobs with syncWin := 8 }, fenceAge := 2, syncSlopeCap := 0.25, syncBudget := 6 }
  let reduced := ProbeBand.tighten (0.002 : Float) 0.005 (some (1,2))
  let slow := Float.exp (-maxClockLogRateK)
  check (reduced.any fun x => close x.1 (1+slow*0.002) && close x.2 (2-slow*0.005) &&
      !close x.1 (1+slow*0.005) && (ProbeBand.tighten (0.002 : Float) 0.005 none).isNone)
    "the sender reply raises the lower edge and the receiver ping lowers the upper edge"
  let replies := (List.range 13).map fun j => (j.toFloat, 1.0)
  let last := (13.0, 3.0)
  check (ProbeGrid.cells probe == 10 && ProbeGrid.step probe == 1 &&
    close (ProbeGrid.allowance probe 14 (last :: replies)) 2 &&
    close (ProbeGrid.allowance probe 14 ((13.5,1) :: last :: replies)) 1 &&
    close (ProbeGrid.allowance probe 14 ((14,1) :: (12.75,1) :: replies)) 6 &&
    close (ProbeGrid.allowance probe 14 (last :: replies.drop 5)) 6 &&
    close (ProbeGrid.allowance probe 14 ((13,20) :: replies)) 6 &&
    ProbeGrid.radius {cfg with host := fun _ => cfg.sender} probe 0 6 == 0)
    "a late or absent pong leaves the cell uncovered and the slope uses the entire fence"
  let stretch := Float.exp maxClockLogRateK
  let history := ProbeGrid.playbackMoment (1:Float) 2 0.25 0.25
  let fixed := ProbeGrid.playbackMoment (1:Float) 2 0 0
  check (close history (1 + stretch*stretch) && fixed == 1 && !close history fixed &&
      !close history (ProbeGrid.playbackMoment (1:Float) 2 0.25 0) &&
      !close history (ProbeGrid.playbackMoment (1:Float) 2 0 0.25) &&
      ProbeGrid.latest cfg probe 1 0 > ProbeGrid.latest cfg probe 0 0 &&
      ProbeGrid.latest cfg probe 0 probe.knobs.syncWin > probe.knobs.syncWin)
    "a shifted clock history must cover late playback and pay for both routes and delays"
  let admission := {probe with knobs := {probe.knobs with maxReplyLag := 1, maxLat := 2, rttFloor := 1}}
  let source := {cfg with rate := cfg.capBlock.toFloat}
  let proof := ProbeGrid.allowance admission 14 (last :: replies)
  check (ProbeGrid.admits source admission 1 proof &&
      !ProbeGrid.admits source admission 0 proof &&
      !ProbeGrid.admits source admission 1 (ProbeGrid.allowance admission 14 replies) &&
      !ProbeGrid.admits source {admission with fenceAge := 1} 1 proof &&
      !ProbeGrid.admits source {admission with knobs := {admission.knobs with rttFloor := 12}} 1 proof)
    "clock coverage needs a committed schedule, every probe cell, sufficient lifetime and an affordable RTT floor"
  -- In a window of eight seconds a single pong can be two seconds
  -- old. The available observation interval is limited by both
  -- the header fence and a four-second half-window.
  let window (life : Float) := ProbeGrid.probeWindow {probe with fenceAge := life}
  check (ProbeGrid.maxPongAge probe == 2 && window 1 == 2 && window 3 == 3 &&
      window 5 == 4 && ProbeGrid.step {probe with fenceAge := 3} == 1.5 &&
      ProbeGrid.span {probe with fenceAge := 3} == 11)
    "distinguish the per-pong age check from the interval supporting the stored estimate"
  let fenced := {probe with fenceAge := 3}
  check (ProbeGrid.playbackWindow fenced 1 == 3 && ProbeGrid.playbackWindow fenced 3.5 == 3.5 &&
      ProbeGrid.playbackWindow fenced 5 == 4 && window 3 == 3 &&
      close (ProbeGrid.advance source fenced 0 5 - ProbeGrid.advance source fenced 0 3) 1)
    "using the full active half moves the playback anchor earlier and preserves the header fence"
  let clock := {admission with knobs := {admission.knobs with rttFloor := 0}}
  let put (ps : PeerSyncState Float) (t delay : Float) :=
    updatePeerSync clock.knobs clock.syncSlopeCap t (t-delay) (t-delay/2) (t-delay/2) t ps
  let first := (put .empty 0.25 0.25).1
  let older := (put first 5.5 1.25).1
  let fresh := put older 15.5 0.25
  let later := put fresh.1 18 1.5
  let valid (e : AlgEdgeEst Float) (t : Float) :=
    let st : AlgState (Fin 3) 2 Float := { AlgState.init 0 with levels := [(0,0)], edges := [(1,e)] }
    (syncInfoFor clock st 1 t).ready
  check (fresh.2.any (fun e => e.minRtt == 0.25 && valid e 17.5 && !valid e 17.75) &&
      later.2.any (fun e => e.minRtt == 0.25) && later.1.cur.winStart == 15.5 &&
      (put older 15.5 2.25).2.isNone && (put older 15.5 2).2.isSome)
    "even after a gap a timely pong lowers the published RTT immediately without extending the age fence"
  let crossed := updatePeerSync clock.knobs 0 5.25 4 5 5 5.25
    (updatePeerSync clock.knobs 0 1.25 0 0.125 0.125 1.25 .empty).1
  check (crossed.2.any (fun e => e.minRtt == 1.25 && close e.off (-0.0625)) &&
      crossed.1.prev1.minB == 1.125 && crossed.1.cur.minF == 1 &&
      (put crossed.1 9.5 1.5).2.any (fun e => e.minRtt == 1.25))
    "combine forward and reverse minima across a rotation without recycling them into the next half"
  -- The same half-second reply can appear to outrun the sender.
  -- Keep the directional readings intact and floor the published RTT.
  let observe (stamp : Float) := updatePeerSync admission.knobs admission.syncSlopeCap
    stamp 0 0.00005 0.50005 stamp PeerSyncState.empty
  let signed := observe 0.4999
  check (signed.1.cur.minRtt < 0 && close signed.1.cur.minRtt (-0.0001) &&
      signed.2.any (fun e => e.minRtt == admission.knobs.rttFloor && close e.off 0.0001) &&
      (observe 0.499).2.isNone && (observe 0.501).2.isSome &&
      (updatePeerSync admission.knobs admission.syncSlopeCap
        0.4999 0 0.50005 0.00005 0.4999 PeerSyncState.empty).2.isNone)
    "accept clock drift within its physical range and reject impossible or reversed replies"
  let wait := {probe with tick := 0.25}
  let fast := Float.exp maxClockLogRateK
  let rtt := ProbeGrid.roundTrip wait 1
  check (close (ProbeGrid.replyLag wait 1) (fast + 0.25) &&
      close rtt (fast * (1 + fast * 0.25) - 0.25) &&
      close (ProbeGrid.exchangePrice wait 1) (rtt/2 + 0.5) &&
      !close rtt (fast * (1 + fast * 0.25)) &&
      ProbeGrid.premium {cfg with host := fun _ => cfg.sender} wait 0 1 == 0 &&
      ProbeGrid.premium cfg wait 0 12 == 0)
    "subtract the peer's timer wait, keep its clock error and cap the incremental price"
  let steps := [1,2,3,12]
  let priced := ProbeGrid.charges cfg wait 0
  let short := ProbeGrid.energy cfg wait 0 (ProbeGrid.exchangePrice wait 1)
  let middle := ProbeGrid.energy cfg wait 0 (ProbeGrid.exchangePrice wait 2)
  let cap := ProbeGrid.energy cfg wait 0 wait.syncBudget
  check (close (ProbeGrid.initialEnergy cfg wait 0 steps) short &&
      close (priced (fun _ => 1) steps) (cap-short) &&
      close (priced (fun d => if d < 2 then 1 else 0) steps) (middle-short) &&
      close (priced (fun _ => 1) [1]) (ProbeGrid.premium cfg wait 0 1) &&
      close (priced (fun _ => 1) [1,2,2,3]) (cap-short) &&
      ProbeGrid.increment cfg wait 0 2 [1] == 0 &&
      ProbeGrid.increment cfg wait 0 12 [] == 0 && middle < cap &&
      !close (middle-short) (cap-short))
    "missing only the first budget pays the next radius, exhausting the list pays the cap"
  let first := ProbeGrid.playbackLayer (ProbeGrid.increment cfg wait 0 1 [2]) 2 1 0.25 0
  let last := ProbeGrid.playbackLayer (ProbeGrid.increment cfg wait 0 2 []) 2 1 0 0.125
  let expected := (cap-short)/4 + fast*fast*((middle-short)/4 + (cap-middle)/8)
  check (close (first+last) expected && !close first expected &&
      !close (ProbeGrid.playbackLayer (cap-short) 2 1 0.25 0) expected &&
      !close (first + ProbeGrid.playbackLayer (cap-middle) 2 1 0 0.25) expected)
    "each clock increment pays its own failure risk and the timestamp error is charged only once"
  let net := ProbeGrid.tailSaving (2:Float) 0.25 0.5 0.75
  let final := ProbeGrid.finalLayer (4:Float) 2 1 0.75 0.125 0.5 (2-net)
  check (close net 0.5 && ProbeGrid.tailSaving (2:Float) 0.25 0.5 0.125 == 0 &&
      close final (1 + fast*fast*1.5 + 1.5) &&
      !close final (1 + fast*fast*1.5 + 2 - 0.75) &&
      !close final (1 + fast*fast*3))
    "only credit propagation outside the probe cutoff and never rescale static paths by the capture shift"
  let pi := Float.acos (-1)
  let slope := (fast + 1/7) / 2
  let intercept := ProbeGrid.gridIntercept cfg wait 0 6
  let fallback := Float.sqrt cap - slope
  let wide := max (max (Float.sqrt short) (Float.sqrt middle - slope))
    (max (Float.sqrt cap - 2*slope) (Float.sqrt cap - 12*slope))
  check (close (intercept []) (Float.sqrt cap) &&
      close (intercept [1]) fallback && Float.sqrt short + slope < Float.sqrt cap &&
      close (intercept [1,2,12]) wide && close (intercept [1,2,2,12]) wide &&
      close (intercept [2,1]) (max (Float.sqrt middle) fallback) &&
      ProbeGrid.directionalEnergy {cfg with host := fun _ => cfg.sender} wait 0 pi 6 steps == 0)
    "the grid must cover the cap beyond its last deadline, including after repeated or decreasing cutoffs"
  -- Two equally likely round trips, 1 and 3. At either length the
  -- deviation of the split is 0 or 1/4 with equal probabilities.
  let expected := ((2 + 1/4 : Float)^2 + (2 + 1/2 : Float)^2 +
    (2 + 3/4 : Float)^2 + (2 + 3/2 : Float)^2) / 4
  let price q := ProbeGrid.directionalMoment (2 : Float) (1/4) q 2 5 (5/32)
  check (close (price (1/8)) expected && price 0 < expected &&
      close (ProbeGrid.directionalMoment (2 : Float) 0 0 0 0 0) 4)
    "only a valid conditional split mean covers both mixed terms in the clock square"
  -- Adding a constant guard shifts the intercept in every outcome.
  -- A further excess in the squared width also enlarges the mixed term.
  let guarded := ((3 + 1/4 : Float)^2 + (3 + 1/2 : Float)^2 +
    (3 + 3/4 : Float)^2 + (3 + 3/2 : Float)^2) / 4
  let shifted := ProbeGrid.directionalMoment (3 : Float) (1/4) (1/8) 2 5 (5/32)
  let extra := (3 : Float)^2 - 2^2
  let localCfg := {cfg with host := fun _ => cfg.sender}
  check (close shifted guarded && shifted < (1 + Float.sqrt expected)^2 &&
      4^2 ≤ (3 : Float)^2 + ProbeGrid.guardFactor 1 2 * extra && 3^2 + extra < 4^2 &&
      close (ProbeGrid.guardedMoment localCfg wait pi 6 (fun _ => []) 0)
        ((syncRadius localCfg wait)^2))
    "the guard uses the mean path and must also cover the cross term on probe failures"
  let v := 4 * population.nicShare * population.nic.median
  let (meanNic,sqNic) := admittedNicMoments pi 1
  let risk := ProbeGrid.interfaceRisk pi 1 v
  let reserve : Float := ProbeGrid.interfaceRoom 11 5 2
  let jitter : Float := ProbeGrid.packetExtra 3 0 2 5
  let retry : Float := ProbeGrid.packetExtra 3 1 2 5
  check (close (risk 1) (min 1 (meanNic / v)) &&
      close (risk 2) (min 1 (sqNic / v^2)) && !close (risk 1) (meanNic / (2*v)) &&
      reserve == 2 && reserve + 5 + 2 + 2 ≤ 11 && reserve + 5 + 2 + 2 + 1 > 11 &&
      jitter == 6 && retry == 6 + macRetryBackoffK (1 : Float) 0 * 15 && jitter < retry &&
      [0,0.25,0.5,1].all (fun prob =>
        [ProbeGrid.macCut (.retry (3 : Float)),0.5,1].all fun u =>
          6 + macRetryBackoffK prob u * 15 ≤ ProbeGrid.packetExtra 3 prob 2 5))
    "reserve both interfaces, and include the retry even when the private draws are bounded"
  let known := ProbeGrid.knownEnergy cfg wait 0 pi 6 [2]
  let saved := ProbeGrid.propagationSaving cfg wait 0 pi 6 [2]
  let excluded := ProbeGrid.excludedSaving cfg wait 0 pi 6
  let threshold := baseRttCeiling wait.syncBudget wait.knobs.maxReplyLag
  let squareCredit := (ProbeGrid.radius cfg wait 0 0)^2 +
    (2 * wait.syncBudget)^2 * min 0.25 (splitMomentCap population.splitCap)
  check (close (ProbeGrid.exclusionThreshold wait) threshold && 0 < excluded &&
      close excluded (squareCredit * longRttMass pi threshold 6) &&
      ProbeGrid.excludedSaving {cfg with host := fun _ => cfg.sender} wait 0 pi 6 == 0)
    "a remote above the physical gate pays no additional clock error and a local earns no deduction"
  let layers := ProbeGrid.squareLayers pi 3 6 0
  check (close (layers [1,2]) (longRttMass pi 1 6 + 3 * longRttMass pi 2 6 +
      5 * longRttMass pi 3 6) && close (layers [1,2]) (layers [1,1,2,1,4]) &&
      0 < saved && ProbeGrid.propagationSaving {cfg with host := fun _ => cfg.sender}
        wait 0 pi 6 [2] == 0)
    "count disjoint RTT layers through the cap, with no refund on a local clock"
  check (close (known + saved + excluded)
      (middle + (cap-middle) * Transit.routeTail pi 2 6))
    "a single deadline pays the propagation tail with both clock credits"
  let test := {wait with tick := 1/16}
  let limit := Float.log 1024
  let band := ProbeGrid.pathBand pi 0.001 0.01 6
  check (ProbeGrid.pathBand pi 0.001 0.001 6 == 0 && ProbeGrid.pathBand pi 0.01 0.001 6 == 0 &&
      0 < band && band < Transit.routeTail pi 0.001 6 &&
      close (band + longRttMass pi 0.01 6) (Transit.routeTail pi 0.001 6) &&
      ProbeGrid.admissionShare {cfg with host := fun _ => cfg.sender} test 0 pi 0.001 0.01 (.retry 0) 6 == 0)
    "do not pay for base propagation twice or price a probe on the local host"
  let mass := ProbeGrid.noiseRisk cfg test 0 test.tick (.ordinary limit)
  let exhausted := (List.range (population.retryLimit + 1)).foldl (fun p _ =>
    p * population.failureCap) (1 : Float)
  let budget := ProbeGrid.MarkBudget.retry limit
  let u : Float := ProbeGrid.noRetryFloor none
  -- Five possible starts, grouped in pairs, leave three common
  -- intervals of length three. A hit at slot 3 affects two of them.
  let q : Float := 1/4
  let price := ProbeGrid.overlapRisk 8 4 q 1 0 1
  check (ProbeGrid.startGroups 8 4 1 == 3 &&
      ProbeGrid.crowdedGroups 3 3 1 1 1 == 2 &&
      close price (q^3 + 2*q^2) && q^2 + 2*q^3 < price &&
      ProbeGrid.overlapRisk 8 4 q 4 0 1 == 1 &&
      ProbeGrid.overlapRisk 8 4 q 0 3 1 == 1 &&
      ProbeGrid.overlapRisk 8 4 q 0 0 4 == 1)
    "include the last partial group and both common intervals containing a shared hit"
  -- Two adjacent windows of four slots. With a common blocked
  -- slot the union has probability 2 q³ - q⁴ under independent marks.
  -- Counting just one window or discounting both underpays it.
  let scan := ProbeGrid.scanRisk 5 4 q 1
  check (close scan (2*q^3 - q^4) && q^3 < scan && 2*(1-q)*q^3 < scan &&
      close (ProbeGrid.scanRisk 4 4 q 1) (q^3) &&
      close (ProbeGrid.scanRisk 5 4 q 0) (2*q^4 - q^5) &&
      ProbeGrid.scanRisk 5 4 q 4 == 1 && ProbeGrid.scanRisk 5 4 (0 : Float) 1 == 0 &&
      ProbeGrid.scanRisk 5 4 (1 : Float) 1 == 1)
    "sliding probe windows must include the final window and keep a shared queue hit"
  -- If the uniform reaches p², a second retry is impossible.
  -- Just below the boundary it is possible. Exercise the packet
  -- calculation as well as the analytic cutoff.
  let limited : ProbeGrid.RetryScreen Float := .limited 1 none
  let allTries : ProbeGrid.RetryScreen Float := .limited population.retryLimit none
  let z := -Float.log (u*u/2)
  check ((ProbeGrid.RetryScreen.limited 0 none : ProbeGrid.RetryScreen Float).floor == some u &&
      allTries.floor == some exhausted && allTries.backoff limit == macRetryBackoffK u (ProbeGrid.macCut budget) &&
      (population.retryLimit < 2 || (limited.floor == some (u*u) &&
        limited.backoff z == 1 && macRetryBackoffK u (u*u/2) > limited.backoff z &&
        close (ProbeGrid.packetExtra z u 2 5 limited.floor) ((2+5)*z))))
    "limiting probes to one retry must price exactly the first backoff at the boundary"
  let routes : Transit.Gates Float := ⟨3,[(1,2),(2,5)]⟩
  check ((routes.clip 4).longest == 4 && (routes.clip 1).longest == 1 &&
      (routes.clip 6).longest == routes.longest && ProbeGrid.pathBand pi 4 (routes.clip 4).longest 6 == 0 &&
      routes.longest > 4)
    "the shared cutoff must clip every directional price including the fallback"
  let screened := ProbeGrid.MarkBudget.screen limit (some u)
  check (u == population.failureCap && close (ProbeGrid.noRetryFloor (some (0 : Float))) (u/2) &&
      ProbeGrid.failureRisk pi 1 0 none == 0 && ProbeGrid.macCut screened ≥ u &&
      ProbeGrid.trialRisk budget ≤ ProbeGrid.trialRisk screened &&
      macRetryBackoffK u u == 0 &&
      (population.retryLimit == 0 || u == 0 || macRetryBackoffK u (u/2) > 0))
    "the MAC cutoff excludes a retry even at equality, lowering it permits backoff"
  let drop := population.drop
  let switchLaw := population.linkSwitchRate
  let oneChange := 1 / (switchLaw.median * Float.exp (switchLaw.logSd^2 / 2))
  let pairRisk := 4 * Float.exp (drop.intercept + 1 + drop.sd^2 / 2) *
    admittedNetExpUpper pi drop.slope 0.01
  check (0 < pairRisk && 2*pairRisk < 1 &&
      close (ProbeGrid.dropWindowRisk pi 0.01 0 0 1) pairRisk &&
      close (ProbeGrid.dropWindowRisk pi 0.01 oneChange 0 1) (2*pairRisk) &&
      ProbeGrid.dropWindowRisk pi 0 oneChange 0 1 == 0 &&
      ProbeGrid.dropShare {cfg with host := fun _ => cfg.sender} test 0 pi 0.01 0.01 0 1 == 0)
    "count initial and redrawn drop logits in both directions only on admitted remote routes"
  -- For two independent network terms and unit loadings, the logit
  -- variance is 3, the log RTT variance is 4 and the covariance is ±2.
  let projected (slope : Float) :=
    let _p : WorldPrior Float := {population with
      sharedNetwork := 1, privateNetwork := 1, routeRtt := 1
      rtt := ⟨1,1,1⟩, drop := ⟨-7,slope,1⟩}
    (ProbeGrid.dropDirection (-6) 0, ProbeGrid.dropNormalRisk pi 1 0 0,
      ProbeGrid.dropNormalRisk pi (Float.exp 1) 0 0, ProbeGrid.dropNormalRisk pi 1 oneChange 0)
  let (γ,admitted,shifted,extended) := projected 1
  let (other,opposite,_,_) := projected (-1)
  let a : Float := 9/22
  check (close γ 0.5 && other == 0 && admitted < opposite &&
      close admitted (4 * normalCdfUpper pi (-6 / Float.sqrt 2)) &&
      close opposite (4 * normalCdfUpper pi (-6 / Float.sqrt 3)) &&
      close shifted (4 * normalCdfUpper pi ((-6+a) / Float.sqrt (3 - 4*a + 4*a^2))) &&
      close extended (2*admitted) && ProbeGrid.dropNormalRisk pi 0 oneChange 0 == 0 &&
      ProbeGrid.dropDirection (0 : Float) 0 == 0)
    "retain the sign of the shared network response, the RTT gate and every redrawn drop mark"
  check (close (ProbeGrid.macCut budget) (max (1/1024) exhausted) &&
      close (ProbeGrid.markTail budget) (1 - (1 - max (1/1024) exhausted) * (1-1/1024)^3) &&
      ProbeGrid.markTail budget < max (1/1024) exhausted + 3/1024 &&
      ProbeGrid.markTail (.retry 0 : ProbeGrid.MarkBudget Float) == 1 &&
      ProbeGrid.macCut ⟨limit, 2, 0, 0⟩ == 1 && ProbeGrid.macCut ⟨limit, -1, 0, 0⟩ < 1 &&
      ProbeGrid.markTail ⟨limit, 1/2, 0, 0⟩ > ProbeGrid.markTail (.ordinary limit))
    "charge one original transmission and all retries without weakening the other mark thresholds"
  let steps := (ProbeGrid.historyShift cfg test).toFloat
  let history := fast * (ProbeGrid.span test + test.knobs.syncWin)
  let legWork := ProbeGrid.historyDuration cfg test * ProbeGrid.outageLoad
  let pay (gap : Float) := ProbeGrid.sustainedShare cfg test 0 gap ProbeGrid.outageLoad
  check ((steps-1)/(cfg.rate*fast) ≤ history && history < steps/(cfg.rate*fast) &&
      close (ProbeGrid.historyDuration cfg test) (steps*fast/cfg.rate) &&
      0 < legWork && pay 0 == 1 && pay legWork == 1 && close (pay (8*legWork)) (1/4) &&
      ProbeGrid.sustainedShare {cfg with host := fun _ => cfg.sender} test 0 0 ProbeGrid.outageLoad == 0)
    "cover the full capture history, count both outage queues and cap the share at one"
  let period := ProbeGrid.obstructionSpan test 0 2
  -- Six consecutive slots can be hit in pairs by three short bursts
  -- straddling slot boundaries. Only two new increases are necessary
  -- after the first hit, so counting each just once would fail.
  let needed := ProbeGrid.residualCount 5 1
  check (0 < period && ProbeGrid.serviceSpan test 0 5 0 0 == 0 &&
      close (ProbeGrid.serviceSpan test 0 5 0 1) period &&
      close (ProbeGrid.serviceSpan test 0 5 8 12) (7*period) &&
      ProbeGrid.residualCount 5 8 == 0 && needed == 4 &&
      2 < needed && needed ≤ 2*2 &&
      close (pay (ProbeGrid.serviceSpan test 0 5 0 2))
        (min 1 (legWork/period)))
    "a short outage can hit both sides of a slot boundary and service is paid in true time"
  let pad := fast * ProbeGrid.probeWindow test
  let windows := ProbeGrid.riseWindows test pad
  check (0 < pad && (windows-1).toFloat * pad ≤ history && history < windows.toFloat * pad &&
      close (ProbeGrid.riseDuration cfg test pad) (2*pad + fast/cfg.rate) &&
      ProbeGrid.otherCount 5 1 1 == 4 && ProbeGrid.otherCount 5 1 2 == 2 &&
      ProbeGrid.otherCount 5 1 3 == 0 && ProbeGrid.otherCount 5 1 4 == 0)
    "cover all burst starts, including the last sample, and count only increases after the first level"
  let gate := population.rtt.median
  -- At zero network slope and at the RTT median the adverse
  -- threshold is a sum of two independent standard normals. Changing
  -- the period spread must change the result even with no switches.
  let beacon (spread : Float) (b : Float) :=
    let _p : WorldPrior Float := {population with
      beaconLoad := {intercept := -3 * Float.sqrt 2, slope := 0, sd := 1},
      beaconPeriod := {median := 1, logSd := spread}, beaconCap := 1}
    ProbeGrid.beaconRisk pi b 0 1
  check (close (beacon 1 gate) (4 * normalCdfUpper pi (-3)) && beacon 0 gate < beacon 1 gate &&
      beacon 1 0 == 0 && ProbeGrid.afterBeacons (13 : Float) 3 1 2 == 4)
    "include the persistent log-period, each endpoint and direction, and reserve two waits"
  let pass := ProbeGrid.routePass pi gate 6
  let base := ProbeGrid.energy cfg test 0 0
  let slowRate := cfg.rate / fast
  let cap := test.weights.missed * slowRate / (1 + test.knobs.speedBound)
  let price := 2 * cap / base
  let funded := ProbeGrid.pathFunding cfg test 0 price
  let gross := price * ProbeGrid.pathMoment cfg test 0 pi 6
  let bill := ProbeGrid.pathBill cfg test 0 pi price gate 6
  check (0 < base && 0 < cap && close funded cap && funded < price*base &&
      close (ProbeGrid.pathFunding cfg test 0 (price/4)) (price/4*base) &&
      close (bill + cap*longRttMass pi gate 6) gross && 0 ≤ bill && bill < gross &&
      ProbeGrid.pathFunding cfg test 0 0 == 0)
    "a fully priced path cannot spend more than the slow-clock credit of a first crossing"
  let (os,starts) : Float × Float := hostPauseMoments
  let whole := ProbeGrid.slotExposure cfg test pad os starts
  let ping := ProbeGrid.exposureAt cfg test.tick os starts
  let last := ProbeGrid.attemptSpan test pad - pad / fast
  let reply := ProbeGrid.exposureAt cfg last os starts
  let split := ProbeGrid.senderHostExposure cfg test pad os starts
  check (0 < last && close split (ping+reply) && split < whole &&
      close (ProbeGrid.hostPairExposure cfg test pad os starts) ((split+whole)/2) &&
      !close split (ping + ProbeGrid.exposureAt cfg (ProbeGrid.attemptSpan test pad - pad) os starts) &&
      close (ProbeGrid.senderHostExposure cfg test 0 os starts)
        (ProbeGrid.slotExposure cfg test 0 os starts))
    "a slow clock widens the reply window, while adjacent windows share the backlog charge"
  let (ch,rf) : Float × Float := ProbeGrid.channelMoments
  let hosts := ProbeGrid.routeHostMoments pi gate 6
  let channel := ProbeGrid.routeChannelMoments pi gate 6
  let shared := ProbeGrid.slotExposure cfg test pad ch rf
  let pairCost (moments : Float × Float) :=
    (ProbeGrid.exposureAt cfg test.tick moments.1 moments.2 +
      ProbeGrid.slotExposure cfg test pad moments.1 moments.2) / 2
  let released := ProbeGrid.releasedExposure cfg test pi pad gate 6
  let mac := ProbeGrid.routeStallMoments pi gate 6
  let fifo := ProbeGrid.routeFifoMoments pi gate 6
  let medium := ProbeGrid.mediumMoments pi gate 6
  check (close released (ProbeGrid.legExposure cfg test pi pad gate 6 false + pairCost mac + pairCost fifo) &&
      released < ProbeGrid.fifoExposure cfg test pi pad gate 6 &&
      close (ProbeGrid.stormExposure cfg test pi pad gate 6) (pairCost medium + shared/2))
    "the complete screen checks the outgoing MAC, FIFO and medium at send and preserves the reply window"
  let adjusted := ProbeGrid.hostExposure cfg test pad * pass +
    ProbeGrid.stormExposure cfg test pi pad gate 6 - (1-pass)*shared/2
  check (0 < pass && pass < 1 && ProbeGrid.routePass pi 0 6 == 0 &&
      close hosts.1 (pass * queueModulationRatio * os) &&
      close hosts.2 (pass * queueModulationRatio * starts) &&
      close channel.1 (pass*ch) && close channel.2 (pass*rf) &&
      close (ProbeGrid.survivingExposure cfg test pi pad gate 6) adjusted)
    "apply the route probability once to OS and shared channel moments, retaining the joint medium price"
  let load := ProbeGrid.routeOutageLoad pi gate 6
  let independent :=
    let _p : WorldPrior Float := {population with rtt := {population.rtt with slope := 0}}
    ProbeGrid.routeOutageLoad pi gate 6
  check (ProbeGrid.routeOutageLoad pi 0 6 == 0 && 0 < load &&
      load < independent && independent ≤ ProbeGrid.outageLoad &&
      close (ProbeGrid.sustainedShare cfg test 0 (8*legWork) load) (load/(4*ProbeGrid.outageLoad)))
    "retain the dependence of outage work and path selection on the same network score"
  let inputs := ProbeGrid.routeOutageStarts pi gate 6
  let separate := ProbeGrid.separateOutageStarts pi gate 6
  let symmetric :=
    let _p : WorldPrior Float := {population with
      mixtureCenter := 0, mixtureWidth := 0, stormMixSensitivity := 0
      outage := {population.outage with second := population.outage.first, logSd := 0}}
    (ProbeGrid.routeOutageStarts pi gate 6, ProbeGrid.separateOutageStarts pi gate 6)
  let skewed :=
    let _p : WorldPrior Float := {population with mixtureCenter := 20}
    ProbeGrid.routeOutageStarts pi gate 6
  check (inputs < separate && close (2*symmetric.1) symmetric.2 && close skewed separate)
    "equal fixed phases share one start rate, and a skewed mixture retains the reciprocal bound"
  let doubled :=
    let prior := population.outage
    let _p : WorldPrior Float := {population with outage :=
      {prior with first := 2 * prior.first, second := 2 * prior.second}}
    ProbeGrid.routeOutageStarts pi gate 6
  let slots := ProbeGrid.admissionSlots test 0
  let width := ProbeGrid.attemptSpan test 0
  let short := ProbeGrid.playbackSlots test 0 0
  check (ProbeGrid.playbackSlots test 0 test.knobs.syncWin == slots &&
      ProbeGrid.playbackSlots test 0 (2 * test.knobs.syncWin) == slots &&
      short < slots && (short-1).toFloat * width ≤ ProbeGrid.span test &&
      ProbeGrid.span test < short.toFloat * width &&
      ProbeGrid.playbackLayer (1 : Float) 1 1 0 0 > ProbeGrid.playbackLayer (1 : Float) 2 1 0 0)
    "exclude late probes, retain the full history at the cap and pay for a smaller timestamp margin"
  let γ := fast * fast * fast / cfg.rate
  let chance := ProbeGrid.slotExposure cfg test 0 load inputs
  check (0 < inputs && close inputs (2*doubled) && ProbeGrid.routeOutageStarts pi 0 6 == 0 &&
      close chance (fast^2 * (load + inputs * (fast*width + 2*γ))) &&
      ProbeGrid.slotExposure cfg test 0 load 0 < chance &&
      (slots-1).toFloat * width ≤ ProbeGrid.span test + test.knobs.syncWin &&
      ProbeGrid.span test + test.knobs.syncWin < slots.toFloat * width &&
      close (ProbeGrid.blockedShare cfg test 0 load inputs slots 0)
        (min 1 (slots.toFloat * (2*chance) / (ProbeGrid.attempts test 0 + 1).toFloat)) &&
      ProbeGrid.selectedRisk slots limit 1 1 == 1)
    "double both outage lengths at fixed load to halve new inputs, and count both links on one grid"
  let n := ProbeGrid.attempts test 0
  let risk (a : Nat) := ProbeGrid.intervalRisk slots n limit a 0 none (some 0)
  let line := ProbeGrid.exposureLineFor n limit slots (n+1) 0 none (some 0)
  check (close line.base (risk 0) && (List.range (n+1)).all fun a =>
    risk a ≤ line.cost a || close (risk a) (line.cost a))
    "the price starting at the unobstructed interval must cover every queue count"
  let (medium,events) := ProbeGrid.mediumMoments pi gate 6
  let (rf,bursts) : Float × Float := ProbeGrid.channelMoments
  let charge (w x y : Float) := fast^2 * (x + y*(fast*w+2*γ))
  let front := charge test.tick medium events
  let back := charge width medium events
  let shared := charge width rf bursts
  let storm := 2 * ProbeGrid.stormExposure cfg test pi 0 gate 6
  let rotated :=
    let l := population.channelLoad
    let d := population.channelStorm
    let _p : WorldPrior Float := {population with
      channelLoad := {l with slope := 0}, channelStorm := {d with
        first := d.second, slope := 0, logSd := 0}, mixtureWidth := 0,
      mixtureCenter := 0, stormMixSensitivity := 0}
    (ProbeGrid.channelMoments : Float × Float)
  check (close storm (front + back + shared) && !close storm (front + back + 2*shared) &&
      !close storm (2*back + shared) && front < back && medium > 0 &&
      ProbeGrid.mediumMoments pi 0 6 == (0,0) &&
      close rotated.1 (rotated.2 * population.channelStorm.second) &&
      !close rotated.2 (bursts*2))
    "both legs use one shared channel window and a gated medium window per sending host"
  -- The last two seconds cover all the required observations in
  -- the eight-second window. A second half cannot delay an update.
  let ahead := fast * (fast + slow + 1)
  let header := ProbeGrid.headerSlots source test 0 1
  check (close (ProbeGrid.headerLookback test) 2 &&
      close (ProbeGrid.headerAhead source test 1) ahead &&
      close (ProbeGrid.headerAhead source test 8) 8 &&
      (header-1).toFloat * width ≤ 2 + ahead && 2 + ahead < header.toFloat * width &&
      header < slots && header < ProbeGrid.headerSlots source test 0 2 &&
      header < ProbeGrid.headerSlots source {test with fenceAge := 8} 0 1)
    "the header needs just the recent probe interval, capture block and supply deadline"
  let (stallLoad,stallInputs) := ProbeGrid.routeStallMoments pi gate 6
  let stallExposure := ProbeGrid.slotExposure cfg test 0 stallLoad stallInputs
  let slower :=
    let _p : WorldPrior Float := {population with stallDuration :=
      {population.stallDuration with median := 2 * population.stallDuration.median}}
    ProbeGrid.routeStallMoments pi gate 6
  let (allLoad,allInputs) : Float × Float := stallMoments
  check (ProbeGrid.routeStallMoments pi 0 6 == (0,0) &&
      0 < stallLoad && stallLoad < allLoad && 0 < stallInputs && stallInputs < allInputs &&
      close slower.1 stallLoad && close (2*slower.2) stallInputs &&
      close (ProbeGrid.legExposure cfg test pi 0 gate 6 false) chance &&
      close (ProbeGrid.legExposure cfg test pi 0 gate 6 true) (chance + stallExposure))
    "the RTT cutoff keeps stall work and starts on the same paths, and duration changes only starts"
  let (fifoLoad,fifoStarts) := ProbeGrid.routeFifoMoments pi gate 6
  let longPause :=
    let prior := population.linkPause
    let _p : WorldPrior Float := {population with
      stormMixSensitivity := 0
      linkPause := {prior with first := 2*prior.first, second := 2*prior.second}}
    ProbeGrid.routeFifoMoments pi gate 6
  let withQueues := ProbeGrid.fifoExposure cfg test pi 0 gate 6
  check (ProbeGrid.routeFifoMoments pi 0 6 == (0,0) && 0 < fifoLoad && 0 < fifoStarts &&
      close fifoLoad longPause.1 && close fifoStarts (2*longPause.2) &&
      close withQueues (chance + stallExposure +
        fast^2 * (fifoLoad + fifoStarts * (fast*(test.tick+width)/2 + 2*γ))) &&
      withQueues < chance + stallExposure + ProbeGrid.slotExposure cfg test 0 fifoLoad fifoStarts)
    "only timely host releases can reach a FIFO pause on the outgoing leg, and doubling durations halves starts"
  let release := ProbeGrid.releaseWindow cfg test test.tick
  check (close release (fast * (ProbeGrid.span test + test.knobs.syncWin + 1/cfg.rate) + test.tick) &&
      close (ProbeGrid.releaseWindow cfg test 0 + test.tick) release &&
      release < fast * ProbeGrid.searchSpan cfg test 0 + fast/cfg.rate + test.tick)
    "ordinary drops cover the timely header history, sample period and delivery deadline"
  let moment := ProbeGrid.scheduledMoment cfg test pi 6 (fun _ => [test.tick]) (fun _ _ => limit)
  let knownOnly := speakerMean fun j => ProbeGrid.knownEnergy cfg test j pi 6 [test.tick]
  let noiseOnly := speakerMean fun j => ProbeGrid.noiseEnergy cfg test j (fun _ => limit) [test.tick]
  check (close (moment 0) (knownOnly + noiseOnly) && close (moment test.tick - moment 0) test.tick &&
      ProbeBand.sync (ProbeGrid.base cfg test) (moment 0) <
        ProbeBand.sync (ProbeGrid.base cfg test) (moment test.tick))
    "joint reply failures must increase timing risk even when admission is already priced"
  let count := ProbeGrid.starts cfg test 0 test.tick
  let clean : Float := (1 - 1/1024)^4
  let trial := ProbeGrid.trialRisk (.ordinary limit)
  -- The replay has one-second cells. A failed open quarter lasts
  -- two seconds. One slot is reserved for the unknown alignment.
  let width := (test.tick + test.tick) + ProbeGrid.roundTrip test test.tick
  let half := ProbeGrid.playbackWindow test test.knobs.syncWin
  let trials := ProbeGrid.attemptsIn test test.tick half
  check (half == 4 && 9 < trials && (trials+1).toFloat*width ≤ half &&
      half < (trials+2).toFloat*width && ProbeGrid.attempts test test.tick == 9)
    "a full half-window buys playback trials while header admission still uses a quarter"
  check (ProbeGrid.probeWindow test == 2 && ProbeGrid.attempts test test.tick == 9 &&
      10*width < 2 && 2 < 11*width && 9*width > ProbeGrid.step test &&
      close trial (1 - clean^2) && 4/1024 < trial && trial < 2*4/1024 &&
      close (mass / (count.toFloat * (1 - clean^2)^9)) 1 && 0 < mass && mass < 1 &&
      ProbeGrid.noiseRisk cfg test 0 test.tick (.ordinary 0) == 1 &&
      ProbeGrid.noiseRisk cfg test 0 2 (.ordinary limit) == 1 &&
      ProbeGrid.noiseEnergy cfg test 0 (fun _ => limit) [] == 0)
    "one ping alone understates risk, adding the full reply tail double counts extreme pings"
  let second := Float.log 128
  let exposed := ProbeGrid.dropShare cfg test 0 pi test.tick 0.01 limit 1
  let rare := ProbeGrid.dropShare cfg test 0 pi test.tick 0.01 second 1
  let risk := ProbeGrid.noiseRisk cfg test 0 test.tick (.retry second)
  let screen := ProbeGrid.screenedDropShare cfg test 0 pi test.tick 0.01 limit 1
  check (0 < rare && 0 < risk && rare + risk * exposed < exposed &&
      close (screen second 1 0) (rare + risk * exposed) &&
      screen second 1 9 == exposed && screen limit 1 0 == exposed &&
      ProbeGrid.screenedDropShare {cfg with host := fun _ => cfg.sender}
        test 0 pi test.tick 0.01 limit 1 second 1 0 == 0)
    "charge a second test only on exposed frames, reverting to full exposure if it cannot help"
  -- The four-attempt counts at probability 1/4 have binomial masses
  -- 1, 12, 54, 108 and 81 in units of 1/256.
  let q : Float := 1/4
  let tails := (List.range 5).map fun j => ProbeGrid.quietTail q 4 j
  check (tails == [1/256,13/256,67/256,175/256,1] &&
      ProbeGrid.quietTail (0 : Float) 4 3 == 0 && ProbeGrid.quietTail (1 : Float) 4 0 == 1 &&
      ProbeGrid.quietTail q 0 0 == 1 && ProbeGrid.quietTail q 4 5 == 1 &&
      ProbeGrid.trialRisk (.repeated limit 1) == ProbeGrid.trialRisk budget &&
      ProbeGrid.noiseRisk cfg test 0 test.tick (.repeated limit 1) >
        ProbeGrid.noiseRisk cfg test 0 test.tick budget)
    "allowing one physical obstruction must increase the private failure allowance"
  -- For one start, the strictest row of the line through 1/16
  -- occurs at four affected slots. A clean history admits one more
  -- quiet draw, since 13/256 ≤ 1/16 but 67/256 > 1/16.
  let row (a : Nat) := ProbeGrid.quietTail q (4-a) 0
  let slope := ProbeGrid.coverSlope (1/16) row 4
  check (slope == 15/64 && ProbeGrid.coverSlope (1/16) row 3 < slope &&
      ProbeGrid.coverSlope (1/16) row 0 == 0 &&
      ProbeGrid.raiseTest (1/16) (ProbeGrid.quietTail q 4) 0 4 == 1 &&
      ProbeGrid.raiseTest (13/256) (ProbeGrid.quietTail q 4) 0 4 == 1 &&
      ProbeGrid.raiseTest (1/256) (ProbeGrid.quietTail q 4) 0 4 == 0 &&
      ProbeGrid.raiseTest (1 : Float) (ProbeGrid.quietTail q 4) 2 0 == 2)
    "cover all exposure counts and raise the test only when its packet probability fits"
  let clustered := ProbeGrid.MarkBudget.repeated limit 1 2
  let riskPerTrial := ProbeGrid.trialRisk budget
  -- With four attempts there are three positions for two adjacent
  -- cells. At either edge and in the middle, two draws remain.
  check (close (ProbeGrid.windowRisk clustered 4)
      (ProbeGrid.quietTail riskPerTrial 4 1 + 3 * riskPerTrial^2) &&
      ProbeGrid.windowRisk (.repeated limit 1) 4 == ProbeGrid.quietTail riskPerTrial 4 1 &&
      ProbeGrid.noiseRisk cfg test 0 test.tick (.repeated limit 1 9) == 1 &&
      ProbeGrid.screenedDropShare cfg test 0 pi test.tick 0.01 limit 1 second 1 0 9 == exposed &&
      ProbeGrid.noiseRisk cfg test 0 test.tick clustered >
        ProbeGrid.noiseRisk cfg test 0 test.tick (.repeated limit 1))
    "the two ends of a short cluster both count, and covering the whole window gives no saving"
  let span := ProbeGrid.obstructionSpan test test.tick
  check (span 0 == 0 && span 1 == 0 && close (span 2) (slow*width) &&
      close (span 3) (2*slow*width) && span 3 < 2*width)
    "two adjacent attempts can share a boundary, with drift only whole inner intervals count"
  let a := splitUnplayed (0.25 : Float) 0.5 1.25
  let b := splitUnplayed (0.25 : Float) 1 1.25
  check (close a.1 0.8 && close a.2 0.45 && close b.1 0.25 && close b.2 1 &&
      splitUnplayed (0.25 : Float) 0.5 0 == (0,0) &&
      splitUnplayed (0 : Float) 0 2 == (1,1) &&
      unplayedShares cfg p {p.weights with missed := 0} == (0,0))
    "uncovered timing cannot pay twice for the same sample, and the higher rate has priority"
  let (crossings,unused) := skipShares (0.25 : Float) 1.25
  check (crossings == 1 && unused == 0.25 && skipMultiplier (0.25 : Float) unused == 1 &&
      skipShares (0 : Float) 2 == (1,1) && skipShares (0.25 : Float) 0 == (0,0) &&
      skipShares (0.75 : Float) 2 == (2,0))
    "extra credit for crossings must come from the speed allowance left after paying skips"
  -- Playing positions 0 and 5 four slots apart skips one extra frame.
  -- Charging only the three silent slots would give an invalid limit.
  let limit := skipLimit (0.25 : Float) 0 0 5
  check (limit 4 == 1 && limit 3 < 1 && limit 0 == 0 && limit 12 == 1.25 &&
      skipLimit (0.25 : Float) 1 0.125 8 4 == 3)
    "a positive whole skip can use the speed margin once, and reserve and refill enter once"
  let kn := p.knobs
  let stopped := {p with knobs := {kn with speedBound := 0}}
  let traversed := {p with knobs := {kn with maxLat := kn.speedBound * kn.ermRoundDur}}
  -- Two endpoint hosts, one forward link and one shared channel.
  let mean (law : Unisono.Spec.Scale Float) := law.median * Float.exp (law.logSd ^ 2 / 2)
  let lifetime := 1 / (2 * mean population.hostSwitchRate +
    mean population.linkSwitchRate + mean population.channelSwitchRate)
  let halved := {stopped with knobs := {kn with speedBound := 0, ermRoundDur := lifetime * Float.log 2}}
  let faster := {traversed with knobs := {kn with maxLat := 2 * kn.speedBound * kn.ermRoundDur}}
  let median := baseRttK (0 : Float) 0 0
  let interval := max median cfg.blockDur
  let slow : List (Fin 3 × AlgEdgeEst Float) := [(1,⟨0,0,0,2*interval⟩), (2,⟨0,0,0,median/2⟩)]
  let prompt : List (Fin 3 × AlgEdgeEst Float) := [(1,⟨0,0,0,median⟩), (2,⟨0,0,0,median/2⟩)]
  let half := probeRenewal cfg halved prompt
  let atBlock : List (Fin 3 × AlgEdgeEst Float) := [(1,⟨0,0,0,interval⟩), (2,⟨0,0,0,median⟩)]
  let fastCapture := {cfg with rate := 2 * cfg.capBlock.toFloat / median}
  let exhausted := {halved with syncErrGate := 0}
  let partialRoom := (median + cfg.blockDur) / 2
  let limited := {halved with syncErrGate := 2 * partialRoom / kn.lqrGateFrac}
  check (close (probeReference cfg exhausted) median &&
      close (probeReference cfg limited) partialRoom &&
      close (probeRenewal cfg limited atBlock) (half * partialRoom / cfg.blockDur) &&
      probeRenewal cfg exhausted atBlock < probeRenewal cfg limited atBlock)
    "only the part of a capture interval within the remaining smooth range can raise the price"
  check (median < cfg.blockDur && close (probeReference fastCapture halved) median &&
      close (probeRenewal cfg halved atBlock) half &&
      probeRenewal fastCapture halved atBlock < half)
    "the full renewal price holds through one capture interval and falls beyond it"
  check (probeRenewal cfg halved [] == 0 &&
      probeRenewal cfg halved slow.tail == 0 &&
      probeRenewal cfg halved (slow.tail ++ slow.tail) == 0 &&
      close half 0.5)
    "missing remote replies cannot justify a smaller buffer, even with duplicate fast replies"
  check (close (probeRenewal cfg halved slow) 0.25 &&
      close (probeRenewal cfg halved slow.reverse) 0.25 &&
      openingShare cfg halved 0 == startupShare cfg halved)
    "a slow path reduces the common renewal price in either order, a fast one never raises it"
  check (close (openingShare cfg halved half) 0.5 &&
      close (initialPrice cfg halved half [] full) (cfg.rate / halved.knobs.ermRoundDur) &&
      close (openingShare cfg faster (renewalShare kn.ermRoundDur)) 0.5 && openingShare cfg traversed (renewalShare kn.ermRoundDur) == 1 &&
      close (initialPrice cfg stopped (renewalShare kn.ermRoundDur) [] full) (2*cfg.rate*renewalShare kn.ermRoundDur/kn.ermRoundDur) &&
      initialShare cfg p < startupShare cfg p && initialPrice cfg p half old full == 0)
    "charge the empty buffer for forecast renewal and traversal without repricing later rises"
  check (close (openingBudget cfg halved half kn.maxLat) (cfg.rate*kn.maxLat/2) &&
      openingBudget cfg traversed 0 kn.maxLat == 0 && openingBudget cfg p half 0 == 0 &&
      close (openingBudget cfg stopped 0 kn.maxLat) (cfg.rate*kn.maxLat))
    "the initial discount is exposed only on the first fill, before any reuse"
  return half

/-- One queue contributes exp(-x)/2 and jitter contributes exp(x-h).
At h = 4 log 2, x = 3h/8 minimizes the total. Assigning the same
allowance to both disturbances gives a different known value. -/
private def testDeliverySlack (cfg : AlgConfig (Fin 3) 2 Float) (p : DerivedParams Float)
    (check : Bool → String → IO Unit) (close : Float → Float → Bool) : IO Unit := do
  let dep : EvalDep Float :=
    ⟨cfg.rate, cfg.capBlock, cfg.outBlock 0, cfg.capBuffer,
      cfg.speakerLead 0, p.lookahead⟩
  let cell := {linkForecast (0 : Float) with
    baseRtt := 1, hostPauseRhoS := 0, hostPauseRhoR := 0, outageRho := 0
    medStormRhoS := 0, chStormRho := 0, macHolRho := 0, linkPauseRho := 0.5
    linkPauseM1 := 0.5, linkPauseM2 := 0.5, dropProb := 0, macFailQuiet := 0
    txJitScaleS := 0, rxJitScaleR := 0, ownJitScale := 0, pktJitScale := 1}
  let base := deliveryBaseDelay dep cell
  -- The same analytic tails must apply below the former jitter and
  -- coupling cutoffs. At one mean the exponential survival is exp(-1).
  let tiny := {cell with linkPauseRho := 0, pktJitScale := 1e-8}
  let storm := {tiny with
    chStormRho := 1/2, chCoup := 1/1000
    chStormM1 := 1, chStormM2 := 1, stormLossRho := 0}
  let one := {p.toEvalKnobs cfg with immediateCopy := false, retxRttMult := 4}
  check (close (packetMissForecast dep one tiny tiny.pktJitScale) (Float.exp (-1)) &&
      close (lateDeliveryAt dep one storm (base + 4 * storm.chCoup) 0 (1/2) (1/2))
        (Float.exp (-1)/2))
    "small positive jitter and storm coupling must keep their own time scales"
  let score (share h : Float) :=
    lateDeliveryProb dep {p.toEvalKnobs cfg with jitterShare := share, retxRttMult := 4}
      cell (base + h) 0
  -- A full attempt misses with probability 1/4. The delayed one
  -- has only half as much time, so its miss probability is 1/2.
  let lag := Float.log 2
  let retry (t : Float) := repairRisk false 0 0 1 1 t (2 * lag)
  check (close (retry lag) (1/8) && !close (retry lag) (1/16) &&
      close (retry 0) (1/16) && close (retry (2*lag)) (1/4) && close (retry (3*lag)) (1/4))
    "a repair cannot reuse the time already spent on feedback"
  let h := 4 * Float.log 2
  check (close (score (5/8) h) (1 / (2 * Float.sqrt 2)) &&
      close (score (1/2) h) (3/8) && score (5/8) h < score (1/2) h &&
      close (score 1 h) (9/16) && score 0 h == 1 && score (5/8) 0 == 1 &&
      score (-1) h == score 0 h && score 2 h == score 1 h)
    "the configured share splits the same slack and saturates at its endpoints"
  -- Equal shares leave 2 log 2 for jitter and a queue risk of 1/8.
  -- Feedback consumes part of the jitter share, never the queue reserve.
  let withFeedback (d : Float) :=
    let kn := {p.toEvalKnobs cfg with
      jitterShare := 1/2, retxRttMult := d - dep.capBlock.toFloat / dep.rate}
    lateDeliveryProb dep kn cell (base + h) 0
  check (close (withFeedback lag) (1/8 + 1/8) &&
      close (withFeedback (3*lag)) (1/8 + 1/4))
    "charge feedback against the jitter allowance after reserving queue time"
  -- A single transmission has risk 1/2, of which 1/4 is shared jitter.
  -- A simultaneous copy costs 1/4 + (1/4)(1/2), even without feedback.
  let slots := p.arqReserve + p.cacheCap + freshSpan cfg + 1
  let priced (messages frames : Nat) (d : Float) (reports : Nat) :=
    let budget := {p with retxMsgs := messages, retxFrames := frames}
    let kn := {budget.toEvalKnobs cfg with
      jitterShare := 1/2, retxRttMult := d - dep.capBlock.toFloat / dep.rate}
    lateDeliveryProb dep (forecastWithReports kn reports)
      {cell with dropProb := 1/4, linkPauseRho := 0} (base + h) 0
  let frames := slots * cfg.capBlock
  check (close (priced slots frames (3*lag) 0) (3/8) &&
      close (priced (slots-1) frames (3*lag) 0) (1/2) &&
      close (priced slots (frames-1) (3*lag) 0) (1/2) &&
      close (priced slots frames lag 0) (3/8 * (3/4)) &&
      close (priced (slots-1) frames lag 0) (1/2 * (3/4)))
    "both budgets must cover the copy, and only a later retry spends feedback time"
  check (close (priced slots frames (3*lag) 1) (1/2) &&
      close (priced slots frames lag slots) (1/2 * (3/4)))
    "a nonempty window takes immediate recovery evidence from delivery reports"

private def testOpening (cfg : AlgConfig (Fin 3) 2 Float) (p : DerivedParams Float)
    (check : Bool → String → IO Unit) (close : Float → Float → Bool) : IO Unit := do
  let kn := p.knobs
  -- Equal work from the two phases. The overlap discount is 3/5.
  -- At this deadline the slow and fast survivals are 1/2 and 1/4.
  let deadline := 8 * Float.log 2 / 3
  let risk := queueForecast (0.25 : Float) (2/3) 1 2 deadline
  check (close risk (17/160) && close risk (queueForecast 0.25 (1/3) 2 1 deadline) &&
    close (queueForecast (0.25 : Float) (2/3) 2 2 deadline) (1/8) &&
    queueForecast (0 : Float) (2/3) 1 1 deadline == 0 &&
    !close risk (queueForecast 0.25 0 1 2 deadline))
    "the queue forecast respects phase order and charges more if all episodes are slow"
  let releases := queueWindow (some deadline) (0.25 : Float) (2/3) 1 2 deadline
  check (close releases (risk - queueForecast 0.25 (2/3) 1 2 (deadline + deadline)) &&
    close (queueWindow (some 0) (0.25 : Float) (2/3) 1 2 deadline) 0 &&
    close (queueWindow none (0.25 : Float) (2/3) 1 2 deadline) risk &&
    !close releases risk)
    "only the interval of work that can drain over a block is charged for releases"
  let flatRisk := fun _ : Fin 2 => List.replicate (max 1 kn.latGrid + 1) (1.0 : Float)
  let priced := {p with weights := {p.weights with latency := 1}}
  let flatLimit := openingLimit cfg priced 1 0 flatRisk
  let fullRange := 2 * kn.maxLat
  check (close (openingRefund cfg p fullRange) 0 &&
    close (openingRefund cfg p 0) (2 * initialReserve cfg p) &&
    openingRefund cfg p (-kn.maxLat) > 2 * initialReserve cfg p)
    "a negative fill limit would return more than the entire opening reserve"
  check (close flatLimit 0 && !(kn.maxLat ≤ flatLimit))
    "constant risk cannot justify a positive first buffer with positive latency cost"

private def testStaticCharge (check : Bool → String → IO Unit) (close : Float → Float → Bool) :
    IO Unit := do
  check (close (staticSyncFactor 0 (fun r : Fin 2 => r.val + 1)) 0.5 &&
    close (staticSyncFactor 0 (fun r : Fin 2 => r.val)) 0.25 &&
    close (staticSyncFactor (0 : Nat) (fun _ : Fin 2 => 1)) 0 &&
    close (staticSyncFactor (0 : Nat) (fun _ : Fin 0 => 1)) 0 &&
    splitVarianceCap (0.9 : Float) < 81/1600) "static offset sharing and split variance"
  let (a,b) := splitKernelMoments (1 : Float)
  -- At spread one the second power of q leaves Gaussian precision two.
  -- Expand cosh⁴(x/2) independently to catch a missing or doubled shift.
  let q2c2 := (3 + 4 * Float.exp 0.25 + Float.exp 1) / (8 * Float.sqrt 2)
  check (close (splitCoshMoment 1 1 0 0) a && close (splitCoshMoment 1 2 1 0) b &&
      close (splitCoshMoment 1 2 2 0) q2c2 && !close (splitCoshMoment 1 2 2 1) q2c2 &&
      !close (splitCoshMoment 1 2 1 0) q2c2)
    "the Gaussian shifts must count both directions and each power of cosh squared"
  check (gatedOffset (4 : Float) 3 1 == some 1 && gatedOffset (4 : Float) 1 3 == some (-1) &&
      gatedOffset (3 : Float) 3 1 == none && gatedOffset (5 : Float) 2 2 == some 0)
    "propagation uses the half difference and excludes only round trips above the ceiling"
  check (close a (Float.sqrt (2/3)) && close b ((1+Float.exp 0.25)/(2*Float.sqrt 2)) &&
      close (splitMomentCap (0 : Float)) 0 && close (splitMomentCap (1 : Float)) ((1-2/(3*b))/4) &&
      !close b ((1+Float.exp 0.5)/(2*Float.sqrt 2)) && 0 < splitMomentCap (0.9 : Float) &&
      splitMomentCap (0.9 : Float) < splitVarianceCap (0.9 : Float))
    "the shifted Gaussian uses the variance after weighting by the squared kernel"
  check (close (frameCosts #[some (-1 : Float),some 1] 0 0 1).1 1 &&
      (frameCosts #[some (-1 : Float),none] 0 0 1).1 == 0)
    "masking a missing play would erase the propagation credit for that pair"

/-- Choose a proof witness for the two Markov bounds. The first
derivative vanishes in closed form for the mean. For the second
moment, bracket the root of the increasing derivative in mark units.
Every nonnegative candidate is valid, including both endpoints. -/
private def markLimit (a : ProbeGrid.DelayWindow Float) (room z retry : Float) (pairs : Nat) :
    Float := Id.run do
  if a.arrivals ≤ 0 || room ≤ 0 then return 0
  let mean := if a.first.level > 0 then max 0 (Float.log (a.arrivals * room / a.first.level)) else 0
  let slope := a.rms.level / room
  if slope ≤ 0 then return mean
  let atZero := a.rms.total 0 z retry / room
  let mut lo := 0.0
  let mut hi := max 1 (Float.log (a.arrivals / (2*slope*slope)))
  for _ in [:pairs+1] do
    let mid := (lo + hi) / 2
    if a.markRisk mid ≤ 2*slope*(slope*mid + atZero) then hi := mid
    else lo := mid
  let mid := (lo + hi) / 2
  if a.risk room mid z retry < a.risk room mean z retry then return mid
  return mean

private def testExposure (rate : Float) (block : Nat) : IO Unit := do
  let check (ok : Bool) (name : String) := unless ok do throw (IO.userError name)
  let close (a b : Float) := decide (Float.abs (a-b) < 1e-9)
  let pi := Float.acos (-1)
  let (drop,mac) := densityLossCaps pi
  -- At zero driver the unnormalized price is one. Interpolate from that
  -- value to the reflected peak using the Gaussian second moment.
  let adjust (baseline peak : Float) := peak - (peak - baseline) / Float.sqrt 3
  let driver (x : Float) := adjust 1 ((Float.exp x + Float.exp (-x))/2)
  let baseline := Float.exp (-1)
  let halfAmplitude := (Float.exp (-1/2) + Float.exp (-3/2)) / 2
  let peakRatio := halfAmplitude * Float.exp ((1/8)^2 / 2)
  let ratio := adjust baseline peakRatio
  let peakDrop := 2 * Float.exp (-11.5 + (3^2 + 0.8^2)/2)
  let macBase := 0.6^5 * Float.exp (-3.2 + (2^2 + 0.5^2)/2) / Float.sqrt (34*pi)
  check (close drop (peakDrop * ratio) && !close drop (peakDrop * peakRatio) &&
      close mac (macBase * driver (1/2) * driver (1/3)) &&
      !close mac (macBase * driver (1/2)) && !close mac (macBase * driver (1/3)) &&
      !close drop peakDrop && !close mac (2*mac))
    "release caps must integrate both drivers, the drop amplitude and the selected regime variance"
  let (work,jump,fifo) := disruptionRates rate block
  let (work2,jump2,fifo2) := disruptionRates rate (2 * block)
  let (load,events,moment) : Float × Float × Float := disruptionMoments
  let speed := Float.exp maxClockLogRateK
  let spacing := block.toFloat / (rate * speed)
  let (_,sender,receiver) := supplyHostRates rate block
  let l := population.osLoad
  let d := population.osPause
  let old := queueMoments population.hostLoadCap 1 1 l d
  let os : Float × Float := hostPauseMoments
  let half := population.mixtureCenter / 2
  let mixed := population.hostLoadCap / Float.sqrt (d.first * d.second) *
    Float.exp (l.intercept + 1 + ((l.slope - d.slope)^2 + l.sd^2)/2 +
      d.logSd^2/4 + population.mixtureWidth^2/8) * (Float.exp half + Float.exp (-half)) / 2
  let longer :=
    let _p : WorldPrior Float := {population with osPause :=
      {d with first := d.first * 2, second := d.second * 2}}
    (hostPauseMoments : Float × Float).2
  let skewed :=
    let _p : WorldPrior Float := {population with mixtureCenter := 20}
    (hostPauseMoments : Float × Float).2
  check (close os.1 old.1 && close os.2 mixed && os.2 < old.2 &&
      close os.2 (2*longer) && close skewed old.2 && !close mixed (2*os.2))
    "host starts must use both duration marks and retain the reciprocal bound for a skewed mixture"
  let oneJump := block.toFloat * speed^2 * queueModulationRatio * os.2
  let workload := rate * speed^3 * queueModulationRatio * os.1
  check (close receiver (workload + oneJump) && close sender (workload + 2*oneJump) &&
      !close receiver workload && !close receiver sender)
    "receiver samples have a fixed offset, only the clipped sender needs the extra jump"
  let (stallWork,stallStarts) : Float × Float := stallMoments
  let workCap := 2 * 0.25 * Float.exp (-12 + (3^2 + 0.4^2)/2)
  let startsCap := workCap * Float.exp (0.6^2 / 2) / 0.005
  check (close stallWork workCap && close stallStarts startsCap && !close stallStarts (2*startsCap) &&
      close (stallRate rate block) (rate * speed^3 * workCap + 2 * block.toFloat * speed^2 * startsCap))
    "the two MAC stall phases split one rate and share a duration mark"
  let cap := population.failureCap
  let (_,retry) := Transit.retryMean cap 4
  let expected := cap*(1-cap) + 2*cap^2*(1-cap) + 4*cap^3*(1-cap) + 8*cap^4
  check (close retry expected && !close retry (expected + 4*cap^3) &&
      (Transit.retryMean cap 0).2 == 0 && (Transit.retryMean cap 1).2 == cap)
    "retry windows replace the previous delay rather than accumulating whole backoffs"
  let scaled := (Transit.retryFactor cap 4).2
  -- At log odds log(2k−1) the bound on the kth power must be attained.
  let peak (k : Nat) :=
    let x := Float.log (2*k.toFloat-1)
    (sigmoidK x)^k.toFloat / Float.exp (x/2)
  let analytic := cap/2 + cap^2*peak 2 + 2*cap^3*peak 3 + 4*cap^4*peak 4
  check (close scaled analytic && (Transit.retryFactor cap 0).2 == 0 &&
      close (Transit.retryFactor cap 1).2 (cap/2) && !close scaled retry &&
      scaled < cap/2 + cap^2/(2*Float.sqrt 2) + cap^3/Float.sqrt 3 + cap^4)
    "the odds bound must attain the maximum for each retry increment"
  let gain := (Transit.retryDrivers : Float)
  check (close gain (driver (1/4)*driver (1/6)) &&
      !close gain (driver (1/4)) && !close gain (driver (1/2)*driver (1/3)) &&
      (tanhMeanGain (0 : Float)) == 1 &&
      close (tanhMeanGain (-3 : Float)) (driver 3))
    "retry odds must average both signed path couplings at half their logit slopes"
  let b := population.rtt.median
  let tail := Transit.routeTail pi (b/2) 6
  let scan := Transit.layerLeg pi (2*b) 1 (b/2) 6
  let price := tail + 1
  check (scan 0 b price == price && close (scan 1 b price) ((2*price+tail)/3) &&
      scan 1 b (tail/2) == tail/2 && scan 1 (b/2) price == price &&
      !close (scan 1 b price) ((price+tail)/2))
    "only paths above the lower RTT threshold spend the added time, with the old price retained"
  let full := Transit.late pi (2*b) b 6
  let half := Transit.leg pi (2*b) 0.5 b 6
  let wander := Transit.linkAmplitude pi b 6 population.pairWander + Transit.direction pi 6
  let routeJump := Transit.linkAmplitude pi b 6 population.routeJump
  let route := (Transit.means pi b 6).route
  check (close route (wander/2 + routeJump) && !close route (wander + routeJump) &&
      !close route ((wander + routeJump)/2))
    "reflection halves both route modulations while charging the full jump"
  let raw := Transit.routeTail pi b 6 + (Transit.means pi b 6).total / (1.5*b)
  check (close (Transit.singleLeg pi (2*b) 0.5 b 6) raw && half ≤ min 1 raw &&
      Transit.leg pi (2*b) 0.5 b 0 == min 1 (Transit.singleLeg pi (2*b) 0.5 b 0))
    "the unnormalized delay moment keeps its original RTT gate at every resolution"
  let split := Transit.directedLate pi (2*b) ⟨b,[(0,b)]⟩ 6
  check (Transit.forwardShare (0 : Float) == 0.5 && Transit.forwardShare (-1 : Float) == 0.5 &&
      0.5 < Transit.forwardShare (1 : Float) && close (Transit.directedLate pi (2*b) ⟨b,[]⟩ 6) full &&
      close split ((full+half)/2) && half < split && split < full &&
      close (Transit.directedLate pi (2*b) ⟨b,[(0,b),(0,b)]⟩ 6) split)
    "a central split earns half the reduction once, even when the gate is repeated"
  let decreasing := {population with rtt := {population.rtt with slope := -1}}
  let order := fun α => Transit.orderFactor pi α 6
  let tilt := 1 / population.privateNetwork
  check (close (order 0) 1 && 1 < order tilt && order tilt < 2 &&
      close (order tilt + order (-tilt)) 2 && order (-tilt) < 1 &&
      close (Transit.cutFactor pi tilt 6) (order tilt) &&
      (letI : WorldPrior Float := decreasing
       Transit.cutFactor pi tilt 6 == 2 && Transit.orderFactor pi tilt 6 < 2))
    "the selected endpoint has one unit of mass at zero tilt and a reversed RTT slope removes only the cutoff discount"
  -- At zero tilt and the median, the admitted region of the independent
  -- midpoint and difference normals is a wedge about the negative midpoint axis.
  let wedge := 0.5 - Float.atan (firstOrderZ / Float.sqrt midpointRttLogVariance) / pi
  -- The uniform triangles below t=d and t=1-d on [0,1] have mean
  -- squared radii 2/3 and 1/3. Charging the wrong orientation would
  -- exceed the exact mass below t=d by symmetry of the unit square.
  let strip := Transit.normalStrip pi 0 1 0 1 6
  let rect := Transit.normalStrip pi 0 1 0 0 6
  let falling := Transit.normalStrip pi 0 1 1 0 6
  let halfBox := (2 * Transit.stripCdfUpper pi 1 6 - 1)^2 / 8
  check (close strip (rect + Float.exp (-1/3)/(4*pi)) &&
      close falling (rect + Float.exp (-1/6)/(4*pi)) &&
      strip - rect ≤ halfBox && halfBox < falling - rect &&
      close falling (Transit.normalStrip pi (-1) 0 0 1 6) &&
      Transit.normalStrip pi 0 0 0 1 6 == 0)
    "Gaussian triangle mass uses the repeated vertex coordinates and respects reflection"
  check (Transit.stripCdfUpper pi (-2) 6 < centralCdfUpper pi (-2) 6 &&
      Transit.stripCdfUpper pi 2 6 < centralCdfUpper pi 2 6 &&
      1 ≤ Transit.stripCdfUpper pi (-2) 6 + Transit.stripCdfUpper pi 2 6 &&
      Transit.stripCdfUpper pi 3 6 == centralCdfUpper pi 3 6)
    "the two tails bracket the probability out to the resolution of the strip sum"
  let mass := fun slope => Transit.normalStrips pi 0 0 slope 6 12
  check (0 < mass (-1) && mass (-1) ≤ 1/8 && mass (-1) < mass 0 &&
      mass 0 ≤ 1/4 && mass 0 < mass 1 && mass 1 ≤ 3/8 &&
      Transit.routeTail pi 0 6 == 1 && Transit.routeTail pi b 0 == forcedMuteProbUpper pi b 0)
    "Gaussian wedges must fit their polar angles, and empty grids keep the original tail"
  let cap := Transit.gatedMoment pi 0 b 6 true
  let outside := Transit.routeTail pi b 6
  check (1 - outside ≤ wedge && outside ≤ forcedMuteProbUpper pi b 6 &&
      1 - outside ≤ cap && cap ≤ 2 * Transit.stepPass pi 0 0 6)
    "the exact median wedge must lie between both bounds"
  check (wedge ≤ cap && cap < 0.5 && 0.5 - 2*(0.5-cap) < wedge &&
      close (Transit.gatedMoment pi 0 b 6 false) cap &&
      close (Transit.gatedMoment pi 0 b 0 true) 0.5 &&
      Transit.gatedMoment pi tilt 0 6 true == 0 &&
      (letI : WorldPrior Float := decreasing
       close (Transit.gatedMoment pi tilt b 6 true) (2 * admittedNetExpUpper pi tilt b)))
    "the joint RTT gate covers the Gaussian wedge, doubling its reduction would undercount it"
  let flat := {population with rtt := {population.rtt with slope := 0}}
  let independent := 0.5 * Float.exp (tilt^2 * networkVariance / 2)
  check (letI : WorldPrior Float := flat
    close (Transit.gatedMoment pi tilt b 6 true) (independent * order tilt) &&
      close (Transit.gatedMoment pi tilt b 6 false) independent &&
      !close (Transit.gatedMoment pi tilt b 6 false) (independent * order tilt))
    "a host contributes on either side of the order, a link selects the larger score"
  -- At zero width each of the two legs has two host marks and one link
  -- mark. With a flat RTT, the median gate passes half of every exposure.
  let unit : Unisono.Spec.Exposure Float := ⟨1, tilt, 0⟩
  let equalScales := {flat with
    hostJitter := unit, linkJitter := unit, packetJitter := unit, retrySlot := unit
    hostRedraw := unit, linkRedraw := unit}
  check (letI : WorldPrior Float := equalScales
    let a := ProbeGrid.delayWindow pi b 0 6
    let vol := jitterVolatility (1 : Float)
    let link := independent * order tilt
    let second := 0.5 * Float.exp ((2*tilt)^2 * networkVariance / 2)
    let linkSq := second * order (2*tilt)
    let volSq := jitterVolatility (2 : Float)
    close a.arrivals 3 && !close a.arrivals 6 &&
      close (ProbeGrid.delayWindow pi b 1 6).arrivals (3 + 2 * (2 * independent + link)) &&
      !close (ProbeGrid.delayWindow pi b 1 6).arrivals (3 + 6 * independent) &&
      close a.first.level (2 * vol * (2 * independent + link)) &&
      close a.first.packet (2 * vol * link) && close a.first.backoff (2 * link) &&
      !close a.first.level (6 * vol * link) && !close a.first.backoff (4 * independent) &&
      close (a.rms.level / (2 * Float.sqrt (volSq * second))) (2 + Float.sqrt (order (2*tilt))) &&
      close a.rms.packet (2 * Float.sqrt (volSq * linkSq)) &&
      close a.rms.backoff (2 * Float.sqrt linkSq) && !close a.rms.backoff (2 * Float.sqrt link))
    "probe bounds use the endpoint order for link marks and double the tilt for second moments"
  -- With unit-rate switches for one second, the window sees 1 + Poisson(1)
  -- regimes. A packet can use any one of them. The expected sum of the
  -- squared scales doubles. Squaring their sum would use E[N²] = 5.
  let switching := {equalScales with hostSwitchRate := ⟨1,0⟩, linkSwitchRate := ⟨1,0⟩}
  check (letI : WorldPrior Float := switching
    let a := ProbeGrid.delayWindow pi b 0 6
    let w := ProbeGrid.delayWindow pi b 1 6
    let scales (s t : Float) := close (t*t) (2*s*s) && !close (t*t) (5*s*s)
    scales a.rms.level w.rms.level && scales a.rms.packet w.rms.packet &&
      scales a.rms.backoff w.rms.backoff && close w.first.level (2*a.first.level) &&
      w.rms.route^2 ≥ 5*a.rms.route^2)
    "a selected jitter or retry regime does not accumulate other regimes' delays"
  -- Equal legs can be perfectly correlated. A deterministic delay of
  -- one gives a second-moment price of 1/4 with room for two.
  let constant : ProbeGrid.DelayTerms Float := ⟨0, 1, 0, 0⟩
  let fixed : ProbeGrid.DelayWindow Float := ⟨0, constant, constant⟩
  let spread := {fixed with rms := {constant with route := 2}}
  check (close (fixed.risk 2 0 0 0) (1/4) && !close (fixed.risk 2 0 0 0) (1/8) &&
      close (spread.risk 2 0 0 0) (1/2) && fixed.risk 0 0 0 0 == 1 &&
      close ({fixed with arrivals := 1/2}.risk 2 0 0 0) (3/4))
    "use the cheaper delay estimate, retaining the common mark charge and all cross terms"
  -- For a pure unit scale with six units of room, the quadratic
  -- derivative changes sign at x exp(x) = 18, strictly above log 6.
  let level : ProbeGrid.DelayTerms Float := ⟨1,0,0,0⟩
  let one : ProbeGrid.DelayWindow Float := ⟨1,level,level⟩
  let x := markLimit one 6 0 0 6
  check (2 < x && x < 9/4 && one.risk 6 x 0 0 < one.risk 6 (Float.log 6) 0 0 &&
      markLimit {one with arrivals := 0} 6 0 0 6 == 0)
    "the mean optimum can overstate the cost of a squared delay"
  let old := rate * speed * moment / spacing^4
  let coefficient := 1/24 + 2*(1/Float.sqrt (6*120) + 1/Float.sqrt (2*720) + 1/Float.sqrt 5040)
  let x : Float := 4
  let crossings := 1 / (Float.exp x - 1)
  check (close fifo (old / (24 * coefficient)) && fifo < old &&
      crossings ≤ 1 / (coefficient * x^4) && 1 / (coefficient * x^4 * 2) < crossings)
    "the paired Taylor allowance covers the geometric tail, halving it misses real spill"
  let changes := block.toFloat * speed^2 * events
  let (peakWork,peakJump,peakFifo) := disruptionRatesAt 1 rate block
  check (close peakWork (rate * speed^3 * load) && close peakJump (2 * changes) &&
      !close peakJump changes && !close peakJump (4 * changes))
    "charge work once and changes once each for capture backlog and the clipped callback"
  let atZero := adjust baseline halfAmplitude
  let wide := adjust baseline (((1 + baseline) / 2)^2)
  check (close work (ratio * peakWork) && close jump (ratio * peakJump) &&
      close fifo peakFifo && !close fifo (ratio * peakFifo) &&
      close (queueModulationAt 0) atZero && close (queueModulationAt 4) wide &&
      baseline < atZero && atZero < ratio && ratio < wide && wide < 1 &&
      !close work (peakRatio * peakWork) && !close jump ((1-1/Float.sqrt 3) * peakRatio * peakJump))
    "reflect both Gaussian drivers, cap broad amplitudes and charge once even at zero modulation"
  check (work > 0 && jump > 0 && fifo > 0 && close work work2 &&
    close (2 * jump) jump2 && close fifo (16 * fifo2))
    "doubling the block preserves work, doubles the jump charge and divides the FIFO tail by 16"

private def testLossClearance : IO Unit := do
  let check (ok : Bool) (name : String) := unless ok do throw (IO.userError name)
  let fixed : DelayMark Float := ⟨fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0⟩
  let flat : PathDelays Float := ⟨fixed, fixed, fixed, fixed⟩
  let held := {fixed with value := fun _ => 2}
  let redrawAt (x : Float) (t : Float) := if t < x then (0 : Int) else 1
  check (held.extend 1 4 == 6 && {held with index := redrawAt 5}.extend 1 4 == 4 &&
    {held with regime := redrawAt 6}.extend 1 4 == 4 &&
    {held with index := redrawAt 7}.extend 1 4 == 6)
    "discard an expired delay even if a new mark has the same value"
  let staged : PathDelays Float := ⟨held, held, held, {held with index := redrawAt 12}⟩
  check (staged.reach 1 2 3 1 1 1 == 12 && staged.reach 1 2 3 2 1 1 == 15)
    "read receive jitter at arrival before the receive NIC delay"
  let queueWait (t x : Float) := max 0 (t-x)
  let survive z := stormRelease (queueWait z) (queueWait 5) (queueWait 8) 2
  check (survive 9 3 == 6 && survive 4 3 == 4 && survive 1 3 == 3 && survive 12 9 == 9)
    "survival waits for loss clearance or the later of local and shifted channel clearance"
  let wake x := beaconRelease (fun t => if t < (x : Float) then 0 else 1) (fun _ => 2)
  check (wake 11 8 == 10 && wake 9 8 == 8 && wake 10 8 == 8)
    "beacon release keeps only a delay protected against regime redraws"
  let calm := fun _ _ t : Float => t
  let stable := fun _ : Float => (0 : Int)
  let nominal := fun _ : Float => Float.exp population.couplingMod.abs * 0.75
  let paid := stormTransmit (queueWait 12) (queueWait 11) 3 stable stable nominal nominal
  -- Work remains until 12 and 8 in departure coordinates. Starting
  -- at 5, the earliest combined cost is attained by waiting until 8.
  let actual := fun t : Float => t + 0.75 * (queueWait 12 t + queueWait 11 (t+3))
  check ((paid 1 3 5 - actual 8).abs < 1e-12 && actual 8 < actual 5 && actual 8 < actual 12 &&
    (paid 1 3 13 == 13) && (stormAllowance (0.75:Float) 0.75 3 7 == 6))
    "overlapping storms cannot bill the same second of waiting twice"
  let redraw := stormTransmit (queueWait 12) (queueWait 11) 3 (redrawAt 9) (redrawAt 2)
    nominal nominal
  check ((redraw 1 3 5 - 7.25).abs < 1e-12 && redraw 1 1 5 == 5)
    "the host samples at departure and the channel coefficient at link release"
  let crossed := {flat with tx := {held with index := redrawAt 8}}
  check (crossed.stormReach 1 2 5 6 0 0 0 == 7 && crossed.reach 1 2 6 0 0 0 == 6)
    "a redraw at the later bound must preserve earlier jitter evidence"
  let serial last := readyAfter flat 0 (queueWait 3) (survive 9) (queueWait 4) (queueWait 7)
    (queueWait 8) (wake 11) (queueWait last) calm 2 1 1 1
  check (serial 10 == 14 && serial 16 == 16)
    "serial propagation after overlapping FIFO workloads, then receiver availability"
  let noWait := fun _ : Float => 0.0
  check (readyAfter flat 0 (queueWait 3) (survive 9) (queueWait 5) noWait noWait
      (wake 9) noWait calm 0 0 0 1 == 8 &&
    readyAfter flat 0 (queueWait 3) (survive 4) (queueWait 5) noWait noWait
      (wake 7) noWait calm 0 0 0 1 == 5)
    "clear storms before link service and recheck the regime at MAC release"
  let busy (t : Float) := queueWait (if t < 3 then 4 else if t < 6 then 7 else 8) t
  let extend (n : Nat) := readyAfter flat n noWait id noWait busy noWait id noWait calm 0 0 0 1
  check (extend 0 == 4 && extend 1 == 7 && extend 2 == 8 && extend 3 == 8 &&
      readyAfter flat 3 noWait id busy noWait noWait id noWait calm 0 0 0 1 == 4)
    "new work prolongs a loss interval, while later FIFO arrivals stay behind the packet"
  let storm := stormRelease busy (queueWait 5) (queueWait 9) 2
  check (readyAfter flat 2 noWait storm noWait noWait noWait id noWait calm 0 0 0 1 == 7 &&
      readyAfter flat 2 noWait storm noWait (queueWait 9) noWait id noWait calm 0 0 0 1 == 9)
    "recheck storm overlap on the shifted channel before clearing the link outage"

/-- The fallback completes first. A single block from the primary
window must not suffice. Ties at all three boundaries stay late. -/
private def testRequestMiss (check : Bool → String → IO Unit) : IO Unit := do
  let q : Requests Float := (some ⟨(0,1),0⟩, some ⟨(2,2),0⟩)
  let atTime (t e : Float) := requestMiss q
    (fun b => if b == 0 then some 0 else if b == 1 then none else some t)
    (fun b => if b == 0 then 0 else e) 1 2 3
  check ((atTime 0.5 0).isNone && atTime 1 1 == some (true,.withinBlock) &&
    atTime 2 0 == some (false,.withinHorizon) && atTime 3 1 == some (true,.beyond))
    "count a callback once, including a fallback and strict receipt ties"
  let missing := requestMiss q (fun _ => none) (fun _ => 0) (1 : Float) 2 3
  check (missing == some (false,.beyond))
    "absence at the drain is not evidence that timely delivery was physically impossible"

private def testRecoveryPrices (check : Bool → String → IO Unit) : IO Unit := do
  -- The first eligible slot is 8. Backing up 4.5 periods leaves
  -- slot 4 less half a maximum period. Rounding away the half period
  -- would overprice a crossing on the slow final interval.
  let out := fun k : Nat => if k < 4 then k.toFloat else k.toFloat / 2 + 2
  let backed := clockAdvanceDelay 1 0.8 6 2 0 out 8
  check (backed == 3.5 && backed > advanceDelay 1 0.8 6 2 0 &&
      backed ≤ out 3 + 0.5 && out 4 > out 3 + 0.5 &&
      clockAdvanceDelay 1 1 2 7 0 out 2 == out 0)
    "the observed output timeline must retain the fractional and interrupted periods"
  let usable := fun n : Nat => (floats [0,1,6,6,7,13])[n]!
  let (byInterval,peak,_) ← IO.ofExcept (intervalPrices (floats [0,0,0,0,0,0])
    usable (·.toFloat) (fun _ => 0) 1 1 1 0 3 2
    (fun m n t => clockAdvanceDelay 1 1 (usable m) (m-n).toFloat t (·.toFloat) (natFloor (usable m))))
  check (peak == 3 && (Array.range 6).map (byInterval[·]!) == #[0,6,3,0,2,1])
    "adjacent groups reuse the budget, nested intervals share it"
  -- Both earlier frames inherit a delay of four. A price cap of
  -- one needs only one quarter of the miss budget per frame.
  let release (n : Nat) := if n == 2 then 8.0 else n.toFloat
  let back (m n : Nat) (t : Float) :=
    clockAdvanceDelay 1 1 (release m) (m-n).toFloat t (·.toFloat) (natFloor (release m))
  let purchase ← IO.ofExcept (rankedAdvance (floats [0,0,0]) release (·.toFloat)
    (fun _ => 0) 1 1 1 0 1 back 3 4 1 0 0 1 4)
  check (purchase.grid == 5.5 && purchase.width == 0.25 && budgetBin 1 4 0.25 == 1 &&
      budgetBin 1 4 0.26 == 2 && budgetBin 1 4 1 == 4 &&
      (IntervalLoad.add ⟨1,2,0.25,0.25⟩ 0 2 0.25 0.25 matches .error _))
    "a capped price can release unused budget but nested shares still add"
  -- Spending 1/4 unlocks a price of two. At either endpoint the value
  -- is four. At the threshold the original cap of one pays 4.75 and
  -- the remaining money permits a cap of 3.75/3, giving five.
  let scan ← IO.ofExcept (priceThresholds (floats [0]) (floats [2]) (floats [0,1])
    (floats [0.25]) 3 4 1 0 0 1 1 1)
  let bad := priceThresholds (floats [0]) (floats [2]) (floats [0,2])
    (floats [0.25]) 3 4 1 0 0 1 1 1
  check (scan.grid == 4 && scan.threshold == 4.75 && scan.repriced == 5 && (bad matches .error _))
    "use the true load between grid points, rerank, and reject a duplicated receipt"
  let tied ← IO.ofExcept (priceThresholds (floats [0,0]) (floats [2,2]) (floats [0,2])
    (floats [0.25,0.25]) 3 4 1 0 0.5 1 1 1)
  check (tied.grid == 4.5 && tied.threshold == 5.25 && tied.repriced == 5.625)
    "one budget unlocks both tied offers before pricing a fractional deficit"
  check (jointAdvancePrice (2 : Float) 1 0 1 0 3 2 == 5.75 &&
      jointAdvancePrice (3 : Float) 1 0 1 0 3 3 == 8.5 &&
      jointAdvancePrice (2 : Float) 1 0 0 0 3 2 == 0)
    "each nonreference speaker may trade latency against sync exactly once"
  let (common,load,_) ← IO.ofExcept (intervalPrices (floats [0,0])
    (fun n => if n == 0 then 0 else 6) (·.toFloat) (fun _ => 0) 1 1 1 0 4 2
    (fun m n t => clockAdvanceDelay 1 1 6 (m-n).toFloat t (·.toFloat) 6) (some (2,1)))
  check (load == 4 && common[1]! == 5.75)
    "two speakers share one reference miss charge"
  -- Each paid constraint earns 2*3 - 1/4 at a cost of two.
  -- A half-frame deficit costs 5.75/2 once. If both constraints
  -- select the same frame the second purchase must be declined.
  let refs (same : Bool) := distinctDeadlines 1 (floats [0,0,0]) (floats [1,1]) (floats [0,0])
    (·.toFloat) (fun _ => 0) (fun _ n => if n == 2 then 10 else 0)
    (fun i _ n _ => if n == (if same then 1 else 1-i) then 3 else 0)
    1 1 1 3 20 1 0 1 0.5 6
  let separate ← IO.ofExcept (refs false)
  let duplicate ← IO.ofExcept (refs true)
  check (separate == (44.625,44.625) && duplicate == (38.875,40.875))
    "allow overlapping intervals on distinct speakers, count one common frame only once"
  let (past,q) ← IO.ofExcept (recoveryPrices 5 (fun n => if n == 0 then 2 else 0)
    (fun n => if n == 0 then 0 else 10) (·.toFloat) (fun _ => 0) 1 1 1 1 0 2)
  check (q == 3 && (Array.range 5).map (past[·]!) == #[2,2,8,7,0])
    "recovery intervals [1,2) and [1,3) put two shares on frame 1 and one on frame 2"
  let delayCheck (time : Float) := recoveryPrices 3 (fun _ => 0)
    (fun n => if n == 0 then 0 else 10) (·.toFloat) (fun _ => 0) 1 1 1 1 0 2
    {first := floats [0,0,time], ground := ByteArray.mk #[0,0,1]}
  check ((delayCheck 8 matches .ok _) && (delayCheck 7 matches .error _))
    "one omitted frame can pay for only one period of early recovery"
  -- A delay of seven at frame two gives 2*7 less the pair discount
  -- 1/4. The previous hole carries both units of slope, exactly once.
  let pairedCheck (time : Float) := recoveryPrices 3 (fun _ => 0)
    (fun n => if n == 0 then 0 else 10) (·.toFloat) (fun _ => 0) 1 1 1 1 0 2
    (joint := some ⟨2,1,fun m => if m == 1 then
      {first := floats [0,0,time], ground := ByteArray.mk #[0,0,1]} else {}⟩)
  let (paired,load) ← IO.ofExcept (pairedCheck 8)
  check (load == 2 && paired[1]! == 2 && paired[2]! == 13.75 && (pairedCheck 7 matches .error _))
    "price the reference at the start of a joint recovery interval and reject early playback"
  let (declined,fee) ← IO.ofExcept (recoveryPrices 3 (fun n => if n == 1 then 2 else 1)
    (fun n => if n == 0 then 0 else 10) (·.toFloat) (fun _ => 0) 1 1 1 1 0 2
    (joint := some ⟨2,1,fun _ => {}⟩))
  check (fee == 0 && (Array.range 3).map (declined[·]!) == #[1,2,1])
    "decline a one-unit capped gain when it requires two units for a skipped frame"
  let (restart,z) ← IO.ofExcept (recoveryPrices 4 (fun _ => 0)
    (fun n => if n < 2 then 5 else 10) (·.toFloat) (fun _ => 0) 1 1 1 1 0 2)
  check (z == 2 && (Array.range 4).map (restart[·]!) == #[1,3,1,6])
    "a later spike must reset shares without charging the prior group"
  let load : IntervalLoad := ⟨3,5,3,3⟩
  check ((load.add 2 5 1 3 matches .error _) && (load.add 2 4 1 3 matches .error _) &&
    (load.add 2 3 3 3 matches .ok _)) "reject overspending and overlapping deadline groups"

private def testPaidJump (check : Bool → String → IO Unit) (close : Float → Float → Bool)
    (cfg : AlgConfig (Fin 3) 2 Float) (p : DerivedParams Float) : IO Unit := do
  let slow := {p with
    syncErrGate := 1
    knobs := {p.knobs with
      latGrid := 4, ermWindow := 2, ermRoundDur := 1, speedBound := 0.25, lqrGateFrac := 0.5}
    weights := {p.weights with latency := 2, tracking := 4, missed := 1}}
  let prior : List (Fin 2 × Float) := [(0,0.25),(1,0.75)]
  let boundary : AlgState (Fin 3) 2 Float :=
    { AlgState.init slow.knobs.latGrid with capRef := some (0,0,0), levels := [(0,1)] }
  let timed := {slow with syncErrGate := 0.25}
  let span := bridgeLimit cfg timed
  check (close span (0.25 + (1/999 + 0.25)/cfg.rate))
    "the adjacent playback limit includes both the timing gate and clock drift"
  let worst := timerRegrets (3 : Float) 1 3
  let tie := timerRegrets (1 : Float) 3 1
  check (worst == (5,0) && preferProposal worst && timerKeepGap worst == 5 &&
      tie == (1,1) && !preferProposal tie && timerKeepGap tie == 0 &&
      timerRegrets (-3 : Float) 3 1 == (0,5))
    "pace credit can reverse a small forecast margin, preserving the incumbent on ties"
  let gap (state : AlgState (Fin 3) 2 Float) (origin : Float) :=
    Unisono.Solutions.Tight.switchGuardGap cfg timed cfg.sender state 0 origin 0
  check (!gap boundary 0.125 && gap boundary 0.5 && !gap boundary 0.875 &&
      !gap {boundary with capRef := none} 0.5 &&
      !gap {boundary with prevLevels := [(0,1)], levels := [(0,0)]} 0.5)
    "only the open interval between the two timing gates guarantees a mute"
  let fit := positionIn (K := Float) 2 6
  check (fit true (0,0) (0,2) == some 0 && fit true (3.5,4) (2,6) == some 3.5 &&
      fit true (6,8) (4,9) == none && fit false (6,6) (5,8) == some 6 &&
      fit false (6,6) (6,8) == none && fit true (0,10) (0,1) == none)
    "resampler endpoints, fractional intersections, empty spans and schedule ownership"
  let ctrl : Playout Float := ⟨0.25,1,4,0.25⟩
  let choose (bs : List (ServiceBand Float)) (k : Nat) :=
    (ServiceOffer.mk 6 bs).firstIn 0.25 ctrl (some (0,0,0,0)) k
  check (choose [⟨0,10,none⟩] 1 == some 0.875 &&
      choose [⟨1.125,2,none⟩] 1 == some 1.125 && choose [⟨1.25,2,none⟩] 1 == none &&
      choose [⟨1.25,3.99,none⟩,⟨4,5,some 4⟩,⟨6.1,7,none⟩] 4 == none &&
      choose [⟨6,6,none⟩] 4 == some 6 &&
      choose [⟨6,6,none⟩,⟨4,4,none⟩] 4 == some 4 && choose [] 4 == none)
    "pace change, lag, exclusive switch, jump balance and unordered cache intervals"
  let lastOut : Option (Nat × Float) := some (0,0)
  check (slotMisses lastOut 4 (some 4.999) == 0 && slotMisses lastOut 4 (some 5) == 1 &&
      serviceChoice lastOut 4 (some 5) == some 5 && serviceChoice lastOut 4 (some 6) == none &&
      serviceChoice none 4 (some (6 : Float)) == some 6)
    "only skips beyond the three silent slots count, and a tie keeps the play"
  let (counter,valid) := PositionCounts.compareSlot {lastOutput := lastOut}
    (fun _ => ⟨6,[⟨6,6,none⟩]⟩) 0.25 ctrl (some (2,4,0,0)) 4 none
  check (valid && counter.information == 1 && counter.skipOnly == 1 && counter.saveMute == 0)
    "an erased command at slot two can hide the extra cost of a jump from slot zero"
  let rise := fun r : Fin 2 => if r == 0 then 0.75 else 0.25
  -- Over a one-second round, roughness weight rate/2 gives q = 8*rate.
  -- Marginal refill and pace costs agree at 1/16 second, inside 1/8.
  let stiff := {slow with weights := {slow.weights with roughness := cfg.rate/2}}
  let motion := pacedFill cfg stiff 0.5
  let levels : List (Fin 2 × Float) := [(0,0.75),(1,0.25)]
  check (motion.step == 1/16 && close (refillCredit cfg stiff 0.5) (cfg.rate/32) &&
    close (paceCredit cfg stiff prior levels) (cfg.rate/64) &&
    refillCredit cfg stiff (-1) == 0 && paceCredit cfg stiff [] levels == 0 &&
    motion.gain (1/8) < motion.gain motion.step &&
    paceOpportunity (10 : Float) (-3) 1 5 == 1 && paceOpportunity (10 : Float) (-3) 5 1 == 0 &&
    paceOpportunity (10 : Float) 1 5 5 == 1 && paceOpportunity (10 : Float) 9 0 5 == 10)
    "only extra credit on the alternative can overturn a negative margin"
  let price := retentionPrice cfg slow prior rise
  -- Residuals 3/8 and 1/4 cost 33/16. The first omitted residual
  -- is 1/8. Its integrated price is 7/48, below the discrete 5/16.
  let extra := beyondWindow cfg slow 0.5
  let wide := {slow with syncErrGate := 2}
  check (discountRoom wide == 0.25 && close (beyondWindow cfg wide 0.75) extra &&
      beyondWindow cfg wide 0.5 == 0 && extra > 0)
    "apply the available smooth refill discount once to the residual price"
  check (close extra (7/48) && extra < 5/16 && beyondWindow cfg slow 0.375 == 0 &&
      carryTail (1 : Float) 1 0 1 3 == 1 && carryTail (1 : Float) 0 0 0 3 == 0 &&
      carryTail (1 : Float) 0 1 0 3 == 1 && carryTail (1 : Float) 1 0 0 0 == 0 &&
      -- Starting one decision too early exceeds the entire discrete remainder.
      5/16 < carryTail (cfg.rate : Float) 2 4 0.125 0.25)
    "charge from the first omitted decision and cap a stalled or expensive descent"
  let smooth := fun r : Fin 2 => if r == 0 then 0.5 else 0.75
  let q := Float.exp (-(decisionRenewalRate : Float) * slow.knobs.ermRoundDur)
  let total := (2.0625 + extra)/2
  check (close (drainBill cfg slow 0.5) (2*total) &&
      close (retentionCenter (2*total)) total && retentionCenter (0 : Float) == 0)
    "a full drain and immediate absorption give equal and opposite midpoint errors"
  let stored := {boundary with levels := prior}
  let higher := {boundary with levels := levels}
  check (close (timerCarryRadius cfg slow stored higher prior) (price/2) &&
      close (timerCarryRadius cfg slow stored stored levels) (price/2) &&
      timerCarryRadius cfg slow stored higher levels == 0 &&
      timerCarryRadius cfg p stored stored levels == 0)
    "identical changes cancel and reversing the commands preserves the per-speaker radius"
  let reduced := cfg.rate / 2 + price
  let half := (total - price)/2
  check (0 < price && price < total && close price ((1-q)*total) &&
      close (price + q*price + q*q*total) total && !close (price + q*price) total &&
      retentionCredit cfg slow prior rise reduced == 0 &&
      close (retentionCredit cfg slow prior rise (reduced + half)) half &&
      close (retentionCredit cfg slow prior rise (reduced + total)) (total - price) &&
      retentionCredit cfg slow [] rise (reduced + total) == 0)
    "recover the reserve with the terminal balance and cap the credit at the forecast gain"
  let unitPrice := slow.weights.missed * cfg.rate
  let creditRate := unitPrice / slow.knobs.ermRoundDur
  check (0 < unitPrice && fillCredit cfg slow 1 1 0 0 creditRate == 0 &&
      close (fillCredit cfg slow 1 0.5 0 0 creditRate) (unitPrice/2) &&
      close (fillCredit cfg slow 2 0.5 0 0 creditRate) unitPrice)
    "a binding delay balance can absorb all, some or none of a one-round saving"
  -- A common additive forecast error cannot reverse a local choice.
  let zero := fun _ : Fin 2 => (0 : Float)
  -- With a frozen first speaker at 1, clipping the free solution (0,0)
  -- gives (1,0), costing 6 at anchor 1/4. Moving the second speaker
  -- to 1 costs just 2. Without sync pressure it should stay at zero.
  let locked := {slow with
    knobs := {slow.knobs with latGrid := 2, maxLat := 1, speedBound := 0}
    weights := {slow.weights with sync := 8, latency := 1, tracking := 0}}
  let rows := fun _ : Fin 2 => [0.0,0.0,0.0]
  let previous : List (Fin 2 × Float) := [(0,1),(1,0)]
  let free := chooseTableLevels cfg locked rows 0
  let clipped := projectOffer cfg locked previous free
  let reachable := chooseReachable cfg locked previous rows 0
  let separate := chooseReachable cfg {locked with weights := {locked.weights with sync := 0}}
    previous rows 0
  let cost := evalBayesErmScore cfg locked rows 0
  check (cost free == 0 && cost (chooseReachable cfg locked [] rows 0) == 0 &&
      cost clipped == 6 && cost reachable == 2 && reachable 0 == 1 && reachable 1 == 1 &&
      separate 0 == 1 && separate 1 == 0)
    "reoptimize the common anchor after a peer hits its descent limit"
  -- Pure projection error costs four, even with perfectly known arrivals.
  -- A mass moved only before the starting point cannot help by waiting.
  let earlier : List Float := [1,0,0]
  let laterOnly : List Float := [1,1,0]
  let pen := locked.weights.missed * cfg.rate
  check ((waitingCost cfg locked previous rows rows 0 free).bound == 4 &&
      (waitingCost cfg locked [] rows rows 0 free).bound == 0 &&
      waitingPeak cfg locked earlier [0,0,0] 1 == 0 &&
      waitingPeak cfg locked earlier laterOnly 1 == pen &&
      waitingPeak cfg locked laterOnly earlier 1 == 0 &&
      waitingPeak cfg locked [0,0,0] laterOnly 2 == 0 &&
      pricedPeak cfg locked laterOnly 0 0 == pen - 1 &&
      pricedPeak cfg {locked with weights := {locked.weights with latency := pen}} laterOnly 0 0 == 0)
    "charge only underpredicted rescues above the applied forecast and account for projection"
  -- One speaker needs the full second. The other can start now.
  -- A common cap pays for both. Independent caps pay for only one.
  let uncoupled := {locked with weights := {locked.weights with sync := 0}}
  let track := {uncoupled with weights := {uncoupled.weights with tracking := 1, latency := 0}}
  let table := (List.finRange 2).map rows
  let fit (w : Float) := fitLater cfg track [⟨1,0,table⟩,⟨w,1,table⟩] zero
  -- A target of 1/2 favors the 1/4 grid point, but 3/4 favors 1.
  check (cost (chooseLater cfg locked rows 0 clipped) == 2 &&
      (fit 1) 0 == 0.25 && (fit 3) 0 == 1 && (fit 0) 0 == 0 &&
      fitLater cfg track [] clipped 0 == 1 && fitLater cfg track [⟨0,1,table⟩] zero 0 == 0)
    "respect shared sync, block exposure, and absent evidence on the upward grid"
  let uneven := fun r : Fin 2 => if r == 0 then [1.0,1.0,0.0] else [0.0,0.0,0.0]
  let high := fun _ : Fin 2 => (1 : Float)
  let full : List (Fin 2 × Float) := [(0,1),(1,1)]
  let per := capMinima cfg uncoupled [] high high uneven 0
  let joint := menuMinimum uncoupled [] high high 0 (fun _ => 0)
    (evalBayesErmScore cfg uncoupled uneven 0)
  let held := capMinima cfg {uncoupled with weights := {uncoupled.weights with missed := 0}}
    full high high rows 0
  let blocked := capMinima cfg uncoupled full high high rows 0
  let capped := capMinima cfg uncoupled [] zero zero uneven 0
  let retained := capMinima cfg uncoupled [] zero (fun r => if r == 0 then 1 else 0) uneven 0
  check (joint == 2 && per.independent == 1 && per.ceiling == 1 &&
      held.independent == 2 && held.ceiling == 0 &&
      blocked.independent == 2 && blocked.ceiling == 2 &&
      capped.ceiling > per.ceiling && retained.independent == 1 && retained.ceiling == 1)
    "separate shared caps, old endpoints and forecast ceilings while retaining the incumbent and limiter"
  let only := menuLoss cfg slow 0 [] zero zero zero (fun _ => 7) (fun _ => 11) 0 ⟨9,9⟩ 3 3
  let testMenu := menuMinimum slow [] zero (fun _ => 1)
  check (only.regret == 0 && only.search == 8 && only.descent == 0 && only.beforeMargin == 0 &&
      only.score 3 only.regret == 11 &&
      testMenu 0 (fun _ => 2) (fun x => x 0) == 1 &&
      testMenu 3 (fun _ => 2) (fun x => x 0) == 2)
    "separate unreachable offers from forecast error and retain the incumbent fee"
  check (selectedFee (0 : Float) 2 3 == 2 && selectedFee (1 : Float) 2 3 == 3 &&
      offerExcess (7 : Float) 3 2 3 4 == 1 && offerExcess (7 : Float) 3 2 5 4 == 3)
    "transfer the winning fee once, preserving either sign of the stored score change"
  check (drainStep slow == 0.125 && close (retentionReserve cfg slow prior rise) total &&
      paidRetention cfg slow prior rise == price && paidRetention cfg slow [] rise == 0 &&
      retentionPrice cfg slow prior smooth > 0 && paidRetention cfg slow prior smooth == 0 &&
      retentionPrice cfg slow prior (fun _ => 0.375) == 0 &&
      retentionPrice cfg slow prior (fun _ => 0) == 0 &&
      close (retentionPrice cfg {slow with knobs := {slow.knobs with speedBound := 0}} prior rise)
        ((1-q)*(4 + cfg.rate)/2) &&
      retentionPrice cfg p prior rise == 0 &&
      jumpThreshold cfg slow prior rise == cfg.rate / 2 + price &&
      acceptedPrice (jumpThreshold cfg slow prior rise) (cfg.rate / 2 + price/2) == 0 &&
      acceptedPrice (cfg.rate / 2) (cfg.rate / 2 + price/2) > 0)
    "price only future retained delay and reject a rise that can pay only for filling"
  let old : List (Fin 2 × Float) := [(0,0),(1,0)]
  let best := fun _ : Fin 2 => 1.0
  let unit := cfg.rate / p.knobs.ermRoundDur
  let score := fun lv : Fin 2 → Float =>
    if lv 0 < 0.25 then 3*unit else if lv 0 < 1 then unit else 0
  let pick := refineLevels cfg p 0 old best best score
  let threshold := jumpThreshold cfg p old best
  let trace := jumpTrace cfg p old best
  let zero := (0 : Float)
  check (trace threshold == s!"largeProposal=true gridGain={threshold} jumpThreshold={threshold} holdCharge={threshold} jumpPrice={zero}" &&
      trace (3*unit) == s!"largeProposal=true gridGain={3*unit} jumpThreshold={threshold} holdCharge={zero} jumpPrice={threshold}" &&
      (trace (-unit)).endsWith s!"holdCharge={zero} jumpPrice={zero}" &&
      (jumpTrace cfg p old (previousGrid p old) 0).startsWith "largeProposal=false ")
    "trace the proposal threshold even for ties and holds, and distinguish a smooth step"
  check (close threshold (2*unit) && threshold < score (previousGrid p old) - score best &&
      pick.1 0 == 0.25 && pick.1 1 == 0.25 && close pick.2 (unit / 2) &&
      acceptedPrice threshold threshold == 0 && acceptedPrice threshold (3*unit) == threshold &&
      score best < score pick.1 && score pick.1 + capPrice cfg p 0 old pick.1 < score best + threshold)
    "an accepted full rise can lose to a shorter refill even when it has the best unpriced forecast"

  let silence := 2 * p.weights.missed * cfg.rate
  let stalled (cost gain : Float) (lv : Fin 2 → Float) :=
    if lv 0 < 1 then cost else cost - gain
  let full := capPrice cfg p 0 old best
  let offer := offerPrice cfg p 0 old best (stalled silence threshold) best
  let saving := (full + offer) / 2
  let frozen := stalled silence saving
  let base := previousGrid p old
  let replay := refineLevels cfg p 0 old best base frozen
  let deferred := fillShortfall (largeStepPrice cfg p 0 old best) (paidRetention cfg p old best) offer
  check (offer < saving && saving < full && recoveryOffer cfg p old best frozen &&
      !recoveryOffer cfg p [] best frozen && !recoveryOffer cfg p old best (stalled silence 0) &&
      !recoveryOffer cfg p old best (stalled (silence/2) saving) &&
      !recoveryOffer cfg p old best (stalled silence (2*threshold)) &&
      replay.1 0 == 1 && replay.1 1 == 1 && close replay.2 (saving-offer) &&
      deferred > 0 && close (offer + deferred) full && offer + deferred/2 < full)
    "keep the single-round price with abrupt descent unless the stream stalls"
  let slowFee := recoveryMotion cfg slow old best
  let gain := (slowFee + capPrice cfg slow 0 old best) / 2
  let live := stalled (3*silence/4) gain
  let livePick := refineLevels cfg slow 0 old best base live
  check (!allowDownwardJump cfg slow && live base < silence && live best > 0 &&
      slowFee < gain && gain < transitionPrice cfg slow old best &&
      !recoveryOffer cfg slow old best live && livePick.1 0 == 0 && livePick.2 == 0)
    "keep playing when the proposed fee cannot cover the immediate audio fill"
  let covered := fundedFee cfg slow old false best
  let large := stalled (3*silence/4) (capPrice cfg slow 0 old best + unit)
  check (close covered (transitionPrice cfg slow old best) &&
      recoveryOffer cfg slow old best large &&
      close (offerPrice cfg slow 0 old best large best) covered)
    "keep fully funded offers available after the full jump also becomes affordable"
  let lasting := {slow with knobs := {slow.knobs with
    speedBound := 0, ermRoundDur := 1 / (decisionRenewalRate : Float)}}
  let retained := recoveryMotion cfg lasting old best
  let enough := (retained + capPrice cfg lasting 0 old best) / 2
  let viable := stalled (3*silence/4) enough
  let funded := refineLevels cfg lasting 0 old best base viable
  check (!allowDownwardJump cfg lasting && retained < enough && viable best > 0 &&
      transitionPrice cfg lasting old best ≤ retained &&
      recoveryOffer cfg lasting old best viable &&
      !recoveryOffer cfg lasting old best (stalled retained retained) &&
      funded.1 0 == 1 && funded.1 1 == 1 && close funded.2 (enough - retained))
    "recover in a working group only with full immediate funding and a strict projected gain"
  -- A cap that only ties silence after fees cannot defer a fill.
  let tie := stalled (silence + saving - offer) saving
  let held := refineLevels cfg p 0 old best base tie
  let expensive := stalled (silence + saving) saving
  check (groupSilence cfg p == silence && recoveryOffer cfg p old best tie &&
      close (tie best + offer) silence && offerPrice cfg p 0 old best tie best == full &&
      offerPrice cfg p 0 old best expensive best == full &&
      held.1 0 == 0 && held.2 == 0 && minimumOffer cfg p 0 old best base tie == tie base)
    "keep the incumbent and its zero fee when the discounted cap only ties silence"
  -- In the gradual branch the guard binds at the intermediate cap.
  -- Its positive carry must be paid even after spreading the fill.
  let mid := cappedLevels slow old best 3
  let guard := 2 * cfg.rate * slow.knobs.speedBound
  let carry := paidRetention cfg slow old mid
  let posted := largeStepPrice cfg slow 0 old mid
  let midFee := recoveryMotion cfg slow old mid
  let topFee := recoveryMotion cfg slow old best
  let forecast := fun lv : Fin 2 → Float =>
    if lv 0 < mid 0 then silence else if lv 0 < 1 then silence/2 else silence/2 - (topFee-midFee)/2
  let win := refineLevels cfg slow 0 old best base forecast
  let charge := offerPrice cfg slow 0 old best forecast win.1
  let result := menuLoss cfg slow 0 old best base win.1 forecast (fun _ => silence)
    charge ⟨silence,silence⟩ silence silence
  check (carry > 0 && guard < posted && retentionShare slow * posted < guard &&
      close midFee (guard + carry) && topFee > midFee && win.1 0 == mid 0 && win.1 1 == mid 1 &&
      win.2 > 0 && charge == midFee && close (fillShortfall posted carry charge) (posted - guard) &&
      close result.regret charge && close result.priceShift (-charge))
    "recover at a shorter cap, retain the speed and carry charges, and restore only unpaid fill"

private def testSplitCredit (check : Bool → String → IO Unit) (close : Float → Float → Bool)
    (pi bMax hostTilt : Float) (pairs : Nat) : IO Unit := do
  let z := Float.sqrt (2 / pi)
  let signOnly := (forcedMuteProbUpper pi bMax pairs + forcedMuteProbUpper pi (2*bMax) pairs)/2
  check (close (forwardTailUpper pi 0 z pairs) 1 &&
      close (forwardTailUpper pi bMax 0 pairs) signOnly &&
      forwardTailUpper pi bMax z pairs < signOnly && signOnly < forcedMuteProbUpper pi bMax pairs)
    "forward propagation uses split symmetry and a separate Gaussian tail on short round trips"
  let firstZ := hostTilt / (2 * Float.sqrt 2)
  let v := (7/5 : Float)^2 + (14/25 : Float)^2 + (3/10 : Float)^2
  let budget := splitOddsBudget pi pairs
  let lower := admittedRttMeanLower pi bMax pairs
  let credit := splitCredit pi bMax pairs
  let adjusted := adjustedSplitBudget pi bMax pairs
  let a := shortRttRefund pi bMax pairs
  -- At the single-endpoint median the marginal probability is 1/2.
  -- With one subdivision the first squared increment is 1/4.
  check (0.25 < bothRttLower pi 0.001 pairs && bothRttLower pi 0.001 pairs < 0.5 &&
      close (shortRttSum pi 0.002 1 1) (bothRttLower pi 0.001 1 / 4) &&
      1/16 < shortRttSum pi 0.002 1 1 && shortRttSum pi 0.002 1 1 < 1/8 &&
      shortRttRefund pi bMax 0 == 0 && shortRttRefund pi 0 pairs == 0 &&
      0 < a && a < 1 && close adjusted (budget-a) &&
      0 < adjusted && credit > meanSplitCredit pi bMax pairs &&
      !close (credit / meanSplitCredit pi bMax pairs) 1)
    "both endpoint scores are required and the zero-resolution credit is unchanged"
  check (close firstOrderZ firstZ && !close firstOrderZ (2 * firstZ) &&
      close budget (1 + Float.exp (-6/5 + v/2) * centralCdfUpper pi firstZ pairs) &&
      admittedRttMeanLower pi 0 pairs == 0 && admittedRttMeanLower pi 0.001 pairs == 0 &&
      lower > 0 && credit > 0 && splitCreditSlope (0 : Float) == 0 &&
      close (credit * adjusted) (splitCreditSlope 0.9 * lower^2) &&
      close (staticOffsetSqUpper pi bMax pairs + credit)
        (splitMomentCap 0.9 * truncatedRttSqUpper pi bMax pairs))
    "the split credit uses the first moment tilt and vanishes without an admitted mean"

private def testFirstProbe (cfg : AlgConfig (Fin 3) 2 Float) (p : DerivedParams Float)
    (line : Timeline) (hole : Held) : IO Unit := do
  let check (ok : Bool) (name : String) := unless ok do throw (IO.userError name)
  let missing := fun n : Nat => n != 8
  let band (x y : Float) : ServiceBand Float := ⟨x,y,none⟩
  let test : ServiceOffer Float := ⟨5,[band 4 6]⟩
  let past := some ((1,4) : Float × Float)
  -- At slot 2, refilling half a frame per slot gives exactly the
  -- required left endpoint. Raising the old position can block entry.
  check (test.covers 1 1.5 2 past && !test.covers 1 1.25 2 past &&
      test.covers 1 1.5 2 (some (1,5)) && !test.covers 1 1.5 2 (some (1,5.25)) &&
      !({test with bands := [band 4 4,band 5 6]}).covers 1 1.5 2 past &&
      !({test with bands := [⟨4,5,some 5⟩]}).covers 1 1.5 2 past)
    "a restart needs both reachable endpoints, no cache hole and the correct switch side"
  let first : ServiceScan Float := {}
  let a := first.step 0 0 0 ⟨0,[band 0 0]⟩
  let b := a.step 0 0 1 ⟨1,[band 1 1]⟩
  let c := b.step 0 0 2 ⟨2,[band 2 2]⟩
  let e := c.step 0 0 3 ⟨3,[band 3 3]⟩
  check (a.count == 1 && b.count == 2 && c.count == 3 && e.count == 4 &&
      e.start == 4 && c.reach == some (0,2))
    "each forced output counts even when consecutive slots have zero speed tolerance"
  let init := first.step 0.25 0 0 ⟨5,[band 0 10]⟩
  let next := init.step 0.25 0 1 ⟨6,[band 5.75 6.25]⟩
  let narrow := init.step 0.25 0 1 ⟨6,[band 5.76 6.25]⟩
  let retry := narrow.step 0.25 0 2 ⟨7,[band 7 7]⟩
  check (init.reach == some (5,5) && next.count == 2 && narrow.count == 1 &&
      narrow.past == init.seen && retry.count == 2 && retry.start == 3)
    "a narrow band can miss the slowest adjacent step but admit a later restart"
  -- At unit gain the target is reached unless clipped. With a gap,
  -- a previous high position can still force the full monotone step.
  let past : PaceEnvelope Float := ⟨some (3,10),some 10⟩
  let blocked : ServiceOffer Float := ⟨6,[band 4 11]⟩
  let permits := fun x : Float => blocked.containsRange (x,x)
  let ctrl : Playout Float := ⟨1,0,0,0⟩
  check (!past.forces 0.25 1 blocked && ({past with older := none}).forces 0.25 1 blocked &&
      (playSampleStep 0.25 ctrl permits 6 (some (0,10,0,0)) 2).2 == none &&
      past.forces 0.25 1 ⟨6,[band 4 11.25]⟩)
    "discarding an older command can falsely certify an impossible restart"
  let mut env : PaceEnvelope Float := {}
  for i in [:32] do
    let x := 5 + i.toFloat
    let candidate : ServiceOffer Float := ⟨x,[band (x-1) (x+1)]⟩
    check (env.forces 0.25 0.5 candidate && !env.forces 0.25 0 candidate &&
        PaceEnvelope.radius (0.25 : Float) 0 == 0)
      "nominal targets with four radii of slack must admit every regulated step"
    env := env.advance 0.25 0.5 candidate
  -- At unit gain with zero speed freedom, reducing the buffer by
  -- three frames first blocks the adjacent step. Only the second
  -- attempt after the gap can reach the new guard. Spend the reserve
  -- once, then repeat with the same target change and an empty reserve.
  let point (t : Float) : ServiceOffer Float := ⟨t,[band t t]⟩
  -- At high speed freedom the minimum restart after one mute
  -- dominates two slow steps. Dropping the old offer gives a false play.
  let e := OfferCone.add none 0.5 1 (point 10)
  let holeOffer : ServiceOffer Float := ⟨0,[]⟩
  let late : ServiceOffer Float := ⟨11,[band 10 11.5]⟩
  let moved := OfferCone.add e 0.5 1 holeOffer
  check (OfferCone.slow (0.5 : Float) == 0.75 && moved == some (11.5,10.75) &&
      OfferCone.forces moved 0.5 1 late && !OfferCone.forces moved 0.5 1 (point 11) &&
      OfferCone.forces none 0.5 1 (point 11) &&
      !OfferCone.forces moved 0.5 1 ⟨11,[⟨10,12,some 11.5⟩]⟩)
    "the two-slot restart must fit below the strict switch cut"
  -- Discarding the previous window without charging for it can
  -- create a spurious play. The upper endpoint moves by 0.75 + 0.125.
  let initial : OfferCone.Window Float := ⟨(10,10),none⟩
  let (dropped,fee) := initial.advance 0.5 1 0.125 holeOffer (some 0)
  let (kept,noFee) := initial.advance 0.5 1 0.125 holeOffer none
  check (fee == 10.875 && noFee == 0 && kept.bounds == (11.375,10.875) &&
    OfferCone.forces (some dropped.bounds) 0.5 1 (point 1) &&
    !OfferCone.forces moved 0.5 1 (point 1) &&
    OfferCone.opening 0.125 dropped.bounds moved == fee &&
    OfferCone.opening 0.125 kept.bounds moved == 0)
    "discarding an earlier offer must pay for the falsely certified slot"
  -- An empty request cannot clear the prior position. Replacing it
  -- with a guide near zero would make position 1 appear reachable.
  let saved := OfferCone.guideBand 0 (point 10) none none
  let shifted := OfferCone.guideBand 0 holeOffer saved (some (0,0))
  check (saved == some (10,10) && OfferCone.guideBand 0 holeOffer saved none == saved &&
    OfferCone.motionFee 0.5 0.125 (point 10) none saved == 0 &&
    OfferCone.forces shifted 0.5 1 (point 1) && !OfferCone.forces moved 0.5 1 (point 1) &&
    OfferCone.motionFee 0.5 0.125 holeOffer saved shifted == 10.875)
    "a change of reference must pay for a false positive after an empty request"
  check (OfferCone.follow 0 1 holeOffer (some 10) == some 11 &&
    OfferCone.follow 0 1 (point 14) (some 10) == some 13 &&
    OfferCone.guideBand 0 (point 14) saved (some (11,13)) == some (11,14) &&
    OfferCone.motionFee 0.5 0.125 (point 14) saved (some (14,14)) == 2.625)
    "a rising lower endpoint also incurs motion cost and the guide must include the new target"
  let outer := some (9.0,11.0)
  let (inner,firstFee) := OfferCone.fit 0.5 0.125 0 (point 10) none outer
  let loose := some (11.25,12.75)
  check (inner == saved && firstFee == 0 &&
    OfferCone.motionFee 0.5 0.125 holeOffer outer loose == 0.875 &&
    OfferCone.fit 0.5 0.125 0 holeOffer inner loose == (some (11.375,10.875),0))
    "motion of an unused reference edge must not consume any allowance"
  let (paidOnce,oneFee) := OfferCone.fit 0.5 0.125 0 holeOffer inner (some (12,13))
  let narrow := some (10.0,11.125)
  check (oneFee == 0.625 && paidOnce == some (12,10.25) &&
    (OfferCone.fit 0.5 0.125 0 holeOffer paidOnce narrow).2 == 0 &&
    (OfferCone.fit 0.5 0.125 0 holeOffer (some (12,10.875)) narrow).2 == 0.625 &&
    OfferCone.fit 0.5 0.125 0 (point 14) inner (some (12,14)) == (some (12,14),0.625))
    "one payment must cover both endpoints without discarding the new source"
  -- At u = 1/8 the slow step is 7/8. A held position needs only
  -- 1/4 before the next slow step to cover a restart of 9/8.
  let (relieved,delay) := OfferCone.recover 0.125 0.125 0 holeOffer saved (some (11,9.625))
  let exactGuard : ServiceOffer Float := ⟨11,[band 11 11.625]⟩
  check (delay == 1 && relieved == some (11.125,9.625) &&
      (OfferCone.recover 0.125 0.125 0 holeOffer saved (some (12,9.625))).2 == 8 &&
      OfferCone.recoveryTest 0.125 1 0.125 exactGuard saved &&
      !OfferCone.recoveryTest 0.125 1 0.125 {exactGuard with bands := [band 11 11.5]} saved &&
      OfferCone.forces saved 0.125 1 (point 11))
    "one slot repairs more lead than lag only if the guard has sufficient restart room"
  let (restored,paid) := kept.advance 0.5 1 0.125 (point 14) (some 0)
  check (restored.bounds == (14,14) && restored.recent.isNone && paid == 1.25 &&
    OfferCone.opening 0.125 restored.bounds (some (12.875,13)) == paid)
    "keep the recent target and charge the larger displacement only once"
  -- For small u a rejected target needs only 2u of the restart step.
  let skipped := OfferCone.add e 0.125 1 holeOffer
  check (OfferCone.rise (0.125 : Float) holeOffer == 0.25 && skipped == some (11.125,10.25) &&
      OfferCone.forces skipped 0.125 1 (point 11.125) &&
      !OfferCone.forces skipped 0.125 1 (point 11))
    "the upper endpoint must allow the minimum restart step without assuming two plays"
  let wide : ServiceOffer Float := ⟨8,[band 7 9]⟩
  let miss : ServiceOffer Float := ⟨8,[band 6 7]⟩
  check (OfferCone.source 0.25 wide == some (7.25,8.75) &&
      OfferCone.source 0.25 miss == some (5.75,7.25) &&
      OfferCone.forces none 0.25 0.5 wide && !OfferCone.forces none 0.25 0 wide &&
      OfferCone.add none 0.25 0.5 miss == none &&
      OfferCone.add none 0.25 0.5 wide == some (8,8) &&
      !OfferCone.forces (OfferCone.add (some (7,7)) 0.25 0.5 miss) 0.25 0.5 ⟨9,[band 8 10]⟩)
    "a rejected target leaves the whole guard as a possible position only after startup"
  let jump : Playout Float := ⟨1,0,3,0⟩
  let e0 := RestartReach.empty.advance 0 jump (point 10)
  -- The target falls in a hole. The ordinary step is still
  -- playable, and neither distant endpoint can become the next state.
  let splitGuard : ServiceOffer Float := ⟨12,[band 1 11,band 13 100]⟩
  let bounded := e0.advance 0 jump splitGuard
  let served := playSampleStep 0 jump (fun x => splitGuard.containsRange (x,x)) 12 (some (0,10,0,3)) 1
  check (served.2 == some 11 && bounded.adjacent == some 11 &&
      bounded.pace.past.any (fun b => b.2 == 12) && bounded.forces 0 jump ⟨13,[band 12 13]⟩ &&
      !bounded.forces 0 jump ⟨13,[band 12.25 13]⟩)
    "a missed target cannot move playback to an arbitrary cached position"
  let lagged := {jump with lagFrames := 4}
  let before := e0.advance 0 lagged holeOffer
  let early : ServiceOffer Float := ⟨12,[band 9 11]⟩
  let fallback := playSampleStep 0 lagged (fun x => early.containsRange (x,x)) 12 (some (0,10,0,3)) 2
  check (fallback.2 == some 11 && before.issueLow 0 0 lagged early ≤ 11 &&
      11 < before.issueLow 0 0 jump early &&
      OfferCone.credited 3 2 (9:Float) == 3 && OfferCone.credited 3 2 (0.5:Float) == 4.5)
    "a restart can use the configured lag, and recovery debt cannot consume certain commands"
  let waiting : RestartSeries Float := ⟨e0,1,0⟩
  let retry := waiting.step 0 jump (point 15) 2 false e0
  check (!e0.resolves 0 jump (point 14) 0 && !e0.resolves 0 jump (point 16) 1 &&
      retry.count == 1 && retry.start == 3 &&
      (waiting.step 0 jump (point 15) 2 true e0).count == 1 &&
      (retry.step 0 jump (point 14) 3 false e0).count == 1)
    "a retry can spend the elapsed steps once, even if a forced play ends the interval"
  let e1 := e0.advance 0 jump (point 14)
  let e2 := e1.advance 0 jump (point 15)
  let e3 := e2.advance 0 jump (point 19)
  let issue (t : Float) (k : Nat) (last : Option (PlayMemory Float)) :=
    playSampleStep 0 jump (fun x => x == t) t last k
  let start := issue 10 0 none
  let gap := issue 14 1 start.1
  let resumed := issue 15 2 gap.1
  let second := issue 20 4 (issue 19 3 resumed.1).1
  check (!e0.forces 0 jump (point 14) && gap.2 == none &&
      !e1.pace.forces 0 1 (point 15) && e1.forces 0 jump (point 15) &&
      resumed.2 == some 15 && resumed.1.any (fun m => m.2.2.2 == 0) &&
      !e3.forces 0 jump (point 20) && second.2 == none &&
      ({e3 with funded := 18}).forces 0 jump (point 20))
    "a restart needs enough jump room and cannot reuse the spent reserve"

  -- A retry can certify the current slot using the saved room from
  -- the beginning of the trial. Expiration must remove that claim.
  let b : Float × Float := (10,10)
  let trial := ((RetryWindow.initial 3).advance 0 jump (point 10) 3 0.5 b false).advance
    0 jump (point 14) 3 0.5 b false
  let expired := {trial with left := 0}
  let reset := trial.advance 0 jump (point 15) 3 0.5 b true
  check (trial.left == 1 && trial.candidate 0 jump (point 15) b &&
      !expired.candidate 0 jump (point 15) b && !reset.candidate 0 jump (point 15) b &&
      reset.reach.funded == 0 && reset.left == 3 && reset.reach.pace.past == some (8.5,11.5))
    "a finite retry claim expires or starts over without old jump savings"
  let owed := RetryWindow.remaining (0.125 : Float) 0 fee
  check (owed == 10.75 && RetryWindow.opening 0.125 owed == fee &&
      RetryWindow.remaining 0.125 owed 0 == 10.625 &&
      RetryWindow.opening (0.125 : Float) (RetryWindow.remaining 0.125 0.125 0) == 0)
    "a faulty anchor must be priced even if a new window starts immediately"
  check (!RetryWindow.confirmed true false owed && RetryWindow.confirmed true true owed &&
      RetryWindow.confirmed false true owed && RetryWindow.confirmed true false (0 : Float) &&
      !RetryWindow.confirmed false false (0 : Float))
    "positive debt removes only candidates lacking independent evidence"

  -- Two requests with no buffered frames cannot spend any jump room.
  -- The last position is still 10. A retry reaches 15 after the gap.
  let wait1 := e0.advance 0 jump ⟨14,[]⟩
  let wait2 := wait1.advance 0 jump ⟨15,[]⟩
  let missed1 := playSampleStep 0 jump (fun _ => false) 14 start.1 1
  let missed2 := playSampleStep 0 jump (fun _ => false) 15 missed1.1 2
  check (missed2.1 == start.1 && (issue 15 3 missed2.1).2 == some 15 &&
      !wait2.pace.forces 0 1 (point 15) && wait2.forces 0 jump (point 15) &&
      !({wait2 with funded := 10}).forces 0 jump (point 15))
    "withheld commands preserve the saved balance through a sequence of empty guards"
  let late := (({} : BlockClaims).add 1 0 false false).add 1 0 false true
  let lost := (late.add 1 1 true false).add 1 1 true false
  let repaired := lost.add 1 1 true true
  check (late.offered == 1 && late.gross == 1 && late.visible == 1 &&
      lost.offered == 2 && lost.gross == 2 && lost.visible == 1 &&
      repaired.gross == 2 && repaired.visible == 2 &&
      (late.add 1 1 false false).gross == 1)
    "repeated requests share one debit, late packets earn credit only on arrival"
  let m := (late.add 1 0 false false true).add 1 0 false false true
  check (m.mature == 1 && m.gross == 1 && late.mature == 0)
    "mature offers have their own per-block cap independent of visibility"
  let first := ({} : DirectAudit).record true 1 2 (some 2) none
  let second := first.record true 1 2 (some 3) (some 2)
  let both := second.record false 1 2 (some 2) (some 2)
  check (both.original == 1 && both.fixed == 1 && both.blocks == 3 && both.overwritten == 1 &&
      both.fixedOnly == 1 && both.originalOnly == 1 && !directBy true 3 2 (some (2 : Float)))
    "arrival ties count, late handovers and overwritten data never earn direct delivery credit"
  let d : Timeline := ⟨cfg.capBlock,floats [0,1,2,3]⟩
  check (dueBoundary d 1 1 0 == 0 && dueBoundary d 1 2 0 == 1 &&
    dueBoundary d 1 2.99 1 == 1 && dueBoundary d 1 3 1 == 2)
    "shifted capture intervals are disjoint and include their left endpoint"
  check (RequestBuffer.fits cfg p 0 0 &&
    !RequestBuffer.fits cfg {p with cacheCap := 1} 0 0 &&
    !RequestBuffer.fits cfg {p with lookahead := cfg.capBlock+1} 0 0 &&
    !RequestBuffer.fits cfg p 0 (RequestBuffer.retention cfg p) &&
    0 < RequestBuffer.quota cfg.rate cfg.capBlock && RequestBuffer.quota cfg.rate cfg.capBlock < cfg.capBlock)
    "the buffer guarantee requires both sufficient retention and room for resampling"
  let stamp := d.time (cfg.capBlock-1)
  let cap : Device := ⟨d,#[⟨stamp,stamp,false,false⟩]⟩
  let lag := RequestBuffer.lag cfg 0 0
  let ask := (1 + lag + supplyDeadline cfg.rate cfg.capBlock stamp 0)/2
  let probe (xs : List (Nat × Nat)) := ({} : BufferAudit).record {cfg with capBuffer := 2}
    p cfg.sender {AlgState.init 0 with held := xs} 1 cap ∅ lag 0 ask (1+lag) true false 0 d (d.before (1+lag)) true
  let goodBuffer ← IO.ofExcept (probe [(0,cfg.capBlock)])
  check (goodBuffer.available == 1 && goodBuffer.idle == 1 && (probe []).toOption.isNone &&
    (probe [(0,1)]).toOption.isNone)
    "a timely withheld block counts once and both eviction and a truncated window fail the audit"
  let q := RequestBuffer.quota cfg.rate cfg.capBlock
  let ref := RequestBuffer.syncAge cfg p 0 0 0
  check (goodBuffer.freshIdle == 1 && goodBuffer.confirmed == 1 && goodBuffer.stale == 0 &&
      RequestBuffer.inQuota cfg.rate cfg.capBlock 5 (4+q) &&
      !RequestBuffer.inQuota cfg.rate cfg.capBlock 5 (5+q) &&
      0 < ref && ref < RequestBuffer.syncAge cfg p 0 0 1)
    "only the first quota of slots contributes, and the clock allowance grows with the gap"
  let testPacket (ready : Bool) (t : Float) (win : Float) (fresh : Bool) :=
    let original : OriginalRecord := ⟨.delivered t t,⟨false,false,0,0,0⟩,0,default,ready,false⟩
    let packets : Originals := (∅ : Originals).insert (1,0) original
    ({} : BufferAudit).record {cfg with capBuffer := 2, sender := 0}
      {p with knobs := {p.knobs with syncWin := win}} 1 {AlgState.init 0 with held := [(0,cfg.capBlock)]}
      1 cap packets lag 0 ask (1+lag) true false 0 d (d.before (1+lag)) fresh
  let badClock := testPacket true stamp ref false
  let silent ← IO.ofExcept (testPacket false stamp ref false)
  let lateClock ← IO.ofExcept (testPacket true (1+lag) ref false)
  let expired ← IO.ofExcept (testPacket true stamp (ref/2) false)
  check (badClock.toOption.isNone && silent.stale == 1 && silent.confirmed == 0 &&
      lateClock.idle == 1 && lateClock.stale == 0 && lateClock.selected == 0 &&
      expired.confirmed == 0 && expired.stale == 1)
    "reject stale state at the freshness boundary, allow unready or expired headers, exclude late blocks"
  -- Two speakers with five slots each. One has a spare frame and the
  -- other lacks two. The source prefix may have a different length.
  check (deadlineDeficit 10 (4+2) 1 2 == 1 &&
      deadlineDeficit 8 (4+2) 1 2 == 0 &&
      deadlineDeficit 10 (4+2) 1 2 < deadlineDeficit 5 4 0 2 + deadlineDeficit 5 2 1 0 &&
      deadlineDeficit 10 (4+2) 0 2 == 2 && deadlineDeficit 10 (4+2) 1 4 == 0)
    "each late frame and each released slot offset at most one missing command across the room"
  -- A room total could charge the first speaker for a fourth slot
  -- even though each speaker supplied only three. Keep the caps local.
  let charge := RequestBuffer.demand 3 1
  let split := fun full => RequestBuffer.afterProbes full 3 1
  check (charge 2 1 1 + charge 1 0 0 == 4 && min 6 (4+1) == 5 &&
      charge 0 4 0 == 3 && RequestBuffer.demand 3 0 4 1 1 == 0 &&
      split true 0 0 1 2 == 3 && split false 0 0 1 2 == 1 &&
      split false 2 0 1 2 == 3 && split true 2 0 1 2 == 3)
    "only a stale slot within the quota on an unpaid route needs a probe charge"
  -- The first speaker guarantees four plays against a quota of three.
  -- The second guarantees one of three, and may play a second. Clipping
  -- before pooling would lose a unit of credit in each comparison.
  let bill (n idle : Nat) := ProbeBand.shortfall
    ((split false 4 0 0 0 + split false n 0 idle 0).toFloat) (0 : Float) (4+n.toFloat)
  check (bill 1 2 == 1 && bill 2 1 == 0 && bill 1 2 < (split false 1 0 2 0 - 1).toFloat &&
      bill 1 2 > bill 2 1 && bill 0 3 > bill 1 2)
    "keep spare plays across speakers, charge for a missing guarantee, and cap demand locally"
  -- Recover a two-slot rounding loss once. Check insufficient, exact
  -- and excess credit, including a credit shared across speakers.
  let net (earned : Float) :=
    (ProbeBand.shortfall 8 0 earned, ProbeBand.shortfall earned 0 8)
  check (net 5 == (3,0) && net 7 == (1,0) && net 8 == (0,0) && net (4+5) == (0,1) &&
      net (4+5) != (0,3) && (net (4+5)).2 < ProbeBand.shortfall (4+5) 0 (6 : Float))
    "spare delivery can pay the two missing slots or earn credit, never both for the same slot"
  let gates : Transit.Gates Float := ⟨3,[(0,8),(2,5)]⟩
  let frac := Transit.wireFraction gates.longest 6
  check (gates.longest == 8 && (Transit.Gates.mk (9 : Float) gates.steps).longest == 9 &&
      frac 8 2 1 == 0.25 && frac 8 2 (-1) == 0 && frac 8 2 7 == 1 &&
      frac 9 2 0 == 1 && frac 8 6 0 == 1 && frac 8 7 0 == 1)
    "wire share uses the slack after forward travel, including zero slack and the last RTT cutoff"
  let late := ({} : DirectAudit).record true 1 2 (some 2) (some 3) 1
  let good := late.record true 1 2 none (some 2) (frac 8 2 1)
  check (late.onTimeShare == 0 && good.onTimeShare == 0.25 && good.original == 1)
    "only the actual on-time packet can use a fractional allowance, a late packet is paid once"
  let a := ({} : ReceiptAudit).record 1 2 0 1 0.5 (some (.delivered 1 2)) (some 2)
  let tie := a.record 1 2 0 1 0.5 (some (.delivered 2 3)) (some 3)
  check (tie.kernelLate == 0 && tie.usedSlack == 1 && tie.timely == 1)
    "a kernel arrival at the cutoff can use capture slack even when application delivery is late"
  let b := a.record 1 2 0 1 0.5 (some (.delivered 2.5 3)) (some 3)
  let c := b.record 1 2 0 2 1 (some (.delivered 2.5 3)) (some 1) false true
  let d := c.record 1 2 0 0 0 (some (.lost .drop)) none
  check (a.kernelLate == 0 && a.timely == 1 && b.shortLate == 1 && b.timely == 1 &&
      d.blocks == 4 && d.timely == 2 && d.kernelLate == 2 && d.shortLate == 1)
    "deadline ties count as timely, kernel delays exclude losses and allow early repairs"
  let far := d.record 1 2 0 2 1.5 (some (.delivered 2.5 3)) none false true
  check (d.forwardFitsLate == 2 && far.forwardFitsLate == 2 && far.kernelLate == 3)
    "a slow return path cannot explain a late forward packet, including at the cutoff"
  let busy := far.record 1 2 0 2 1 (some (.delivered 2.5 3)) none true true
  check (far.quietLate == 2 && busy.quietLate == 2 && busy.forwardFitsLate == 3 &&
      busy.stalledLate == 1 && busy.usedSlack == 0)
    "only queue exposure can remove a late original whose forward propagation fits"
  check (requestClaims true 4 3 == 3 && requestClaims false 4 3 == 4 &&
      requestClaims true 1 3 == 3 && requestClaims false 1 3 == 3)
    "only lost opportunities count on a late block and overlapping claims cannot be added"
  let run := sweepCheck (0.25 : Float) 2
  let yes := fun (_ : Nat) (_ : Float) => true
  check (sweptSteps (run 0 [(3,11)] yes 7 · 4) 0 == 0 &&
      sweptSteps (run 0 [(3,11)] yes 7 · 4) 4 == 4 &&
      sweptSteps (run 0 [(3,11)] yes 7 · 4) 11 == 4 &&
      sweptSteps (run 0 [(3,6)] yes 7 · 4) 4 == 0)
    "count only the certified part of the callback, including the initiating sample"
  check (run 0 [(3,11)] yes 7 4 4 == .ready &&
      run 0 [(3,10)] yes 7 4 4 == .gap && run 0 [(3,6),(7,11)] yes 7 4 4 == .gap &&
      run 0 [(3,11)] yes 7 4 4.125 == .gap && run 9 [(3,11)] yes 7 4 4 == .switch &&
      run 4 [(3,11)] (fun k x => k != 11 || x > 7) 7 4 4 == .timing &&
      run 4 [(3,11)] (fun k x => k != 11 || x < 9) 7 4 4 == .timing)
    "a full run needs its interior, both extreme speeds, an unchanged deadline and open endpoints"
  check (callbackCount 3 9 4 == 3 && callbackCount 4 8 4 == 1 && callbackCount 3 3 4 == 0)
    "partial callbacks intersecting a nonempty score window are counted once"
  let d := p.knobs.maxLat / 2
  let fixed := { p with
    lookahead := 2
    syncErrGate := d
    knobs := {p.knobs with lqrGateFrac := 1/2, speedBound := 0} }
  -- Only frames 2 and 6 have complete lookahead. The request contains
  -- both a one-sample start and a one-sample restart in the same block.
  let splitCache : AlgState (Fin 3) 2 Float := { AlgState.init 0 with
    held := [(0,4),(5,8)], capRef := some (2,0,0) }
  let issued := stepAsked cfg fixed cfg.sender splitCache 0 0 [0,1,2,3,4,5] 0
  check (issued.plays == [(0,2),(4,6)])
    "the receiver plays each eligible slot even if its next sample is missing"
  let checkBlock (handed : Nat) (x : Float) :=
    serviceFromBlock cfg fixed cfg.sender splitCache 0 0 0 0 handed 0 x
  check (firstSourceRequest fixed 4 0 2 none == some (0,2) &&
      firstSourceRequest fixed 4 1 8 (some (0,2,0,0)) == some (0,3) &&
      firstSourceRequest fixed 4 0 (-1) none == none)
    "use the regulator's proposed position when its speed limit prevents reaching the target"
  check (checkBlock 1 2 && !checkBlock 0 2 && !checkBlock (2*fixed.cacheCap+1) 2 &&
      !checkBlock 1 cfg.capBlock.toFloat)
    "one-block service requires handover, cache retention and complete lookahead"
  check (blockRange 4 2 (2 : Float) == (0,0) && blockRange 4 2 (2.125 : Float) == (0,1) &&
      blockRange 4 2 (5 : Float) == (1,1) && blockRange 4 7 (7.5 : Float) == (0,3))
    "integer edges, fractional positions and windows wider than two blocks"
  let boundary := cfg.capBlock.toFloat
  let edge := {splitCache with capRef := some (cfg.capBlock,0,0)}
  let owner := windowOwner cfg fixed cfg.sender edge 0 0 0 0 2
  check (owner (fun _ => true) boundary == some 0 && owner (· == 1) boundary == some 1 &&
      owner (fun _ => false) boundary == none &&
      windowOwner cfg fixed cfg.sender edge 0 0 0 0 1 (fun _ => true) boundary == none)
    "one absent block pays for the boundary only after both have been handed over"
  let pending := pendingOwner cfg fixed cfg.sender edge 0 0 0 0 1
  check (pending (fun _ => true) boundary == some 1 &&
      pending (· == 0) boundary == none && pending (fun _ => false) boundary == none &&
      pendingOwner cfg fixed cfg.sender edge 0 0 0 0 2 (fun _ => true) boundary == none)
    "a pending window can only charge a strictly overdue block still awaiting handover"
  let retry (x : WindowClaim) :=
    pendingClaim fixed 4 2 (some (0,0,0,3)) x (fun y => if y == 2 then some 1 else none)
  check (retry .outside == .missing 1 && retry (.missing 0) == .missing 0 && retry .ready == .ready)
    "checking handover stalls must preserve issued plays and previous deadline claims"
  let checkRetry (guard : Float → Bool) :=
    windowClaim fixed 4 2 (some (0,0,0,3)) guard (fun x => if x == 2 then some 0 else none)
  check (checkRetry (· == 4) == .ready && checkRetry (fun _ => false) == .missing 0 &&
      windowClaim fixed 4 2 (some (0,0,0,3)) (fun _ => false)
        (fun x => if x == 4 then some 1 else none) == .missing 1)
    "a cached retry takes priority and a blocked retry can witness the loss"
  let paid := (((({} : WindowCredits).add 1 (.missing 0)).add 1 (.missing 0)).add 1 .ready).add 1 .ready
  check (paid.charged == 1 && paid.excess == 1 && paid.ready == 2)
    "the block cap applies only to requests relying on missing data"
  let xs := [WindowClaim.missing 0,.missing 0,.ready,.outside,.missing 1,.missing 1]
  let denied := xs.zipIdx.foldl (fun d (x,k) => recordDenial d k x) []
  let left := afterRises 1 denied (fun k => k == 0 || k == 3)
  let all := afterRises 1 denied (fun _ => false)
  check (denied.length == 3 && all.excess == 2 && all.outside == 1 && all.charged == 2 &&
      left.charged == 2 && left.excess == 1 && left.outside == 0 &&
      (afterRises 1 denied (fun _ => true)).charged == 0)
    "removing a rise must free the original block allowance before counting excess slots"
  let cross (old next : Float) :=
    let st : AlgState (Fin 3) 2 Float := { AlgState.init 0 with
      held := [(0,8)]
      switchFrame := 5
      prevLevels := [(0,old)]
      levels := [(0,next)] }
    callbackSweep cfg fixed cfg.sender st 0 (d+4/cfg.rate) 0 0 0 1 4
  check (cross d (d+d/4) == .ready && cross d 0 == .switch && cross 0 d == .switch)
    "a reachable switch must pass both deadlines, including the frame exactly on the boundary"
  check (bufferBarrier (0.25 : Float) 4 2 3 4 missing &&
      !bufferBarrier (0.25 : Float) 4 2 2 4 missing &&
      !bufferBarrier (0 : Float) 4 2 2 4 missing &&
      bufferBarrier (0 : Float) 6 2 1 4 missing &&
      !bufferBarrier (0 : Float) 6 2 1 4 (fun _ => true) &&
      !bufferBarrier (0 : Float) 7 2 4 4 missing)
    "a barrier depends on speed, the open lookahead endpoints and this callback's received frames"
  let dry (n : Nat) := n < 8
  check (bufferShortage (0 : Float) 6 2 10 4 dry == 5 &&
      bufferShortage (0 : Float) 6 2 11 4 dry == 6 &&
      bufferShortage (0.5 : Float) 6 2 10 4 dry == 4 &&
      bufferShortage (0 : Float) 6 2 10 4 (fun n => dry n || n == 11) == 3 &&
      bufferShortage (0 : Float) 6 2 10 4 missing == 1 &&
      bufferShortage (0 : Float) 4 2 2 4 dry == 0 &&
      bufferShortage (1 : Float) 6 2 10 4 dry == 0)
    "shortage respects the speed bound, rounding, missing width and exact lookahead boundary"
  let begin := ({} : BufferScan Float).step 0 2 4 10 2 dry (some 6)
  let firstGap := begin.step 0 2 4 20 4 dry none
  let peak := firstGap.step 0 2 4 24 4 dry none
  let recovered := peak.step 0 2 4 28 6 (fun _ => true) (some 14)
  let nextGap := recovered.step 0 2 4 34 6 (fun n => n < 16) none
  check (begin.extra == 0 && firstGap.extra == 3 && peak.extra == 5 &&
      recovered.extra == 5 && nextGap.extra == 8)
    "charge overlapping shortages once, retain paid misses after recovery and deduct late slots"
  check (bufferBill (3 : Float) 4 2 == 18 && bufferBill (0 : Float) 4 2 == 0)
    "four late slots and two timely callbacks with barriers force six misses"
  let early : Timeline := ⟨4,floats [-5,-1,3]⟩
  check (early.before 0 == 5 && early.time 5 == 0 && line.before 0 == 0)
    "exclude the output exactly at capture zero from the common mutes"
  let capEvent : AlgEvent (Fin 3) 2 Float := ⟨0,.handed [(0,0)] 0⟩
  let (armed,first) := stepHost cfg p cfg.sender (AlgState.init p.knobs.latGrid) capEvent
  let sample := 1 / cfg.rate
  let wake := (stepHost cfg p cfg.sender armed ⟨sample,.timer⟩).2
  check (sample < p.tick && first.timers == [sample] &&
    (stepHost cfg p cfg.sender armed capEvent).2.timers.isEmpty &&
    wake.timers == [sample + p.tick] && !wake.sends.isEmpty &&
    initialTick cfg {p with tick := sample/2} == sample/2)
    "one initial wake within a sample, no duplicate, then normal probe spacing"
  let deadline := probeWaitSeconds sample
  check (timelyProbes cfg deadline sample wake &&
    !timelyProbes cfg deadline p.tick wake &&
    !timelyProbes cfg deadline sample {wake with sends := wake.sends.filter (fun x => x.1 != 1)})
    "a late first probe or a missing peer must fail the probe audit"
  let early := recordBlock line (-1) 0 4 1 hole [] ⟨0,12,2⟩ false
    12 (0,0) none (fun _ _ => none) {} none (some 2)
  check (early.stale == 4 && early.preProbe == 2)
    "only the two no-sync mutes at or after handover belong to the pre-probe cost"
  let silence := fun fresh prev => recordBlock line (-1) 0 4 1 hole [] ⟨0,12,2⟩ fresh
    12 (0,0) none (fun _ _ => some .startup) prev
  let lapse := silence false (silence true (silence false {}))
  check (lapse.beforeSync == 4 && lapse.stale == 8 && lapse.policy == 4)
    "a later loss of sync must not extend the initial wait"

private def testRetryBands (check : Bool → String → IO Unit) (close : Float → Float → Bool)
    (shortBuffer : AlgConfig (Fin 3) 2 Float) (p : DerivedParams Float) (cap : Device)
    (prices : SenderPrices 2) (receipts : FirstReceipts) :
    IO Unit := do
  check (retryMass 0.5 0.5 (fun _ => true) == (31/64 : Float) &&
    retryMass 0.5 0.5 (fun u => macRetryBackoffK 0.5 u ≤ 1) == (3/8 : Float) &&
    retryMass 0.5 0.5 (fun u => macRetryBackoffK 0.5 u == 8) == (1/64 : Float))
    "retry masses exclude exhaustion and retest each backoff against the deadline"
  -- At eight log 2 slots the four conditional tails are 1/256,
  -- 1/16, 1/4 and 1/2. At zero slack only p - p^5 can be late.
  let slack := 8 * Float.log 2
  let valid (x : Float) := close x (41/1024)
  check (valid (retryDelayMass 0.5 1 slack) &&
    retryDelayMass (0.5 : Float) 1 0 == 15/32 &&
    retryDelayMass (1 : Float) 1 0 == 0 && retryDelayMass (0 : Float) 1 0 == 0 &&
    !valid (0.5 * Float.exp (-slack / 8)))
    "late retries use the four surviving bands and reject the longest-slot approximation"
  let d : RetryDraw := ⟨0.5,1,0⟩
  let x : LossInputs Float := ⟨false,false,1/32,0.5,1/32⟩
  check (close (d.risk x slack) (41/2048) && d.risk {x with storm := true} slack == 0 &&
      d.risk {x with outage := true} slack == 0 && d.risk {x with drop := 1} slack == 0)
    "retry risk excludes independent drops, outages and storm losses"
  let fault := (∅ : Originals).insert (1,0) ⟨.delivered 0.09 0.1,x,0,⟨0.5,1,10⟩,false,false⟩
  let faultWire : WireGroups := (∅ : WireGroups).insert (1,0) [⟨0,0,some 0.1,some 0,fun _ => 1⟩]
  let badRetry := auditPhysical shortBuffer p 0 cap prices receipts fault faultWire 0 default
  check (badRetry matches .error "A retry overran its deadline but the original arrived on time")
    "reject an impossible timely original even when the receipt and wire agree"

private def testFirstReview (cfg : AlgConfig (Fin 3) 2 Float) (p : DerivedParams Float)
    (old : List (Fin 2 × Float)) (fast : AlgState (Fin 3) 2 Float)
    (both : List (Fin 3 × AlgEdgeEst Float)) (check : Bool → String → IO Unit)
    (close : Float → Float → Bool) : IO Unit := do
  let kn := p.knobs
  check (!probeDecision cfg 0 [] both false && !probeDecision cfg 1 [] fast.edges false &&
      probeDecision cfg 1 [] both false &&
      !probeDecision cfg 1 old both true && !probeDecision cfg 1 old both false &&
      !(syncInfoFor p fast 1 0).ready && (syncInfoFor p {fast with levels := old} 1 0).ready)
    "a reply can complete an opening but cannot revise an existing schedule"
  let b := (levelSwitchCooldown cfg kn + cfg.capBlock - 1) / cfg.capBlock
  let feedback := recordDelay kn (AlgSpeakerStats.empty kn.latGrid) cfg.blockDur
  let ready := { fast with
    edges := both, levels := old, capCount := b, curRoundStats := [(0, feedback)] }
  let review (s : AlgState (Fin 3) 2 Float) := handoverDecision cfg p s s.lastTarget
  let short := {p with knobs := {kn with ermRoundDur := b.toFloat * cfg.blockDur}}
  check (review ready && !review {ready with capCount := b-1} &&
      !review {ready with capCount := b+1} && !review {ready with curRoundStats := []} &&
      !review {ready with edges := fast.edges} && !review {ready with epochCap := b} &&
      !firstReview cfg short ready && !firstReview cfg {p with syncErrGate := 0} ready &&
      handoverDecision cfg short ready kn.maxLat)
    "review the opening once on reports, preserve the regular round and target triggers"
  let reviewed := (stepHanded cfg p cfg.sender ready (b.toFloat * cfg.blockDur) [] 0).state
  check (reviewed.switchFrame == b * cfg.capBlock && reviewed.epochCap == ready.epochCap &&
      reviewed.epochId == ready.epochId &&
      reviewed.levels == computeLevelList cfg p both ready.lastTarget
        (ready.curRoundStats :: ready.roundHist) old)
    "the actual handover uses the open histogram without rolling it over"
  let (rolled,action) := stepHost cfg short cfg.sender ready ⟨short.knobs.ermRoundDur,.timer⟩
  let q : RisePrice Float := ⟨2,-3,1⟩
  check (q.step == 1.5 && q.gain q.step == 2.25 && q.gain q.room < q.gain q.step &&
      {q with room := 1}.step == (1 : Float) && {q with quadratic := 0}.step == q.room &&
      {q with linear := 0, quadratic := 0}.step == (0 : Float) && {q with linear := 1}.step == (0 : Float))
    "the common rise checks the interior, both boundaries and the flat case"
  -- One late report in four and a model probability of one half.
  -- Four effective prior blocks give 3/8. One base block gives 3/10.
  check (retainedRisk 4 1 4 1 (3/8 : Float) == (3/10) &&
      retainedRisk 4 1 4 1 (3/8 : Float) != (3/8) &&
      retainedRisk 0 1 1 0 (1 : Float) == 1)
    "surviving evidence must not pay a second time for the chance of renewal"
  let atRest : RisePrice Float := ⟨2,2,1⟩
  let net := q.extend atRest 1
  check (net.step == 0.25 && net.gain net.step == q.gain net.step + atRest.gain net.step &&
      net.gain q.step < 0 && (q.extend atRest 0).step == q.step &&
      (q.extend atRest 2).step == 0)
    "the same feasible command can lose on continuation and a long enough tail must stop it"
  check (holdExposure ⟨0,5,0⟩ 0 2 0.5 == 0.25 &&
      holdExposure ⟨3,5,0⟩ 0 2 0.5 == 0.375 && holdExposure ⟨0,1,0⟩ 0 2 1 == 0)
    "exclude the move, clip both window boundaries and discount each surviving round once"
  let recourse : BufferReview Float := ⟨3,-1,3,(true,3),(true,4)⟩
  let stuck : BufferReview Float := {recourse with toProposal := (false,3)}
  let worse : BufferReview Float := {recourse with service := -1}
  check (recourse.survive == 0.75 && recourse.value == 3 && recourse.gain (-2) == 0.25 &&
      recourse.credit 0.125 (-2) == 0.125 && recourse.step recourse.value == recourse.value &&
      stuck.value == 8.0 && stuck.gain (-2) == 4.0 && worse.value == -4.0 &&
      {worse with toIssued := (false,4)}.value == -8.0 && worse.credit 10 1 == 0.0 &&
      {recourse with additional := 0}.gain (-2) == -2.0)
    "rejoining caps both relative values, except when descent forbids the move"
  check (reviewCeiling worse 10 (-2) == 0.25 && reviewSignal worse 10 (-2) == -5 &&
      reviewCeiling worse 10 (-3) == -0.75 && reviewCeiling worse 10 9 == 10 &&
      reviewCeiling stuck 10 (-3) == 10 && reviewCeiling stuck 0 1 == 0 &&
      reviewCeiling ({stuck with additional := 0} : BufferReview Float) 10 (-3) == -3 &&
      reviewCeiling ({worse with toProposal := (true,-1)} : BufferReview Float) 10 (-2) == -2)
    "the feasible forward move alone limits the gain from revising future values"
  check (reviewResidual (-1.0 : Float) 0 (-3) == -3.0 &&
      reviewResidual (0 : Float) 0 (-3) == -3.0 &&
      reviewResidual (1 : Float) 2 (-3) == 0.0 && reviewResidual (1 : Float) 2 5 == 3.0)
    "preserve the signed effect on holds and only excess benefit on switches"
  let top : List (Fin 2 × Float) := [(0,short.knobs.maxLat),(1,short.knobs.maxLat)]
  let zero : List (Fin 2 × Float) := [(0,0),(1,0)]
  let slow := {short with
    knobs := {short.knobs with speedBound := 0}
    weights := {short.weights with missed := 1, latency := 0, tracking := 0}}
  let up := bufferMove cfg slow zero top
  check (up.1 && up.2 > 0 && !(bufferMove cfg slow top zero).1 &&
      bufferMove cfg slow top top == (true,0))
    "zero speed room must forbid the reverse move without forbidding an increase or a hold"
  let steady := {ready with levels := rolled.levels}
  let raised := timerRise cfg short steady rolled
  let moved := raisedLevels rolled.levels raised.step
  let repriced := timerRise cfg short {steady with levels := raisedLevels rolled.levels 1} rolled
  check (raised.step ≥ 0 && raised.step ≤ drainStep short && repriced.room == 0 &&
      moved.map Prod.fst == rolled.levels.map Prod.fst &&
      (moved.zip rolled.levels).all (fun (x,y) => x.2 == y.2 + raised.step))
    "only a hold can add a common rise, with the same room and speed limit on every device"
  let levels := timerProposal cfg short ready rolled
  -- Materialize the rows once. Recomputing the forecast in the nested
  -- grid search would make this test far more expensive than the sender.
  let rows := (List.finRange 2).map fun r =>
    let stats := assocGet ready.curRoundStats r (AlgSpeakerStats.empty kn.latGrid)
    speakerMissFactor cfg short ready.edges ready.lastTarget r stats
  let best := chooseTableLevels cfg short (fun r => rows.getD r.val []) ready.lastTarget
  check (timerCommitted ready rolled && !timerCommitted ready reviewed &&
      !timerCommitted {ready with levels := []} rolled && rolled.epochId == ready.epochId+1 &&
      levels == (List.finRange 2).map fun r => (r, if allowDownwardJump cfg short then best r
        else max (best r) (drainFloor short old r)))
    "a timer proposal uses the completed feedback history and the same fractional descent floor"
  let replacement := [(0,kn.maxLat),(1,kn.maxLat/2)]
  let estimate := timerGain cfg short ready rolled replacement
  let reports := (decisionStats short ready rolled 0).total
  let charged := reportRounding cfg short 0 reports
  let distinct := {rolled with levels := [(0,0),(1,kn.maxLat/2)]}
  let top := max 1 short.knobs.latGrid
  let full := Higher.levels short distinct.levels top
  let low := Higher.levels short full top
  let a := Higher.bill cfg short ready.levels full 0 (fun _ _ => 0)
  let b := Higher.bill cfg short ready.levels full 0 (fun _ _ => 2)
  let half : List (Fin 2 × Float) := [(0,kn.maxLat/2),(1,kn.maxLat/2)]
  let eq := Higher.bill cfg short ready.levels half (kn.maxLat/2) (fun _ _ => 0)
  check (full == [(0,short.knobs.maxLat),(1,short.knobs.maxLat)] && low == full &&
      !Higher.eligible short full top && Higher.levels short distinct.levels 0 == distinct.levels &&
      close (b.total-a.total) 2 && close eq.timing (short.weights.latency * (kn.maxLat/2)) &&
      firstEligible 4 (fun j => 3 ≤ j) == 3 && firstEligible 4 (fun _ => false) == 5 &&
      firstEligible 4 (fun _ => true) == 0 &&
      Higher.best 2 (fun j => if j == 1 then (1 : Float) else 0) == 1 &&
      Higher.best 2 (fun _ => (0 : Float)) == 0)
    "higher deadlines share one price, reject a tie, and search inclusive service boundaries"
  check (Higher.shortSignal (5 : Float) 7 1 4 == 4 && Higher.shortSignal (5 : Float) (-7) 4 1 == -4 &&
      Higher.shortSignal (5 : Float) 7 1 1 == 5 && Higher.shortSignal (5 : Float) 4 0 0 == 4 &&
      Higher.tailRate (2 : Float) 6 10 == 12 && Higher.tailRate (2 : Float) 6 0 == 0)
    "withhold credit before clipping and charge the delivery tail only once"
  let cap : Timeline := ⟨cfg.capBlock, floats [0,cfg.blockDur]⟩
  let budget := cfg.blockDur
  let cutoff := supplyDeadline cfg.rate cfg.capBlock (cap.time (cfg.capBlock-1)) budget
  let receipt := cutoff + cfg.blockDur
  let calls : Array RequestLog := Array.replicate 2 #[(receipt,[(0,cfg.capBlock)])]
  let first : FirstReceipts := (List.finRange 2).foldl
    (fun m r => m.insert ((cfg.host r).val,0) cutoff) {}
  let histogram := fun d => eligibleCounts cfg short 0 1 receipt cap first calls (fun _ => d)
  let matchesTail := fun d k => (histogram d).any fun rows =>
    rows.size == 2 && rows.all fun row => row.hits[top]! == 1 && row.late[top]! == k
  check (matchesTail budget 0 && matchesTail (budget / 2) 1 &&
      (eligibleCounts cfg short 0 1 receipt cap first (Array.replicate 2 #[]) (fun _ => budget)).isNone)
    "a receipt at the cutoff counts as timely even when the eligible callback comes later"
  let halfBin := gridPoint (max 1 kn.latGrid) kn.maxLat 1 / 2
  check (0 < halfBin && 0 < charged && timerRounding cfg short ready rolled rolled.levels == 0 &&
      timerRounding cfg short ready distinct replacement == charged / 2 &&
      timerRounding cfg short ready distinct [(0,halfBin),(1,kn.maxLat/2)] == 0)
    "one change pays a single shared charge averaged over both speakers, and equal bins cancel"
  let response := timerForecastScale cfg short ready distinct
  let one := priorCharge cfg short 0 (decisionStats short ready distinct 0) / 2
  check (0 < one && close (response replacement) one &&
      response [(0,halfBin),(1,kn.maxLat/2)] == 0 &&
      timerForecastScale cfg short ready rolled rolled.levels == 0)
    "only distinct deadlines pay for uncertainty in the model component of a forecast"
  let stats := decisionStats short ready distinct 0
  let prob := forecastLate cfg short distinct.edges 0 stats
  let harm := timerDiscrepancy cfg short ready distinct replacement
  check (cellVariation (0.25 : Float) (-0.5) == 0.75 &&
      close (harm (fun _ _ => 1)) (1 - prob (max 1 kn.latGrid)) &&
      close (harm (fun _ _ => 0)) (prob 0) &&
      harm (fun _ j => prob j) == 0)
    "the middle cell pays opposite endpoint errors once, same-bin speakers cancel"
  let shift := deliveryShift cfg short ready distinct replacement
  let saved := forecastShare cfg short 0 stats * receiptPrice cfg short distinct.lastTarget 0 / 2
  let late := shift (fun _ _ => 1)
  let between := shift (fun _ j => if j == 0 then 1 else 0)
  let onTime := shift (fun _ _ => 0)
  check (shift (fun _ j => prob j) == 0 && 0 < saved && close (between - onTime) saved &&
      close (between - late) (forecastShare cfg short 0 stats *
        receiptPrice cfg short distinct.lastTarget (max 1 kn.latGrid) / 2))
    "only the changed speaker pays, with separate prices for the early and late deadline"
  check (deliveryRegret (2 : Float) 4 == 0 && deliveryRegret (2 : Float) (-4) == 2 &&
      missedSwitch (2 : Float) (-4) == 0 && missedSwitch (0 : Float) 3 == 3 &&
      missedSwitch (-2 : Float) (-4) == 0 && missedSwitch (-2 : Float) 4 == 2 &&
      missedSwitch (-2 : Float) 4 > timerDecisionRounding (-2 : Float) 3)
    "charge a reversal past the margin and detect an understated correction bound"
  check (timerDecisionRounding (2 : Float) 1 == 0 && timerDecisionRounding (-2 : Float) 2 == 0 &&
      timerDecisionRounding (0 : Float) 2 == 2 && timerDecisionRounding (-1 : Float) 2 == 1)
    "rounding can only contribute the part beyond the observed margin"
  check (estimate != 0 && timerGain cfg short ready rolled rolled.levels == 0 &&
      timerGain cfg short ready {rolled with levels := replacement} rolled.levels == -estimate &&
      timerMargin (1 : Float) (-2) == 1 && timerMargin (1 : Float) 2 == 0 &&
      timerMargin (1 : Float) (-0.5) == 0.5)
    "swapping the two feasible commands reverses the forecast and only losses carry a margin"
  let (changed,wire) := useTimerProposal replacement rolled action
  let received := wire.sends.filterMap fun (dst,msg,_) => match msg with
    | .sync info => some (dst,info.levels,info.prevLevels,info.switchFrame,info.epochId)
    | _ => none
  let shape (a : AlgAction (Fin 3) 2 Float) := a.sends.map fun (dst,msg,sym) =>
    (dst,laneOfMsg msg sym,sym)
  check (changed.levels == replacement && rolled.levels != replacement &&
      changed.prevLevels == old && changed.log == rolled.log && wire.timers == action.timers &&
      shape action == shape wire && !received.isEmpty &&
      received.all fun (_,lv,prev,sw,ep) =>
        lv == replacement && prev == old && sw == rolled.switchFrame && ep == rolled.epochId)
    "changing a committed value updates the sender and its sync packets without changing the gate"

private def testResumeFallback (check : Bool → String → IO Unit)
    (line : Timeline) (w : Window) (hole : Held) : IO Unit := do
  let allPositions : Float → Bool := fun _ => true
  let no : Float → Bool := fun _ => false
  let ctrl : Playout Float := ⟨1,1,8,0⟩
  let guarded : Float → Bool := fun x => 5 ≤ x && x < 6
  let recovered := playSampleStep 0.25 ctrl guarded 6 (some (0,0,0,8)) 5
  check (recovered.2 == some 5 &&
    candidateFailure 0.25 ctrl 6 (some (0,0,0,8)) 5 guarded guarded guarded == none &&
    (playSampleStep 0.25 { ctrl with lagFrames := 0 } guarded 6 (some (0,0,0,8)) 5).2 == none &&
    (playSampleStep 0.25 { ctrl with lagFrames := 2 } guarded 6 (some (0,0,0,8)) 5).2 == none)
    "a retry must land inside both the cached audio and the timing gate"
  check (quadraticRadius (8 : Float) 1 2 10 == 2 && quadraticRadius (8 : Float) 2 0 6 == 3 &&
    quadraticRadius (8 : Float) 0 0 6 == 8 && quadraticRadius (8 : Float) 0 0 0 == 0 &&
    quadraticRadius (1 : Float) 1 2 10 == 1)
    "price marginal delay, with a binding timing gate and zero-price cases"
  let earlierOnly : Float → Bool := fun x => x == 1.25
  let resumed := playSampleStep (0.25 : Float) ctrl earlierOnly 2 (some (0,0,0,8)) 2
  check (resumed == (some (2,1.25,0,8),some 1.25) &&
      candidateFailure (0.25 : Float) ctrl 2 (some (0,0,0,8)) 2 allPositions allPositions earlierOnly == none &&
      (playSampleStep (0.25 : Float) ctrl (fun x => x == 1.25) 1 (some (0,0,0,8)) 1).2 == none &&
      (playSampleStep (0.25 : Float) ctrl no 2 (some (0,0,0,8)) 2).2 == none &&
      (playSampleStep (0.25 : Float) ctrl allPositions 2 (some (0,0,0,8)) 2).2 == some 2)
    "resume from a buffered sample only after a gap and a failed guarded target"
  let why := candidateFailure (0.25 : Float) ctrl 8 (some (0,0,0,8)) 2
  let recoveredOnly : Float → Bool := fun x => x == 8
  check (why no no no == some .delivery && why no recoveredOnly no == some .cache &&
    why recoveredOnly recoveredOnly no == some .timing &&
    why recoveredOnly recoveredOnly recoveredOnly == none) "check both resume candidates before charging delivery"
  check (candidateFailure (0.25 : Float) ctrl 8 (some (1,0,0,8)) 2 no recoveredOnly no == some .delivery)
    "continuous playback cannot jump to a buffered but unreachable target"
  check (candidateFailure (0.25 : Float) ctrl (-1) none 2 no no no == some .startup)
    "a target before capture is not a missing network packet"
  let rescue := playSampleStep (0.25 : Float) ctrl recoveredOnly 8 (some (0,0,0,8)) 2
  check (why allPositions allPositions recoveredOnly == none && rescue.2 == some 8 &&
      why allPositions allPositions no == some .catchup)
    "a failed timing check can be rescued by the second position"
  check (candidateFailure (0.25 : Float) ctrl 2.5 (some (0,0,0,8)) 2 allPositions allPositions no ==
    some .timing) "reject both positions when the timing guard fails at the speed ceiling"
  -- At zero slew, two slots earn half a frame. Restore the credit
  -- exactly once through a failed attempt. Neither a muted slot nor
  -- a switch of candidates can reset the allowance to a full buffer.
  let budget : Playout Float := ⟨1,0,2,0.25⟩
  let first := playSampleStep 0 budget allPositions 0 none 0
  let miss := playSampleStep 0 budget no 8 first.1 1
  let jump := playSampleStep 0 budget (fun y => 2 < y) 8 miss.1 2
  let next := playSampleStep 0 budget (fun y => 6.5 < y) 10 jump.1 4
  let limited := playSampleStep 0 budget (fun y => y == 8) 8 miss.1 2
  check (first.1 == some (0,0,0,2) && miss == (first.1,none) &&
      jump == (some (2,4.5,0,0),some 4.5) && next == (some (4,7,0,0),some 7) &&
      limited == (first.1,none) &&
      (playSampleStep 0 {budget with jumpCap := 0} (fun y => y == 8) 8 (some (0,0,0,0)) 2).2 == none)
    "clip successive fallback jumps, count elapsed slots once and still enforce the audio guard"
  let auditJump := recordBlock line (-1) 0 4 1 (hole.insert (0,1)) [(0,0),(2,4.5),(3,5.5)] w true w.stop (0,0)
    none (fun _ k => if k == 1 then some .delivery else none) {}
    (checkMemory := (· == some (3,5.5,0,0.25))) (ctrl := budget)
  check (auditJump.consistent && auditJump.peakDraw == 2)
    "retain the peak draw when the next command replenishes the reserve"
  let rescued := recordBlock line (-1) 0 4 1 hole [(0,0),(2,8)] w true w.stop (0,0)
    none (fun _ k => if k == 2 then none else some .timing) {}
  let chargedTwice := recordBlock line (-1) 0 4 1 hole [(0,0),(2,8)] w true w.stop (0,0)
    none (fun _ k => some (if k == 2 then .catchup else .timing)) {}
  check (rescued.consistent && rescued.causes.timing == 2 && !chargedTwice.consistent)
    "an accepted fallback cannot also be charged as a mute"
  -- The second slot establishes a nonzero pace. A missing third slot
  -- leaves that pace in force on the last command of the callback.
  let replay := fun v => recordBlock line (-1) 0 4 1 hole [(0,0),(1,1.25),(3,8)]
    w true w.stop (0,0) none (fun _ k => if k == 3 then none else some .delivery) {}
    (checkMemory := (· == some (3,8,v,0)))
  check ((replay 0.25).consistent && !(replay 0).consistent)
    "the callback audit must retain the previous pace on a restart"

private def testShortPlayback (check : Bool → String → IO Unit) : IO Unit := do
  -- The cache covers exactly one more sample with this lookahead.
  let valid := candPlayableK (K := Float) 2 [(0,8)]
  let ctrl : Playout Float := ⟨1,1,8,0⟩
  let last : Option (PlayMemory Float) := some (4,3,0,8)
  check (valid 6 && !valid 7 &&
      (playSampleStep 0 ctrl valid 6 none 0).2 == some 6 &&
      (playSampleStep 0 ctrl valid 6 last 7).2 == some 6 &&
      candidateFailure 0 ctrl 6 last 7 valid valid valid == none &&
      (playSampleStep 0 ctrl valid 7 none 0).2 == none)
    "play even a single eligible slot on startup or restart while enforcing lookahead"

private def testPrefixGap (check : Bool → String → IO Unit) (close : Float → Float → Bool) :
    IO Unit := do
  let burst := fun i : Nat => i == 2 || i == 3
  let split := fun i : Nat => i == 1 || i == 3
  check (receiptScan (3 : Float) burst 4 == 6 && receiptScan (3 : Float) split 4 == 6 &&
      receiptScan (0 : Float) split 4 == 0 && receiptScan (3 : Float) burst 0 == 0 &&
      receiptSignal (3 : Float) (-7) == -3 && receiptSignal (3 : Float) 2 == 2 &&
      receiptSignal (3 : Float) 7 == 3)
    "receipt totals depend on the number of missed blocks and respect clipping"
  check (receiptChanges (5 : Float) 3 burst split 4 == (3,5,-2) &&
    receiptChanges (5 : Float) 3 (fun _ => true) (fun _ => true) 4 == (0,0,0))
    "one added, one lost and one shared block change the gain, a jointly blocked block cannot"
  check (serviceRank (-2 : Float) 5 (-1) 1 == 0 && serviceRank (-2 : Float) 5 (-1) 3 == 2 &&
      serviceRank (-2 : Float) 0 (-1) 4 == 0 && serviceRank (0 : Float) 5 1 (-4) == 5 &&
      serviceRegret (-2 : Float) 5 (-1) 1 3 == 2 && serviceRegret (-2 : Float) 5 (-1) 3 0 == 1 &&
      serviceRegret (0 : Float) 5 1 (-4) 3 == 0 && serviceRegret (-2 : Float) 5 (-1) 0 3 > 1)
    "respect the service tie and both fixed signs, and reject a one-unit cap on a two-unit reversal"
  let band := receiptRegrets (-2 : Float) 5
  check (band == (5,2) && receiptSignGap 0 band == 3 && receiptSignGap 1 band == 0 &&
      receiptRegrets (-5 : Float) (-1) == (0,5) && receiptRegrets (1 : Float) 4 == (4,0) &&
      inReviewRange (-2) 5 (-2) 0 && inReviewRange (-2) 5 5 0 &&
      !inReviewRange (-2) 5 6 0 && !inReviewRange (-2) 5 (-3) 0)
    "check both limits and the excess regret of keeping on a tie"
  let prices : EvalWeights Float := ⟨0,0,0,0,2⟩
  let cmds := ByteArray.mk #[1,0,0,1,1]
  check ((commandScoreFactor 0 : Float) == 2 && close (commandScoreFactor 1) (4/3))
    "command prediction handles zero and positive prior masses"
  let run := auditCommands prices 1 cmds 5
  -- Predictions before observing the commands are 1, 0, 1/2, 3/4, 1/2.
  let .ok issued := run (fun _ => false) 4 | throw (IO.userError "Command prices")
  let .ok clipped := run (· == 0) 6 | throw (IO.userError "Late command prices")
  check (issued.issuedCredit 2 5 == (6,6) && clipped.issuedCredit 2 5 == (6,6) &&
      issued.commandFloor == 4 && clipped.commandCeiling == 4 &&
      issued.predictedMuted == 2.75 && issued.price == 5.5 && issued.muted == 2 &&
      issued.squared == 3.0625 && issued.disagreement == 0.5625 && issued.persistence == 3 &&
      clipped.price == issued.price && clipped.refund == 0 && clipped.callbackPrice == 2)
    "a compulsory callback failure cannot change the local transition forecast"
  let .ok hidden := auditCommands prices 1 (ByteArray.mk #[1,0,1,0,1,0]) 6 (fun _ => true) 12
    | throw (IO.userError "Erased commands")
  check (hidden.muted == 3 && hidden.refund == 6 && hidden.callbackPrice == 12)
    "a mute on a late callback can only count once"
  let .ok suffix := auditCommands prices 1 (ByteArray.mk #[1,0]) 4 (· ≥ 2) 6
    | throw (IO.userError "Unrequested suffix prices")
  check (suffix.refund == 0 && suffix.unseen == 2 && suffix.issuedCredit 2 4 == (2,6) &&
      suffix.commandFloor == 2 && suffix.commandCeiling == 6)
    "an unseen late suffix accounts for one miss per output"
  check ((run (fun _ => false) 6).isOk == false &&
      (run (· == 0) 4).isOk == false &&
      (auditCommands prices 0 cmds 6 (fun _ => false) 4).isOk == false &&
      (auditCommands prices 0 cmds 6 (· == 5) 6).isOk)
    "reject overcharging, undercharging and unobserved timely commands"
  let line : Timeline := ⟨4,floats [0,4,8,12,16]⟩
  let w : Window := ⟨0,6,2⟩
  let dev : Device := ⟨line,#[⟨-1,0,false,false⟩,⟨4,0,false,false⟩]⟩
  let island := floats [-1,1,2,-1,-1,5,-1,7]
  let c : EvalWeights Float := ⟨0,0,0,0,1⟩
  let run := fun price window =>
    (auditGaps price dev island window (scoreSpeaker 1 line line island window) 1 [] 0).toOption
  check (relaxedValue c dev island w [] == 3 &&
      relaxedValue c dev island w [(0,4),(3,6)] == 1 && relaxedValue c dev island w [(4,5)] == 3)
    "overlapping rise intervals preserve the compulsory mute and refund each slot at most once"
  check ((run c w).any (fun g => g.callback == 1 && g.restricted == 3) &&
    (run c {w with warm := 2}).any (fun g => g.callback == 1 && g.restricted == 2))
    "the receiver accounts for every mute including partial late callbacks"
  -- Two missing samples at startup, together inside the stream, or
  -- separated by a valid sample. Only their number changes service cost.
  let price (ys : FloatArray) :=
    let s := scoreSpeaker 1 line line ys w
    let t := scoreTrace line (.constant 0) #[s] w #[0]
    t.costs.weightedSum prices
  let expected := 2 * prices.missed / (w.stop - w.warm)
  check (close (price (floats [-1,-1,2,3,4,5,6])) expected &&
    close (price (floats [0,1,-1,-1,4,5,6])) expected &&
    close (price (floats [0,-1,2,-1,4,5,6])) expected &&
    close (price (floats [0,-1,2,3,4,5,6])) (expected/2) &&
    close (price (floats [0,1,2,3,4,5,-1])) 0)
    "grouping and placement leave the miss price unchanged, a played slot saves exactly one miss"
  let hole := floats [0,-1,-1,-1,-1,5,-1,7]
  let room := auditGapsWithPositions c dev hole w (scoreSpeaker 1 line line hole w) 1 [] 0
  check ((room [(1,4)] 3).toOption.any (fun (_,v) => v.minimum == 1 && v.missedOpportunity == 3) &&
      (room [(1,5)] 4).toOption.isNone && (room [(0,2)] 2).toOption.isNone &&
      (room [(1,4)] 1).toOption.isNone)
    "position prices reject late, played or miscounted offers"
  let observe := auditGaps c dev hole w (scoreSpeaker 1 line line hole w) 1
  check ((observe [(1,4)] 3).toOption.any (fun g => g.restricted-g.other == 3) &&
    (observe [(1,5)] 4).toOption.isNone && (observe [(1,4)] 2).toOption.isNone &&
    (auditGaps c dev island w (scoreSpeaker 1 line line island w) 1 [(3,4),(0,1)] 2).toOption.any
      (fun g => g.restricted-g.other == 2))
    "price each undelivered slot exactly once"
  check (clippedDifference (8 : Float) 11 3 == 5 && clippedDifference (8 : Float) 3 11 == -5 &&
      clippedDifference (8 : Float) 11 10 == 0 && clippedDifference (0 : Float) 4 3 == 0)
    "clip each cost separately, preserving signs and zero miss price"
  let prices : EvalWeights Float := ⟨2,3,5,7,11⟩
  let costs : CostVec Float := ⟨3,4,5,6,8⟩
  let arrival : ArrivalAudit :=
    { forced := 42, beforeZero := 2, floorFromZero := 134 }
  let gap := prefixGap prices costs arrival 1
  let capped := prefixGap prices costs {arrival with floorFromZero := 9} 1
  check (close gap.compulsory 20 && close gap.missed 46 && close gap.timing (-31) &&
      close capped.compulsory 9 && close capped.missed 57 && close capped.timing 83)
    "remove the pre-capture debit once, respect the joint floor cap and retain signed timing"

private def testComparison (check : Bool → String → IO Unit) (close : Float → Float → Bool) :
    IO Unit := do
  -- A speed change across one mute is spread over three steps.
  for (m,j) in (#[(4,2), (4,0), (2,3), (0,0), (1,27)] : Array (Float × Float)) do
    let a := runPrice m j
    let valid (q : Float) := m ≤ q && m+j/3 ≤ 3*q
    check (close (slotPrice m j) (max m j) && valid a && !(valid (a-1)) && a ≤ slotPrice m j)
      "the service and roughness allowance covers each repeatable playback pattern"
    let pair := crossingCredit true m j
    let room (x : Float) := 2*x ≤ a && m+j/3+2*x ≤ 3*a
    let direct := crossingCredit false m j
    check (0 ≤ pair && room pair && !room (pair+1) &&
      0 ≤ direct && close (j+2*direct) (slotPrice m j) &&
      j+2*(direct+1) > slotPrice m j)
      "two crossings must fit the continuous and restart cycles at the unchanged slot price"
    if j == 27 then
      check (close a (10/3) && !valid ((m+j/4)/3))
        "an extra period underprices the shortest restart"
    for u in [0, 0.25, 0.9999] do
      for room in [0, 0.5, 32] do
        let credit := min room (runAdvanceCredit m j u)
        let price := runAdvancePrice m j u credit
        let bill (x : Float) :=
          let step := (1+u)*x
          let restart := (m+j/3+step+x)/3
          max m (max step restart) - x/Float.exp (2*maxClockLogRateK)
        let net := price - slotDiscount credit
        check (0 ≤ credit && credit ≤ room && close net (bill credit) &&
          (List.range 33).all (fun i => net ≤ bill (room*i.toFloat/32) || close net (bill (room*i.toFloat/32))))
          "the advance credit must respect the skip budget and minimize the discounted cycle price"
  -- At unit speed [0,1] includes both endpoints. Continuing to 2
  -- adds one frame. A terminal step still needs the rounding charge.
  check (close (runAdvancePrice (0 : Float) 9 0 1) (5/3) &&
    !close (runAdvancePrice (0 : Float) 9 0 1) ((3+1)/3) &&
    close (runAdvanceCredit (1 : Float) 0 0) 1 &&
    close (runAdvanceCredit (1 : Float) 0 0.9999) (1/1.9999))
    "omitting the final crossing or ignoring the discount at high speed misprices a run"
  -- Continuous play reaches the interrupted cycle at 4/1.5. Stopping
  -- there forfeits credit while the mute price still dominates.
  let muteCredit := runAdvanceCredit (4 : Float) 0 0.25
  let netMute (x : Float) := runAdvancePrice 4 0 0.25 x - slotDiscount x
  check (close muteCredit (4 / 1.25) && netMute muteCredit < netMute (4 / 1.5))
    "the continuous loop must also reach the mute price"
  let median := targetLatencyK (0 : Float)
  let spread := Float.log (targetLatencyK 1 / median)
  check (close targetFourth (median ^ 4 * Float.exp (8 * spread * spread)))
    "fourth moment of the target law"
  let c : EvalWeights Float := ⟨2,3,5,7,11⟩
  let period := Float.exp maxClockLogRateK
  -- Two speakers at opposite endpoints attain the variance bound.
  -- A missing speaker contributes no pairs. Exceeding the interval
  -- must break the bound for the two-speaker example.
  let syncPrice := framePrice 1 2 { c with latency := 0, tracking := 0 } 1
  let sync (times : Array (Option Float)) := c.sync * (frameCosts times 0 0 period).1
  check (close (sync #[some (-period),some 2]) syncPrice &&
    sync #[some (-period),none,some 2] < syncPrice &&
    sync #[some (-period),some (2+period)] > syncPrice)
    "synchronization price for endpoint, partial and out-of-range playback"
  check (captureLast 4 1 3 == 3 && captureLast 4 2 3 == 7 && captureLast 4 10 3 == 15 &&
    capturePrice 1 c.latency 4 1 3 == 0 && capturePrice 1 c.latency 4 2 3 > 0)
    "capture handover follows the block of the last required frame"
  let free := { c with missed := 0 }
  check (captureCap 0 free == 0 && close (captureCap 0 c) (c.missed / 3) &&
    captureRate 1 0 c 1 1 (captureCap 0 c) == 0 && captureRate 1 0 free 4 1 0 == 0)
    "miss credit, including free omissions and one-frame handover"
  -- One-frame capture and local output isolate the device lead. The
  -- failure case leaves negligible time for FIFO jitter.
  let clock := Float.exp (-maxClockLogRateK)
  let turns := 32 * clock - (32 * period - 32 * clock)
  let unit := c.latency * (clock / 32)
  let exposure := 2 + 4 * period / clock
  let cost := turns * unit * (clock/2 - period/32)
  let charge := unit * (clock/2) * exposure * firstLateLimit 32 (1/2) 4 (clock/8)
  let quote (e a : Float) := leadRate 32 0 c 1 1 4 0 1 e a (Float.acos (-1)) 1 false
  check (close (leadExposure 1 4) exposure &&
    close (leadCredit 32 0 c 0 (1/2)) (clock/2) &&
    leadCredit 32 0 c (captureCap 0 c) (1/2) == 0 &&
    leadCredit 32 0 free 0 (1/2) == 0 &&
    close (quote (1/2) (clock/8)) (cost-charge) && 0 < charge && charge < cost &&
    quote 0 (clock/8) == 0 && quote (1/2) (clock/8) < cost &&
    quote (1/2) (clock * (1/2 - 1/32^6)) == 0)
    "device deadlines require omission room and a debit for late callbacks"
  check (close targetMean (median * Float.exp (spread^2 / 2)) &&
    close targetSecond (median^2 * Float.exp (2 * spread^2)) &&
    close (targetCenteredSq 1) (1 - 2 * targetMean + targetSecond) &&
    close (targetDiscount 2) (targetFourth / 32) && close (targetCut 2) 1.5 &&
    close (captureTargetRate 1 0 c 4 2 1 0 2) (captureRate 1 0 c 4 2 1))
    "target moments, quartic cutoff and the capture-only endpoint"
  let balanced := balancedTargetScale (1 : Float) 0
  let price (w : Float) := targetDiscount w / period + captureDeficit (1 : Float) 0 * targetCut w
  check (price balanced < price (balanced / 2) && price balanced < price (balanced * 2))
    "both decreasing and increasing the balanced cutoff must raise the combined penalty"
  check (close (trackingBudget period 1 4) ((period+2)^2) &&
    close (trackingBudget period 5 4) 25 &&
    close (fourthPrice 1 c 4) (period * c.tracking * (1+period/2) / 16) &&
    overflowTail 1 c 1 > 2 * overflowTail 1 c 2 &&
    overflowTail 1 { c with tracking := 0 } 1 == 0)
    "both playback endpoints, the tracking remainder and zero tracking"
  for z in [(0.01 : Float), 1, 4, 100] do
    for x in [(0 : Float), 0.1, 1, 3, 10, 100] do
      let cost := max ((x + period)^2) ((x - 2)^2)
      check (period * c.tracking * cost ≤
        period * c.tracking * trackingBudget period 2 z + fourthPrice 1 c z * x^4 + 1e-10)
        "target tracking split must cover both endpoint losses"

private def testFillPrice (cfg : AlgConfig (Fin 3) 2 Float) (kn : TightKnobs Float)
    (costs : EvalWeights Float) (small gradual : DerivedParams Float) (high : List (Fin 2 × Float))
    (check : Bool → String → IO Unit) (close : Float → Float → Bool) : IO Unit := do
  -- Recover the lognormal moments from the location and the distance
  -- to the next standard normal quantile, independently of the price.
  let median := targetLatencyK (0 : Float)
  let sigma := Float.log (targetLatencyK (1 : Float) / median)
  let mean := median * Float.exp (sigma*sigma/2)
  let second := median * median * Float.exp (2*sigma*sigma)
  let reference := second / mean
  let tracking := cfg.rate / (kn.ermRoundDur * reference)
  let book := {small with weights := {costs with tracking := tracking}}
  let capped := {book with knobs := {book.knobs with maxLat := reference/2}}
  check (close (carryReference small.knobs.maxLat * mean) second &&
      !close (median * mean) second && close (initialShare cfg book) 0.5 &&
      close (initialShare cfg capped) 0.25 && !allowDownwardJump cfg book &&
      tracking * book.knobs.maxLat * kn.ermRoundDur > replacePrice cfg book)
    "price tracking per second of excess, clip short horizons and reject a full-horizon jump"
  -- Empty, full, empty, full spends exactly two horizons in two
  -- revisions. Dropping one revision would violate this allowance.
  let nilLevels : List (Fin 2 × Float) := [(0,0),(1,0)]
  let fullCost := addedDelay [] high + addedDelay high nilLevels + addedDelay nilLevels high
  check (close (fillStep cfg small) 0.5 && close fullCost (2 * (1 + 2 * fillStep cfg small)) &&
      fullCost > 2 * (1 + fillStep cfg small) &&
      close (fillStep cfg gradual) (drainStep gradual / (1 + drainStep gradual)) &&
      fillStep cfg gradual < drainStep gradual)
    "an opposite move can release delay but cannot refill at the same time"

/-- Check the sampler against the unit-variance exponential covariance,
including two points in one half-cell and points in adjacent cells.
Straight-line interpolation fails the variance check at short timescales. -/
private def testOU (check : Bool → String → IO Unit) : IO Unit := do
  let m : Mesh := ⟨-1, 1, 2⟩
  let seed : Rng := ⟨0⟩
  let tiny := 1 / ((2 : Float) ^ 56)
  check ((OU.transition tiny).noise > 0 && (OU.midpoint tiny).noise > 0)
    "slow OU paths must retain innovations even when exp(-step) rounds to one"
  let samples := 16384
  -- A product of two standard Gaussian values has variance at most two.
  let tol := 6 * Float.sqrt (2 / samples.toFloat)
  for tau in [0.125, 1.0] do
    let mut variance := 0.0
    let mut inside := 0.0
    let mut outside := 0.0
    let mut endpoints := 0.0
    let mut linear := 0.0
    for i in [:samples] do
      let path := ou m (seed.split i) tau
      let mid := path (-0.5)
      let l := path (-1)
      let r := path 0
      let a := path (-0.75)
      let b := path (-0.625)
      let c := path 0.25
      variance := variance + mid*mid
      inside := inside + a*b
      outside := outside + mid*c
      endpoints := endpoints + mid*l
      linear := linear + ((l+r)/2)^2
      check (mid == path (-0.5) && a == path (-0.75) && b == path (-0.625))
        "OU queries must return the same draw after exploring another branch"
    let withinTolerance (v lag : Float) := (v / samples.toFloat - Float.exp (-lag/tau)).abs < tol
    check (withinTolerance variance 0 && withinTolerance inside 0.125 && withinTolerance outside 0.75 &&
      withinTolerance endpoints 0.5 && !withinTolerance linear 0)
      "OU values must have stationary variance and the correct joint second moments"
    IO.println s!"OU step/tau {m.dt/tau} midpoint second moment {variance/samples.toFloat} (target 1), linear interpolation {linear/samples.toFloat}"

/-- A continuous pulse vanishes at both ends of the cell. The proposal
rate is 3 and the acceptance probability is 4t(1−t), so the integrated
rate up to t is 6t²−4t³. Check counts, absence of events, service marks
and invariance to unused mesh cuts on the same supplied path. -/
private def testCox (check : Bool → String → IO Unit) : IO Unit := do
  let m : Mesh := ⟨0, 1, 1⟩
  let fine : Mesh := ⟨0, 1/8, 8⟩
  let sw : Jumps Nat := {init := 0}
  let seed : Rng := ⟨0⟩
  let p : Cox.Regime Float := ⟨3/4, 1/4, 1/16, 5/16⟩
  let finish : Jumps Float := {init := 0.3}
  check (released finish 0.035 == released finish 0.036 && released finish 0.4 == 0.4)
    "a common FIFO finish must preserve callback order"
  let pulse (t : Float) := p.cap * 4*t*(1-t)
  check (p.rate == 3 && p.select (p.cap/2) (1/16) == some .first &&
      p.select (p.cap/2) (1/8) == some .second && p.select (p.cap/2) (1/2) == none &&
      p.select 0 0 == none)
    "the uniform mark must select the two duration laws and reject the rest"
  let samples := 16384
  let mut count := 0
  let mut early := 0
  let mut empty := 0
  let mut work := 0.0
  for i in [:samples] do
    let run mesh := queueFinishes mesh sw (seed.split i) (fun _ => p) pulse
    let a := run m
    let b := run fine
    let n := a.times.size
    check (b.times.size == n) "unused mesh cuts changed the number of queue arrivals"
    count := count + n
    early := early + a.count (1/4)
    if n == 0 then empty := empty + 1
    for j in [:n] do
      check (a.times[j]! == b.times[j]! && a.vals[j]! == b.vals[j]!)
        "unused mesh cuts changed a queue arrival or duration"
      work := work + (a.vals[j]! - max a.times[j]! (a.mark j))
  let n := samples.toFloat
  let near (x mean variance : Float) := (x/n - mean).abs < 6 * Float.sqrt (variance/n)
  let prob := Float.exp (-2)
  -- Compound Poisson variance = expected count × second moment of one mark.
  let workVar := 2 * 2 * (p.weight*p.first^2 + (1-p.weight)*p.second^2)
  check (near count.toFloat 2 2 && near early.toFloat (5/16) (5/16) &&
      near empty.toFloat prob (prob*(1-prob)) && near work (2*p.mean) workVar)
    "queue proposals must be thinned with the load at the candidate time"
  IO.println s!"Cox pulse arrivals {count.toFloat/n} (target 2), empty {empty.toFloat/n} (target {prob}), work {work/n} (target {2*p.mean})"

/-- Analytic integrated-hazard checks. One cell contains multiple regimes.
The middle regime alone generates events in the second and third tests. -/
private def testRegimeTiming (check : Bool → String → IO Unit)
    (close : Float → Float → Bool) : IO Unit := do
  let m : Mesh := ⟨0, 1, 1⟩
  let sw : Jumps Nat := ⟨0, floats [1/4, 1/2, 3/4], #[1,2,3]⟩
  let targets := targetPath ⟨sw, #[#v[0], #v[1], #v[-1], #v[0]]⟩
  let fixed := targetPath ⟨{init := 0}, #[#v[0]]⟩
  check (close (targets 0) population.target.median && close (targets (1/4))
      (population.target.median * Float.exp population.target.logSd) &&
      close (targets (1/2)) (population.target.median / Float.exp population.target.logSd) &&
      targets (1/2) == targets (5/8) && fixed 1 == targets (3/4))
    "target marks change at each switch and remain fixed between switches"
  let seed : Rng := ⟨1⟩
  let h := (seed.nextExp 1).1
  let rate t := match sw.get t with
    | 0 => h
    | 2 => 6*h
    | _ => 0
  let draws := poisson m sw.times seed 0 rate fun _ n r => (some (n+1), r)
  -- h/4 spent before the pause, then 3h/4 at rate 6h.
  check (draws.times.size > 0 && close draws.times[0]! (5/8) && draws.count 1 == draws.count (3/4))
    "a rate change must preserve residual hazard through an inactive regime"
  let h' := ((seed.nextExp 1).2.nextExp 1).1
  let path := redraw m sw seed fun t => if sw.get t == 1 then 8*h' else 0
  check (path.times.size > 0 && close path.times[0]! (3/8) && path.count 1 == path.count (1/2))
    "a redraw regime inside a mesh cell cannot be skipped"
  -- Leave the active regime during the first job. With no more arrivals,
  -- the remaining work must drain at unit speed, even after the switch.
  let d := 1 / (16 * h)
  let work := (((seed.nextExp 1).2.nextUniform).2.nextExp d).1
  let exitT := 3/8 + min (work/2) (1/8)
  let short : Jumps Nat := ⟨0, floats [1/4, exitT], #[1,2]⟩
  let load t : Float := if short.get t == 1 then 1/2 else 0
  let params t := Cox.single (load t) d
  let q := queue m short seed params load
  let stale := queue m ⟨0, FloatArray.empty, #[]⟩ seed params load
  check (q (1/4) == 0 && q exitT > 0 && stale exitT == 0 &&
      close (q (exitT + q exitT / 2)) (q exitT / 2))
    "a switch must update Cox intensity without resetting unfinished work"

private def testClockTerms (cfg : AlgConfig (Fin 3) 2 Float) (p : DerivedParams Float)
    (old : List (Fin 2 × Float)) (check : Bool → String → IO Unit)
    (close : Float → Float → Bool) : IO Unit := do
  let kn := p.knobs
  let controller (x y : Float) :=
    (deriveParams cfg p.lookahead ⟨x,x,x,y,x⟩ kn).playout
  let step (ctrl : Playout Float) :=
    (playSampleStep kn.speedBound ctrl (fun _ => true) 2 (some (0,0,0,8)) 1).2
  let a := controller 1 1
  let b := controller (1/4) (1/4)
  let changed := controller (1/4) 1
  check (a.gain > 0 && close a.gain b.gain && step a == step b &&
    changed.gain < a.gain && step changed != step a)
    "rescaling all prices preserves the playback correction, changing their ratio must affect it"
  check (close (controller 1 0).gain 1 &&
    (controller 0 1).gain == 0 && (controller 0 0).gain == 0 &&
    step (controller 0 0) == some 1)
    "zero roughness uses the speed interval, zero position price keeps the initial pace"
  -- A nonzero incoming pace distinguishes velocity feedback from a
  -- proportional position correction. Saturate in both directions.
  check (close (regulatedPace (1 : Float) 0.5 0.25 0) 0.125 &&
      close (regulatedPace (1 : Float) 0.25 0 (-100)) (-0.5) &&
      close (regulatedPace (1 : Float) 0.25 0.75 100) 1 &&
      close (regulatedPace (1 : Float) 1 (-1) 2) 1 &&
      close (regulatedPace (1 : Float) 0 0.25 100) 0.25)
    "feedback, change and speed projections, and both limiting prices"
  let carried : Playout Float := ⟨0.5,0,8,0⟩
  let first := playSampleStep 1 carried (fun _ => true) 2.5 (some (0,0,0,8)) 1
  let second := playSampleStep 1 carried (fun _ => true) 2.25 first.1 2
  let blocked := playSampleStep 1 carried (fun _ => false) 2.25 first.1 2
  let restart := playSampleStep 1 carried (fun _ => true) 3.5 blocked.1 3
  check (first.1 == some (1,1.25,0.25,8) && second.1 == some (2,2.375,0.125,8) &&
      blocked == (first.1, none) && restart.1 == some (3,3.5,0.25,8) &&
      (playSampleStep 1 carried (fun _ => true) 4.5 restart.1 4).2 == some 4.625)
    "preserve the last pace across a gap and use it on the next continuous sample"
  let retry := playSampleStep 1 carried (fun x => x == 6) 6 blocked.1 3
  check (retry.1 == some (3,6,0.25,7.25) &&
      (playSampleStep 1 carried (fun _ => true) 7 retry.1 4).2 == some 7.125)
    "a fallback jump must neither reset the pace nor infer a new pace from the jump"
  check (close (regulationGain (1 : Float)) (1 - ((1 + Float.sqrt 17 -
      2 * Float.sqrt ((1 + Float.sqrt 17) / 2)) / 4)^2) &&
      regulationGain (1e-24 : Float) > 0)
    "Riccati damping and a price ratio below the precision of subtracting from one"
  let accepts (rtt slope age : Float) :=
    let st : AlgState (Fin 3) 2 Float := { AlgState.init kn.latGrid with
      edges := [(1,⟨0,slope,0,rtt⟩)], levels := old }
    (syncInfoFor p st 1 age).ready
  let limit := 2 * p.syncBudget
  check (close p.syncBudget (min kn.maxLat (Float.sqrt (2 / kn.syncRisk))) &&
    accepts limit 0 0 && !accepts (limit + 1) 0 0 &&
    !accepts limit p.syncSlopeCap 1 && !accepts limit (-p.syncSlopeCap) 1 &&
    !accepts 0 0 (p.fenceAge+1)) "uncertainty budget, extrapolation and freshness"
  let offered : AlgState (Fin 3) 2 Float := {AlgState.init kn.latGrid with
    levels := old, edges := [(1,⟨0,0,0,limit⟩)]}
  let restricted := {p with syncBudget := p.syncBudget/2}
  let info := syncInfoFor restricted offered 1 0
  let packet : AlgMsg (Fin 3) 2 Float := .audio 7 9 2 1 true info
  let batch : AlgAction (Fin 3) 2 Float :=
    ⟨[(1,packet,some (7,0)), (2,packet,some (7,0)), (1,packet,some (6,1)),
      (1,.sync info,none)],[1],[(0,2)]⟩
  let raised := setAdmission 1 true batch
  let bits (a : AlgAction (Fin 3) 2 Float) := a.sends.map fun (_,msg,code) =>
    (match msg with | .audio _ _ _ _ _ i | .sync i => i.ready | _ => false,code)
  check (admissionOffer p offered 1 0 == some (true,p.syncBudget) &&
    admissionOffer restricted offered 1 0 == some (false,p.syncBudget) &&
    admissionOffer p offered 2 0 == none && admissionOffer p offered 1 (p.fenceAge+1) == none &&
    admissionOffer p {offered with levels := []} 1 0 == none &&
    admissionOffer p {offered with edges := [(1,⟨0,0,0,2*kn.maxLat+1⟩)]} 1 0 == none &&
    bits raised == [(true,some (7,0)), (false,some (7,0)), (true,some (6,1)), (false,none)] &&
    bits (setAdmission 1 false raised) == bits batch && raised.timers == batch.timers &&
    raised.plays == batch.plays) "one admission affects only the host's transmitted audio and repairs"
  -- At zero slope the admission test can bind before the age test
  -- or vice versa. Move each limit independently to detect double charging.
  let narrow := { p with syncSlopeCap := 0, syncBudget := 1 }
  let wide := { narrow with syncBudget := 2 }
  let short := { wide with knobs := {kn with syncWin := 4} }
  check (close (clockTerms cfg narrow 0).network 1 &&
    close (clockTerms cfg wide 0).network (kn.syncWin / 8) &&
    close (clockTerms cfg short 0).network (short.knobs.syncWin / 8) &&
    close (clockTerms cfg { short with knobs := {short.knobs with maxLat := 0.25} } 0).network 0.25 &&
    close (clockTerms cfg { short with knobs := {short.knobs with rttFloor := 1.5} } 0).network 0.75)
    "clock radius must respect admission, probe age, RTT limit and the measurement floor"
  let sameHost := { cfg with host := fun _ => cfg.sender }
  let gated := { p with syncErrGate := 1, knobs :=
    { kn with maxLat := 3, lqrClampDur := 2, lqrGateFrac := 1 } }
  let pi := Float.acos (-1)
  let zeroMoment := foldedLaplace pi 0 0
  let middle := foldedLaplace pi 1 6
  let outer := foldedLaplace pi 40 0
  -- At x = 40 the two factors exp(800) and Φ(-40) overflow and
  -- underflow separately. The outer tails must cancel before evaluation.
  check (zeroMoment == (1,1) && splitShareLower pi 0 0 == 1/2 &&
    1/2 < middle.1 && middle.1 ≤ middle.2 && middle.2 < 1 &&
    0 < outer.1 && outer.1 < outer.2 &&
    close outer.1 (2 * Float.sqrt (2/pi) / (40 + Float.sqrt 1604)) &&
    close outer.2 (2 * Float.sqrt (2/pi) / (40 + Float.sqrt 1602)))
    "folded Gaussian transform at zero, inside the CDF expansion and beyond exponential range"
  let first := (foldedLaplace pi (1/2) 6).1
  let share := splitShareLower pi 1 6
  check (close share (first*first / (1+middle.2)) && share > 1/2 - Float.sqrt (splitMomentCap 1) &&
    share < 1/2 && first*first / middle.2 > 1/2)
    "the smaller fraction improves on RMS, omitting the one in its denominator breaks the half bound"
  let retained := clockReserve 1 cfg.rate { p.weights with sync := 4*cfg.rate, missed := 1 }
  let mean := propagationMeanLower pi (1-retained) 1
  let rms := fixedClockRms pi 1 retained 1 1
  let grid := clockSaving 1 retained 1 (fun cap => propagationMeanLower pi cap 1)
  let saved := gatedClockSaving pi 1 retained 1 1
  -- Here the clipping threshold is 1, the admission threshold is 1
  -- and the entire available square is 3/4. The same tail appears
  -- in both terms, so its two coefficients must sum to 3/4.
  let q := clockShare pi 1
  let mass := longRttMass pi 1 1
  let early := admittedRttMeanLower pi 1 1 - truncatedRttSqUpper pi 1 1 / 4
  let late := excludedClockSaving pi 1 (1/2) 1 1
  let analytic := q * clockMomentSaving pi 1 (1/2) 1 + late
  check (0 < q && q < 1 && mass > 0 && late > 0 && early > 0 &&
      close analytic (q*early + 3*mass/4) &&
      analytic < q * clockMomentSaving pi 1 (1/2) 1 + 3*mass/4 &&
      clockMomentSaving pi 1 1 1 == 0 && excludedClockSaving pi 1 1 1 1 == 0)
    "charging the full excluded mass after the directional saving must overcount the tail"
  let path (d : Float) (pairs : Nat) := clockSaving 5 1 pairs (fun cap => min cap d)
  check (path 0 3 == 0 && path 1 3 == 9 && path 4 3 == 24 && path 7 3 == 24 &&
    path 1.5 0 == 9 && path 1.5 3 == 12.5 && path 1.5 7 == 12.75 &&
    clockSaving 5 5 3 (fun cap : Float => min cap 2) == 0)
    "clock integration must stop at the reserve and undercharge an interior deduction"
  -- At d = 1.5 the true saving is 5² − 3.5². Moving each observation
  -- one step to the right overstates it even with the same end cap.
  let exactSaving : Float := 5*5 - 3.5*3.5
  let shiftedCaps := clockSaving 5 1 3 (fun cap : Float => min (cap+1) 1.5)
  check (close (exactSaving - path 1.5 3) (1/4) && shiftedCaps > exactSaving)
    "shifted cap observations must violate the squared clock deduction"
  -- A lower estimate may decrease with the cap even though the true
  -- clipped mean is increasing. Test both choices of the maximum.
  let endpoint := clockSaving 5 1 1 (fun cap : Float => if cap == 4 then 1 else 0)
  let interior := clockSaving 5 1 1 (fun cap : Float => if cap == 2 then 1 else 0)
  check (endpoint == 6 && interior == 4)
    "a weak estimate at one cap must not erase a stronger endpoint or interior bound"
  check (clippedRttMeanLower pi 0 1 == 0 && clippedRttMeanLower pi (-1) 1 == 0 &&
    clippedRttMeanLower pi (1-retained) 1 > admittedRttMeanLower pi (1-retained) 1)
    "a long path still contributes the cap to the clipped RTT mean"
  -- At one pair there are two trapezoids. Compare their coefficients
  -- directly, without assuming monotonicity of the mean estimate.
  let half := (1-retained)/2
  let midpoint := propagationMeanLower pi half 1
  let integrated := (2*retained + half)*mean + (2*half)*midpoint
  check (clockReserve 1 cfg.rate { p.weights with sync := 0 } == 1 &&
    clockReserve 1 cfg.rate { p.weights with sync := 1, missed := 1 } == 1 &&
    close retained (Float.sqrt (Float.exp maxClockLogRateK) / 2) &&
    fixedClockRms pi 1 1 1 1 == 1 && fixedClockRms pi 0 0 1 1 == 0 &&
    mean > 0 && retained < rms && rms < 1 && close (1-rms*rms) saved &&
    grid ≤ saved && close grid (max ((1+retained)*mean) integrated))
    "retain the skip price, and deduct only a lower bound on the squared error saved"
  check (close (guardLatency gated) 4 && close (guardLatency { gated with syncErrGate := 3 }) 5 &&
    close (lateRms sameHost p p.weights pi 1 0) (Float.exp maxClockLogRateK * (timestampFrameSq sameHost kn 0).sqrt) &&
    lateRms sameHost p p.weights pi 1 0 < lateRms cfg p p.weights pi 1 0 &&
    close (speakerMean fun r : Fin 2 => if r == 0 then 1 else 3) 2)
    "timing must use both latency guards, both devices and the selected speaker's clock"
  let pair := { gated with weights := { gated.weights with
      sync := 4, latency := 1, tracking := 0, missed := 0 } }
  let free := { pair with weights := { pair.weights with sync := 0, tracking := 1 } }
  let common := { pair with weights := { pair.weights with latency := 0 } }
  let steep := {pair with weights := {pair.weights with
    missed := pair.weights.sync / cfg.rate, tracking := cfg.rate}}
  let priced := {pair with weights := {pair.weights with
    missed := 1 / cfg.rate}}
  let tie := {pair with
    knobs := {pair.knobs with latGrid := 2, maxLat := 2}
    weights := {pair.weights with tracking := 1, missed := 1 / cfg.rate}}
  let strict := {tie with weights := {tie.weights with sync := tie.weights.sync + 1}}
  check (gridTimingPrice tie == tie.weights.sync && commandRadius cfg tie > 0 &&
    commandRadiusCap cfg strict > 0 && commandRadius cfg strict == 0 &&
    commandRadius cfg {strict with knobs := {strict.knobs with latGrid := 3}} > 0)
    "only strict domination on the actual grid eliminates the command spread"
  let edge : DerivedParams Float := {priced with
    syncErrGate := 2
    knobs := {priced.knobs with
      maxLat := 4, latGrid := 4, lqrGateFrac := 1, speedBound := 1/2, ermRoundDur := 2}}
  let split := splitCeiling 2 edge
  let widen : DerivedParams Float := {edge with knobs := {edge.knobs with ermRoundDur := 3}}
  check (splitCeiling 2 {edge with weights := {edge.weights with sync := 8}} == 1/4 &&
      splitCeiling 2 {edge with weights := {edge.weights with sync := 9}} == 0)
    "the first grid step is retained at exact equality in the split test"
  check (split == 1/4 && preservesSplit edge split &&
      commandRadius cfg edge == split/2 && commandRadiusCap cfg edge > split/2 &&
      !preservesSplit widen split &&
      gridSnap widen (split+drainStep widen) > max split (gridSnap widen (drainStep widen)) &&
      commandRadius cfg widen == commandRadiusCap cfg widen)
    "reject a split interval amplified by a rounded rise"
  let between := {edge with weights := {edge.weights with missed := 2/cfg.rate}}
  check (close (commandLimit cfg edge) 1 &&
    close (commandLimit cfg between) 1 &&
    close (commandLimit cfg {between with weights := {between.weights with sync := 0}}) 1 &&
    commandLimit cfg between < 2 && gridPoint 4 (4 : Float) 3 > 2 &&
    close (commandLimit cfg {priced with weights := {priced.weights with missed := 0}}) 0 &&
    close (commandLimit cfg {priced with weights := {priced.weights with tracking := 1}})
      priced.knobs.maxLat &&
    close (commandLimit cfg common) common.knobs.maxLat &&
    latencySeconds cfg priced < guardSeconds priced)
    "clip at one speaker's budget even with zero sync price, and retain the last affordable grid point"
  check (close (deadlineCeiling cfg tie 2 (1/2)) (1 + 2.25) &&
    close (deadlineCeiling cfg tie (1/2) 2) (2 + 2.25) &&
    close (deadlineCeiling cfg tie (1/2) (1/2)) 1)
    "missing early retains tracking, while a late deadline can cost more than silence"
  let noMiss := {steep with weights := {steep.weights with missed := 0}}
  check (close (commandRadius cfg free) (free.knobs.maxLat / 2) &&
    close (commandLimit cfg pair) 0 && close (commandRadius cfg pair) 0 &&
    close (missSpreadBudget cfg steep) (pair.weights.sync/2) &&
    close (missSpreadBudget cfg noMiss) 0 &&
    close (commandRadius cfg steep) (Float.sqrt
      ((missSpreadBudget cfg steep + holdBudget cfg steep) / (2 * steep.weights.sync))) &&
    close (commandRadius cfg noMiss) 0 &&
    close (commandRadius cfg common) 0 &&
    close (syncRadius cfg free) ((guardSeconds free + Float.exp maxClockLogRateK / cfg.rate) / 2) &&
    syncRadius cfg common > syncRadius cfg pair)
    "cap stationary misses by silence and allow for the hold budget"
  let mixed := {cfg with host := fun r => if r == 0 then cfg.sender else cfg.host r}
  let early := Float.exp maxClockLogRateK / cfg.rate
  let later := {common with knobs := {common.knobs with maxLat := 2 * common.knobs.maxLat}}
  let stretch := Float.exp maxClockLogRateK
  let gate := common.knobs.lqrGateFrac * common.syncErrGate
  check (commandLimit cfg common < commandLimit cfg later &&
    latencySeconds cfg common < latencySeconds cfg later &&
    close (syncRadius cfg later) (stretch * gate + early) &&
    close (syncRadius cfg common) (syncRadius cfg later) &&
    close (coordinatedRadius cfg edge) (stretch * (split/2 + 2) + early) &&
    close (syncRadius cfg pair) (stretch * gate/2 + early) &&
    !close (syncRadius cfg later) (stretch * (gate + (stretch-1)*later.knobs.maxLat) + early))
    "common sender delay cancels from command spread, absolute latency still grows"
  let width := latencySeconds cfg narrow + early
  check (close (2 * crossingRadius mixed narrow) (width + Float.exp maxClockLogRateK) &&
    close (2 * crossingRadius sameHost narrow) width &&
    !close (2 * crossingRadius mixed narrow) (width + 2 * Float.exp maxClockLogRateK) &&
    !close (2 * crossingRadius mixed narrow) (width + Float.exp maxClockLogRateK / 2) &&
    crossingFloor mixed narrow {p.weights with sync := 0} 1 ≥ syncRadius mixed narrow + Float.exp maxClockLogRateK)
    "the common interval needs the largest fixed allowance once and must preserve the skip credit"
  let s := pair.weights
  let mid := crossingRadius mixed narrow
  let shift := timingShift s
  let premium := crossingPremium mixed narrow s
  let endpoint (b y : Float) := s.sync * (y-b)^2 + s.latency * (mid+y)
  let total := s.sync * mid^2 + premium
  let costly := {s with missed := (total + 1) / cfg.rate}
  check (close shift (1/8) && close (endpoint shift mid) total &&
    close (endpoint shift (-mid)) total &&
    endpoint 0 mid > total && endpoint (shift+shift) (-mid) > total &&
    total < playbackRateCap costly.missed cfg.rate &&
    close (s.sync * mid^2 + crossingPremium mixed narrow costly)
      (playbackRateCap costly.missed cfg.rate) &&
    timingShift free.weights == 0 && timingShift common.weights == 0)
    "the shifted center must balance both endpoints and still pay for skipped frames"
  let (sy, lt, tr) := timingCharges cfg free free.weights pi 1
  check (close (timingFrameRate cfg free free.weights pi 1)
    (sy + lt + tr + speakerMean (skipRemainder cfg free free.weights)))
    "a zero sync price must keep the separate frame bill"
  let two := {p with
    knobs := {kn with latGrid := 1, maxLat := 1}
    weights := {p.weights with latency := 3/4, tracking := 0, missed := 1/cfg.rate}}
  let erasures : List (List Float) := List.replicate 2 [1, 1/2]
  let offer := commonOffer cfg two 0 erasures erasures
  let allMiss : List (List Float) := List.replicate 2 [1,1]
  let noneMiss : List (List Float) := List.replicate 2 [0,0]
  let blocked := commonOffer cfg two 0 allMiss allMiss
  check (offer.ordinary == 0 && offer.covered == 1 && close offer.gain (1/8) &&
    close offer.coveredCost (7/8) && blocked.ordinary == blocked.covered &&
    close blocked.coveredCost 1 && close blocked.gain 0 &&
    close (commonCosts cfg two 0 noneMiss noneMiss 1).2 (3/4))
    "a sure miss removes timing charges, changing the best offer only for a strict gain"
  check (offer.priced 0 && close offer.extraTiming 0 && close offer.alternativeTiming (3/8) &&
    !(commonOffer cfg two 0 noneMiss allMiss).priced 0)
    "the alternative's excess timing covers the ranking change and a missing charge fails the check"
  let missOnly := { p.weights with missed := 1, sync := 0, latency := 0, tracking := 0 }
  let trackOnly := { missOnly with tracking := 1, missed := 0 }
  let span := guardSeconds gated + Float.exp maxClockLogRateK / cfg.rate
  let underpaid := { missOnly with tracking := cfg.rate / span^2 }
  check (useTargetMoments cfg gated trackOnly 0 &&
    close (2 * trackingFloor cfg gated trackOnly 0) span &&
    trackingRadius cfg gated trackOnly 0 < span &&
    !useTargetMoments cfg gated underpaid 0 &&
    close (trackingRadius cfg gated underpaid 0) span &&
    close (trackingFloor cfg gated underpaid 0) span)
    "using the target moments must still pay for a missed frame at the midpoint"
  let half := { missOnly with latency := cfg.rate / (2 * guardLatency p) }
  let full := cfg.rate * Float.exp maxClockLogRateK
  check (close (skipRemainder cfg p missOnly 0) full &&
    close (skipRemainder sameHost p half 0) (full / 2) &&
    skipRemainder cfg p half 0 < skipRemainder sameHost p half 0 &&
    skipRemainder cfg p { half with missed := 0 } 0 == 0 &&
    skipRemainder cfg p { half with latency := 2 * half.latency } 0 == 0)
    "source skips must use the unused timing allowance only at the skipping speaker"
  check (timingFrameSq sameHost p 0 0 == 0 &&
    close (timingFrameSq sameHost p 0 1) (timestampFrameSq sameHost kn 0) &&
    close (Unisono.Solutions.Tight.startupClockError sameHost p 0)
      (Unisono.Solutions.Tight.startupDeviceError sameHost p 0) &&
    timingFrameSq cfg p 0 0 > 0)
    "a sender-local device still pays for both timestamps but has zero clock correction"

private def testPropagation (cfg : AlgConfig (Fin 3) 2 Float) (prefixPath : Sample 3 2)
    (check : Bool → String → IO Unit) (close : Float → Float → Bool) : IO Unit := do
  let global := (networkDraw ⟨42⟩ 0).1
  let offsets := propagationDraw cfg ⟨42⟩ global 1 0
  let excluded := propagationDraw cfg ⟨42⟩ global 0 0
  for r in List.finRange 2 do
    let i := cfg.sender
    let j := cfg.host r
    let some f := prefixPath.links[i][j] | throw (IO.userError "Missing test link")
    let some b := prefixPath.links[j][i] | throw (IO.userError "Missing reverse test link")
    check (prefixPath.channelBase i i == 0 && prefixPath.channelBase j i == b.base &&
        b.base > 0) "Channel time uses propagation to the sender only on remote links"
    check (some offsets[r].offset == gatedOffset (1 : Float) f.base b.base &&
      offsets[r].offset != 0 && offsets[r].charge > 0 && offsets[r].forward == f.base &&
      excluded[r] == ⟨offsets[r].score,0,0,0,offsets[r].inverseSq,false,0,f.base⟩ &&
      offsets[r].beacon > 0 && !offsets[r].driftRisk && close (offsets[r].inverseSq * square (f.base + b.base)) 1 &&
      offsets[r].nic == ((prefixPath.hosts[i].txNic + prefixPath.hosts[j].rxNic) +
        (prefixPath.hosts[j].txNic + prefixPath.hosts[i].rxNic)) / 2)
      "marginal propagation must reproduce both directions and the gate in the full replay"
  let artificial : Vector PropagationSample 2 := #v[⟨0,1,1,0,0,false,0,0⟩,⟨0,-1,3,0,0,false,0,0⟩]
  check (propagationCharge cfg artificial == 1 &&
      propagationCharge {cfg with host := fun _ => 1} artificial == 0 &&
      propagationCharge cfg excluded == 0 && splitChargeError (0 : Float) == 0 &&
      0 < splitChargeError (0.9 : Float) &&
      splitRefinedCap (0 : Float) == 0 && 0 < splitRefinedCap (0.9 : Float) &&
      splitRefinedCap (0.9 : Float) < splitMomentCap 0.9 &&
      close (splitCharge 2 0.9) (4 * splitRefinedCap 0.9))
    "average split innovations only between distinct hosts and square the admitted RTT"

private def testRenewalForecast (cfg : AlgConfig (Fin 3) 2 Float) (p : DerivedParams Float)
    (check : Bool → String → IO Unit) (close : Float → Float → Bool) : IO Unit := do
  let lo := (linkForecast p.knobs.bayesMinZ).chStormRho
  let hi := (linkForecast (max p.knobs.bayesMinZ p.knobs.bayesMaxZ)).chStormRho
  let collapsed := {p.knobs with bayesMinZ := p.knobs.bayesMaxZ, bayesMaxZ := p.knobs.bayesMinZ}
  let extreme := (linkForecast collapsed.bayesMinZ).chStormRho
  check (peakLoad p.knobs == max lo hi && peakLoad collapsed == extreme &&
      close (replacementLimit p.knobs) (min 1 ((1+population.lossLoadCap)*max lo hi) +
        min 1 ((1+population.lossLoadCap)*forecastChannelLoad)) &&
      peakLoad p.knobs > min lo hi)
    "using only the low endpoint must fail and a reversed clamp must collapse to its lower limit"

  -- Half the paths survive to the end. Averaging over the whole
  -- round must retain more reports than pricing just its endpoint.
  let z := Float.log 2
  let tiny := (1 : Float) / 2^60
  check (renewalOdds (0 : Float) == 0 && close (renewalOdds z) (2*z-1) &&
      tiny/2 ≤ renewalOdds tiny && renewalOdds tiny ≤ tiny &&
      close (renewalOdds (1000 : Float)) 999)
    "uniform request time, vanishing hazard and saturated renewal"
  let kn := p.knobs
  let k := max 1 kn.priorBlocks
  let n := cfg.capBlock
  let localCfg := { cfg with host := fun _ => cfg.sender }
  check (forecastBlocks localCfg p 0 n == k && forecastBlocks cfg p 0 0 == k)
    "local and empty windows keep the original prior"
  let x := pathRenewalRate * kn.ermRoundDur
  let mass := forecastBlocks cfg p 0 n
  let fresh := n.toFloat / (n+k).toFloat * (1-Float.exp (-x)) / x
  let w := forecastWeight p n
  let loss (m : Nat) := (fresh - n.toFloat / (n+m).toFloat).abs
  check (close w fresh && k < mass && loss mass ≤ loss (mass-1) && loss mass ≤ loss (mass+1))
    "the chosen model count must match the fractional probability at least as well as either neighbor"
  -- At a desired weight of 0.41, the reciprocal step from 1/2 to
  -- 1/3 must round down in weight even though 1/0.41 is below 2.5.
  check (nearestModelCount 1 1 (0.41 : Float) == 2 &&
      nearestModelCount 1 1 (0.42 : Float) == 1 &&
      nearestModelCount 1 2 (5/12 : Float) == 3 &&
      nearestModelCount 1 3 (0.675 : Float) == 1)
    "check the midpoint in weight space and ties favoring the smaller model count"
  let d := (n + lowerModelCount k n w).toFloat
  let expected := forecastMissPrice cfg p * (n.toFloat/d - n.toFloat/(d+1))/2
  check (reportRounding localCfg p 0 n == 0 && reportRounding cfg p 0 0 == 0 &&
      close (reportRounding cfg p 0 n) expected && 0 < expected &&
      loss mass ≤ n.toFloat/(2*d*(d+1)) + 1e-12)
    "price at most half a reciprocal step"
  check (n.toFloat/(2*d*(d+1)) < loss k)
    "ignoring the renewal adjustment must violate the allowance in this case"
  let bound (m : Nat) :=
    let d := (k+m).toFloat
    m.toFloat / (2*d*(d+1))
  check (close (forecastMissPrice cfg p * bound k) (timerRoundingCap cfg p) &&
      close (bound k) (bound (k+1)) && bound (k-1) < bound k && bound (k+2) < bound k)
    "the reciprocal half-step peaks at exactly the two adjacent base counts"
  let filled := (AlgSpeakerStats.empty kn.latGrid)
  let a := {filled with total := n, counts := filled.counts.set 0 n}
  let b := {filled with total := n, unrecovered := n}
  let risk := fun st => (speakerDeliveryForecast cfg p [] 0 st).getLast?.getD 0
  check (close (risk b - risk a) (n.toFloat / (n+mass).toFloat))
    "all-success and all-lost windows must differ by the retained observation weight"

private def testDeliveryReports (cfg : AlgConfig (Fin 3) 2 Float) (p : DerivedParams Float)
    (check : Bool → String → IO Unit) (close : Float → Float → Bool) : IO Unit := do
  testRenewalForecast cfg p check close
  let kn := {p.knobs with latGrid := 2, maxLat := 1}
  let params := {p with knobs := kn}
  let read (xs : List Float) := xs.foldl (recordDelay kn) (AlgSpeakerStats.empty 2)
  let run := read [0,0,1,1]
  let separate := read [0,1,0,1]
  let parts := mergeStats 2 (read [0,0,1]) (read [1])
  check (run.counts == separate.counts && parts.counts == run.counts &&
      speakerMissFactor cfg params [] 0 0 run == speakerMissFactor cfg params [] 0 0 separate)
    "the same reported delays in different orders give the same service forecasts"
  -- Only the model at startup receives credit for provisioned copies.
  -- The reports already reflect the packets that arrived.
  let slots := p.arqReserve + p.cacheCap + freshSpan cfg + 1
  let yes := {params with retxMsgs := slots, retxFrames := slots * cfg.capBlock}
  let no := {yes with retxMsgs := slots - 1}
  check (speakerDeliveryForecast cfg yes [] 0 run == speakerDeliveryForecast cfg no [] 0 run)
    "provisioned copies after feedback must leave the conservative marginal forecast unchanged"

private def testBlockedPricing (cfg : AlgConfig (Fin 3) 2 Float) (p : DerivedParams Float)
    (edge : AlgEdgeEst Float) (check : Bool → String → IO Unit)
    (close : Float → Float → Bool) : IO Unit := do
  let costs := p.weights
  let kn := p.knobs
  let empty := AlgSpeakerStats.empty kn.latGrid
  let base := 2 * cfg.rate * kn.speedBound
  let gate := deriveParams cfg 2 { costs with sync := 1024 * cfg.rate } kn
  let atBudget := 2 * gate.syncBudget
  let row (rtt : Float) (st : AlgSpeakerStats Float) :=
    speakerMissRisk cfg gate [(1,{ edge with minRtt := rtt })] 0 st
  let over := atBudget + edge.minRtt
  let bad := [(1,{ edge with minRtt := over })]
  let recovery := speakerDeliveryForecast cfg gate bad 0 empty
  let locked := { gate with knobs := {kn with rttFloor := over} }
  check (row over empty == recovery.map (fun q => (1+q)/2) &&
    (row over empty).getLast?.any (fun q => 0.5 ≤ q && q < 1) &&
    speakerMissRisk cfg locked bad 0 empty == List.replicate (max 1 kn.latGrid + 1) 1 &&
    (row atBudget empty).getLast?.any (· < 1) &&
    (row over (recordDelay kn empty 0.01)).getLast?.any (· < 1) &&
    (speakerMissRisk cfg gate [] 0 empty).getLast?.any (· < 1))
    "allow recovery after a new probe unless the RTT floor itself precludes admission"
  let send (x y : Float) : AlgState (Fin 3) 2 Float :=
    { AlgState.init kn.latGrid with
      levels := [(0,0),(1,0)]
      edges := [(1,⟨0,0,0,x⟩),(2,⟨0,0,0,y⟩)] }
  let one := send over (2 * over)
  let tied := send over over
  let small := send atBudget over
  check (!(syncInfoFor gate one 1 0).ready &&
    !(syncInfoFor gate one 2 0).ready &&
    coldSyncBlocked cfg gate one.edges 0 empty && coldSyncBlocked cfg gate one.edges 1 empty &&
    admissionOffer gate one 1 0 == some (false,over/2) &&
    !(syncInfoFor gate tied 1 0).ready && !(syncInfoFor gate tied 2 0).ready &&
    (syncInfoFor gate small 1 0).ready && !(syncInfoFor gate small 2 0).ready &&
    !(syncInfoFor gate small 1 (gate.fenceAge+1)).ready &&
    !(syncInfoFor gate (send (3*gate.syncBudget) (4*gate.syncBudget)) 1 0).ready)
    "older peer commands can overlap even the unique shortest remote, and stale offers expire"
  let frame := cfg.capBlock
  let rx := { small with
    held := [(frame,2*frame)], capRef := some (frame,0,0)
    sync := some (syncInfoFor gate small 1 0), pongFence := some (0,0,0) }
  let cache (s : AlgState (Fin 3) 2 Float) := requestCache cfg gate 1 s 0 0 1
  check (frameHeld (cache rx) frame && (cache { rx with sync := none }).isEmpty &&
    (cache { rx with syncRxTime := 1 }).isEmpty && (cache { rx with pongFence := none }).isEmpty &&
    (cache { rx with capRef := none }).isEmpty && (requestCache cfg gate 1 rx 0 0 0).isEmpty)
    "a cached packet needs a fresh clock, fence, reference and at least one timely output"
  let callbacks : RequestLog := #[(0,rx.held),(1,[(0,frame)]),(2,rx.held)]
  check (firstRequest callbacks 0 frame == some 0 && firstRequest callbacks 1 frame == some 2 &&
    firstRequest callbacks 2 frame == some 2 && (firstRequest callbacks 3 frame).isNone &&
    (firstRequest #[] 0 frame).isNone && (firstRequest callbacks 0 (2*frame)).isNone)
    "look past an evicted block until a new eligible request, respecting event order"
  let level := physicalDelay cfg gate 0 0 0
  check (requestFits cfg gate 0 0 0 level &&
      !(requestFits cfg gate 0 0 (2 * cfg.outBlockDur 0) level))
    "the callback may spend the single request block already in the packet margin"
  let noTiming := { locked with weights := { gate.weights with latency := 0, tracking := 0 } }
  let heard := recordDelay kn empty 0.01
  check (decisionPriorCharge cfg noTiming bad 0 0 empty == 0 &&
    speakerMissFactor cfg noTiming bad 0 0 heard == row over heard &&
    speakerMissFactor cfg noTiming [] 0 0 empty == speakerMissRisk cfg gate [] 0 empty &&
    !coldSyncBlocked { cfg with host := fun _ => cfg.sender } gate [(cfg.sender,{ edge with minRtt := over })] 0 empty)
    "free timing leave risks unchanged and local devices never require sync admission"
  -- With a common deadline, playing the second receiver costs 3/4 of a
  -- miss. Charging the blocked one for latency too would make silence win.
  let pair := {gate with
    knobs := {kn with latGrid := 1, maxLat := 1, rttFloor := over}
    weights := {costs with
      sync := 2, latency := 3/4, tracking := 0, missed := 1/cfg.rate}}
  let cold := AlgSpeakerStats.empty 1
  let transient := { pair with
    knobs := { pair.knobs with rttFloor := kn.rttFloor }
    weights := { pair.weights with latency := 0 } }
  let priced := speakerMissFactor cfg transient bad 0 0 cold
  check (chooseBayesErmList cfg transient [priced, priced] 0 == [1,1] &&
    close (decisionPriorCharge cfg transient bad 0 0 cold) (priced.getD 0 1 - priced.getD 1 1))
    "a recoverable cold rejection can still justify prebuffering at both receivers"
  let rawRisk := speakerMissRisk cfg pair bad 0 cold
  let factor := speakerMissFactor cfg pair bad 0 0 cold
  let trials := [factor, [1,0]]
  let oldTrials := [rawRisk, [1,0]]
  let cost := evalBayesErmScoreList cfg pair trials 0
  check (rawRisk == [1,1] && factor == [1,1/4] && close (decisionPriorCharge cfg pair bad 0 0 cold) (3/4) &&
    chooseBayesErmList cfg pair oldTrials 0 == [0,0] &&
    chooseBayesErmList cfg pair trials 0 == [1,1] && close (cost [0,0]) 2 && close (cost [1,1]) (7/4) &&
    close (commonOffer cfg pair 0 trials oldTrials).gain 0)
    "the blocked receiver still misses, but its unplayed latency must not veto the other receiver"
  -- Once reports exist the risk can be fractional. A row with risk
  -- 1/2 and latency price 3/4 pays 7/8. Full timing would cost 5/4.
  let partialRisk := [1, 1/2]
  let adjusted := priceMisses cfg pair 0 partialRisk
  let partialRows := [adjusted, adjusted]
  let risks := [partialRisk, partialRisk]
  let known := recordDelay pair.knobs cold 1
  check (adjusted == [1, 1/8] && chooseBayesErmList cfg pair risks 0 == [0,0] &&
    chooseBayesErmList cfg pair partialRows 0 == [1,1] &&
    close (commonCosts cfg pair 0 partialRows risks 1).1 (7/8) &&
    close (commonOffer cfg pair 0 partialRows risks).gain 0 &&
    speakerMissFactor cfg pair bad 0 0 known ==
      priceMisses cfg pair 0 (speakerMissRisk cfg pair bad 0 known) &&
    speakerMissFactor cfg pair bad 0 0 known != speakerMissRisk cfg pair bad 0 known)
    "partial delivery must earn the same proportional credit after feedback"
  let misses := {pair with weights := {pair.weights with latency := 0}}
  let holes := priceMisses cfg misses 0 partialRisk
  check (holes == partialRisk && close (commonCosts cfg misses 0 [holes,holes] risks 1).1 (1/2) &&
      close (commonCosts cfg misses 0 [holes,holes] risks 1).2 (1/2))
    "without a timing credit the forecast prices every missed sample"
  let quadratic := { pair with weights := {pair.weights with latency := 0, tracking := 1} }
  check (missPriceShare cfg quadratic 1 0 == 1 &&
    close (missPriceShare cfg quadratic 1 1.5) (3/4) && missPriceShare cfg quadratic 1 3 == 0 &&
    missPriceShare cfg {pair with weights := {pair.weights with missed := 0}} 0 1 == 1)
    "only late tracking earns credit, bounded by the miss price even at zero price"
  let top := gate.knobs.maxLat
  let step := drainStep gate
  let once := drainFloor gate (R := 2) [(0,top),(1,top)] 0
  let twice := drainFloor gate (R := 2) [(0,once),(1,once)] 0
  check (0 < step && step < top && close (top-once) step && close (once-twice) step &&
    gridSnap gate once < once && drainFloor gate (R := 2) [(0,0.0),(1,0.0)] 0 == 0)
    "accumulate sub-bin descent from the actual previous commands"
  -- Isolate the transition cost with confirmed on-time local delivery.
  -- With no misses, timing remains fully charged at every deadline.
  let localCfg := {cfg with host := fun _ => cfg.sender}
  let onTime := recordDelay kn empty 0
  let drain := { gate with weights := { gate.weights with latency := cfg.rate / kn.ermRoundDur } }
  check (speakerMissFactor localCfg gate [] 0 0 onTime == List.replicate (max 1 kn.latGrid+1) 0)
    "the transition fixture keeps every miss price zero"
  let goal := gridPoint kn.latGrid top (kn.latGrid / 2)
  -- The flat forecasts cancel. Choose the latency slope to permit
  -- abrupt descent. Shift the target by latency/(2*tracking), preserving
  -- the same quadratic around goal up to a constant. Filling both
  -- speakers to goal costs twice rate * goal / round.
  let breakEven := cfg.rate / (kn.ermRoundDur * goal)
  let rise (tracking : Float) :=
    let latency := 2 * cfg.rate / kn.ermRoundDur
    let params := { gate with weights := { gate.weights with latency, tracking } }
    let target := goal + latency / (2 * tracking)
    chooseLevelsHystRawList localCfg params [] target (fun _ => onTime) [(0,0),(1,0)]
  -- At twice break-even a full jump beats holding, but the paid
  -- quadratic still has its minimum at 3/4 of the target. Below
  -- break-even (3/4), the same comparison picks goal/3 instead.
  let nearest (near : Float) (xs : List Float) :=
    let nextBin := gridBucket kn.latGrid top near
    let high := gridPoint kn.latGrid top nextBin
    let low := gridPoint kn.latGrid top (nextBin-1)
    let err := min (high-near).abs (near-low).abs
    xs.length == 2 && xs.head? == xs.getLast? &&
      xs.all (fun x => step < x && x < goal && close (x-near).abs err)
  check (base < breakEven * goal * goal && (rise (breakEven / 2)).all (· ≤ step) &&
    nearest (3 * goal / 4) (rise (2 * breakEven)))
    "even an affordable full rise competes against the best paid intermediate deadline"
  check (nearest (goal / 3) (rise (3 * breakEven / 4)))
    "take the best affordable intermediate deadline when the full step costs too much"
  check (cheapestCap 3 (fun j => if j == 1 || j == 2 then (0 : Float) else 1) == (1,0))
    "equal prices keep the earliest cap"
  -- A half-bin deadline gets exactly 3/8 latency credit. The price
  -- range is [1/2, 1] times 5/8. At the endpoint only 1/2 remains.
  check (deadlineBand cfg pair partialRisk 0 (1/2) == (5/16,5/8) &&
    deadlineBand cfg pair partialRisk 0 1 == (1/8,1/8) &&
    !preferRevision ((-2,1) : Float × Float) && !preferRevision ((-1,1) : Float × Float) &&
    preferRevision ((-1,2) : Float × Float))
    "fractional prices use both sides, with exact timing credit and a strict regret comparison"
  let held : List (Fin 2 × Float) := [(0,once),(1,once)]
  let full : List (Fin 2 × Float) := [(0,top),(1,top)]
  let reports := [[(0,onTime),(1,onTime)]]
  check (reviewNeeded drain held full && !reviewNeeded drain full held &&
    !acceptRevision localCfg drain [] 0 reports held full &&
    acceptRevision localCfg drain [] 0 reports full held &&
    reviewBand localCfg drain [] 0 reports held held == (0,0))
    "a costly refill with no delivery gain keeps the fractional command and allows descent"
  let descend (x : Float) := chooseLevelsHystList localCfg drain [] 0 (fun _ => onTime) [(0,x),(1,0)]
  check (descend top == [once,0] && descend once == [twice,0] &&
    descend (gridSnap gate once) != descend once)
    "a draining speaker keeps its fractional progress without forcing its peer to fill"

private def testOrderedDeadline (check : Bool → String → IO Unit) (c : EvalWeights Float)
    (q : Requests Float) : IO Unit := do
  let more := fun k => pushRequest (pushRequest [] 1 0.2 0.2 q true) k 0.2 0.2 q true
  check ((more 2).length == 1 && (more 3).length == 2)
    "nonadjacent requests must preserve intervening output slots"
  let cmp := fun m forced => auditDeadline {c with missed := m}
    (floats [0,1,-1,-1,4,5]) 1 5 [⟨2,2,true,false,true⟩,⟨5,1,false,true,forced⟩]
      {restricted := m+m}
  check ((cmp 1 true).toOption.any (fun z =>
      z.gridValue == 1 && z.earlyCost == 2 && z.slackCost == 1 && z.scheduledValue == 3 &&
        z.priceSlack == 1 && z.errorCap == 1) &&
    (cmp 1 false).toOption.any (fun z =>
      z.scheduledValue == 2 && z.priceSlack == 0 && z.errorCap == 0) &&
    (cmp 0 true).toOption.any (fun z => z.gridValue == 0 && z.earlyCost == 0))
    "deadline correction counts only differing slots and respects zero miss price"

private def testAdmission (cfg : AlgConfig (Fin 3) 2 Float) (kn : TightKnobs Float)
    (costs : EvalWeights Float) (check : Bool → String → IO Unit)
    (close : Float → Float → Bool) : IO Unit := do
  check (close (admissionRadius 1 cfg.rate kn.maxLat kn.syncRisk costs) kn.maxLat &&
    close (admissionRadius 2 cfg.rate kn.maxLat kn.syncRisk { costs with missed := 0 }) kn.maxLat &&
    close (admissionRadius 2 cfg.rate kn.maxLat kn.syncRisk { costs with sync := 0 }) kn.maxLat)
    "absent timing prices or zero miss price use the finite latency cap"
  let paid := { costs with latency := cfg.rate, sync := 4 * cfg.rate }
  let bound := deriveParams cfg 2 paid {kn with syncRisk := 1}
  let certain := deriveParams cfg 2 paid {kn with syncRisk := 0}
  let linear := deriveParams cfg 2 {paid with sync := 0} {kn with syncRisk := 0}
  let ready (params : DerivedParams Float) (rtt : Float) :=
    let st : AlgState (Fin 3) 2 Float := { AlgState.init kn.latGrid with
      edges := [(1,⟨0,0,0,rtt⟩)], levels := [(0,0)] }
    (syncInfoFor params st 1 0).ready
  -- At x=t=1/2 the pair price ranges from zero to 2(x²+t²)=1.
  -- Omitting the peer clock would incorrectly admit x=5/8.
  check (close bound.syncBudget 0.5 && ready bound 1 && !ready bound 1.25 &&
      close linear.syncBudget 1 && !ready linear 3 &&
      close certain.syncBudget 1 && ready certain 1.5 && !ready certain 3 &&
      close (admissionRadius 2 cfg.rate kn.maxLat 1
        {paid with latency := 2 * cfg.rate, sync := 8 * cfg.rate, missed := 2}) bound.syncBudget)
    "joint budget, boundary, rescaling and zero forecast variance at both endpoints"
  let gain (ready : Bool) (x : Float) :=
    admissionSwitchUpper 2 ready cfg.rate 1 bound.syncBudget x paid / cfg.rate
  check (close (gain true 0.375) 0.15625 && close (gain false 0.375) 0.625 &&
      gain true 0.625 > gain false 0.625 &&
      close (gain true bound.syncBudget) (gain false bound.syncBudget) &&
      close (overlapPrice 2 1 0.5 0.25 paid / cfg.rate) 0.625 &&
      close (overlapPrice 3 4 0.5 0.25 paid / cfg.rate) (10/3) &&
      close (overlapPrice 2 1 0.5 0 paid / cfg.rate) 0.5 &&
      close (overlapPrice 2 1 0.25 0.5 paid / cfg.rate) 0.625)
    "price both endpoint variances symmetrically, including a zero radius for one peer"
  let audit (bit : Bool) := ([none, some (true,0), some (bit,0.375), some (false,0.625)] :
      List (Option (Bool × Float))).foldl (fun a x => a.addOffer 2 cfg.rate bound x 0.75)
        ({} : AdmissionAudit)
  let a := audit true
  check (a.total == 4 && a.eligible == 3 && a.positive == 2 && a.declined == 1 &&
    close (a.regret / cfg.rate) (0.15625 + 0.375) && close (a.largest / cfg.rate) 0.375 &&
    close (a.moment / cfg.rate) 0.78125 && close (a.inflation / cfg.rate) 0.21875 &&
    a.violation == 0 && close ((audit false).violation / cfg.rate) (0.625 - 0.28125) &&
    a.excess == 0 && close ((audit false).excess / cfg.rate) (0.625 - 0.15625))
    "price actual offers once, give absent offers zero and detect a reversed ready bit"
  -- At x=3/8 the wider interval reverses the decision. The original
  -- regret is 5/32 and the widened regret is 29/32 versus 20/32 on a decline.
  check (close (a.dependent / cfg.rate) (0.90625 + 0.375) &&
    close (a.decisionGap / cfg.rate) 0.28125 && close (a.crossTerm / cfg.rate) 0.75 &&
    (audit false).decisionGap == 0 && (audit false).crossTerm == 0 &&
    close (dependentOverlapPrice 3 4 0.5 0.25 paid / cfg.rate) 6 &&
    close (dependentRegret 2 true cfg.rate 0 0.5 0.375 paid) 0)
    "distinguish the wider forecast from avoidable regret at the same peer limit"

private def testClockBand (check : Bool → String → IO Unit) (close : Float → Float → Bool)
    (line : Timeline) : IO Unit := do
  let pong (h : Nat) (x y z stamp : Float) : AlgEvent Nat 1 Float :=
    ⟨stamp, .received h (.pong x y z) [] stamp⟩
  let observe := ProbeBand.update (R := 1) (K := Float) ProbeBand.drift (0 : Nat)
  let firstPong := observe none (pong 0 1 4 5 5)
  let nextPong := observe firstPong (pong 0 6 8 10 9)
  check (nextPong.any (fun pair => close pair.1 (1+ProbeBand.drift*9) &&
      close pair.2 (2-ProbeBand.drift*6)) &&
      observe nextPong (pong 1 10 11 12 10) == nextPong)
    "tighten both drift-adjusted intercepts and ignore foreign pongs"
  let info : AlgSyncInfo 1 Float := ⟨0,0,11.5,[],[],0,0,false⟩
  let arrival (msg : AlgMsg Nat 1 Float) (peer := 0) : AlgEvent Nat 1 Float :=
    ⟨14, .received peer msg [] 10⟩
  let fresh := arrival (.audio 7 0 3 0 true info)
  let band := observe nextPong fresh
  check (band.any (fun pair => close pair.1 (1.5+ProbeBand.drift*10) &&
      close pair.2 (2-ProbeBand.drift*6)) &&
      observe nextPong (arrival (.audio 1 0 2 0 false info)) == band &&
      observe nextPong (arrival (.sync info)) == band &&
      observe nextPong (arrival (.ping 11.5)) == band)
    "use the send and receipt stamps even on repairs, ignoring capture and dispatch times"
  check (observe none fresh == none &&
      observe band (arrival (.ping 8)) == band &&
      observe nextPong (arrival (.sync info) 1) == nextPong &&
      observe band (arrival (.feedback 0 [] [])) == band)
    "one-way evidence cannot invent a reverse bound, widen it or use a foreign clock"
  let common := ProbeBand.pairDrift ((0.0001,0) : Float × Float) (0.0001,0)
  let split (v : Float) := ProbeBand.fixedPart 2 4 + ProbeBand.receiverPart 2 v
  check (close (split 16) (ProbeBand.sync 4 16) && ProbeBand.sync 4 1 < split 1 &&
      ProbeBand.shortfall (10 : Float) 4 12 == 2 && ProbeBand.shortfall (10 : Float) 4 15 == 0 &&
      ProbeBand.shortfall (10 : Float) 4 8 == 6 && ProbeBand.shortfall (10 : Float) 0 8 == 2)
    "charge the clock and playback together before discarding unused delivery credit"
  let large := ProbeBand.pairDrift ((0,0) : Float × Float) (0,1)
  let arm := ProbeBand.pairDrift ((0,0) : Float × Float) (0.0001,0)
  check (common == 0 && close large ProbeBand.drift &&
      close arm (0.0001 * square ProbeBand.stretch) &&
      (ProbeBand.update common 0 (ProbeBand.update common 0 none (pong 0 1 4 5 5)) fresh).any
        (fun pair => close pair.1 1.5 && close pair.2 3))
    "cancel shared skew and convert the drift bound to receiver seconds before forming intercepts"
  let contains (q : Option (Float × Float)) (d : Float) :=
    q.any fun pair => pair.1 - ProbeBand.drift*9 ≤ d && d ≤ pair.2 + ProbeBand.drift*9
  -- An offset admitted by the first exchange violates the tighter
  -- forward bound of the second. A wrong source must not narrow it.
  let wrong := observe firstPong (pong 1 6 8 10 9)
  check (contains nextPong 1.5 && contains firstPong 2.5 && contains wrong 2.5 &&
      !contains nextPong 2.5) "reject an impossible offset only after a causal observation"
  let joined := scoreSpeaker 1 line line (floats [-1,-1,-1,0,1,-1,0,1]) ⟨0,8,1⟩ (floats [2,1])
  let expected := 2 * square (2 * Float.exp maxClockLogRateK)
  let missing := scoreSpeaker 1 line line (floats [-1,-1,-1,0,1,-1,0,1]) ⟨0,8,1⟩ (floats [1,1])
  check (close joined.probeEnergy expected && !close missing.probeEnergy expected)
    "price both endpoints across a callback boundary and ignore later covers"
  let priced := scoreSpeaker 1 line line (floats [-1,-1,-1,0,1,-1,0,1]) ⟨0,8,1⟩
    FloatArray.empty #[] (floats [2,1]) 2
  check (close priced.senderEnergy expected && close priced.atCeiling 2)
    "only the first crossing charges the sender history, using the worse endpoint"
  let corrected := scoreSpeaker 1 line line (floats [-1,-1,-1,0,1,-1,0,1]) ⟨0,8,1⟩
    (directed := floats [1,2]) (path := expected / 4)
  check (close corrected.receiverEnergy expected && close corrected.excessEnergy (expected / 2) &&
      ProbeGrid.uncoveredEnergy (expected / 4) expected == 0)
    "both endpoints contribute to the first cover and the path allowance applies once per frame"
  let joint (xs : Array SpeakerScore) :=
    (scoreTrace line (.constant 0) xs ⟨0,8,1⟩ (Array.replicate xs.size 0)).sharedClock
  let single := joint #[corrected,default]
  let both := joint #[corrected,corrected]
  let partialRoom := joint #[corrected,corrected,default]
  let spare := scoreSpeaker 1 line line (floats [-1,-1,-1,0,1,-1,0,1]) ⟨0,8,1⟩
    (directed := floats [0,0]) (path := expected / 4)
  check (single == (0,0) && close both.1 (expected/8) && close both.2 (expected/16) &&
      close partialRoom.1 (expected/18) && close partialRoom.2 (expected/72) &&
      !close partialRoom.1 (2*expected/24) && (joint #[spare,corrected]).2 == 0 &&
      corrected.excessEnergy + spare.excessEnergy > 0)
    "solo frames have no pair, two of three scale by two thirds, and surplus on a peer covers excess"
  let wide : SpeakerScore := {directedAt := floats [16], pathEnergy := 1}
  let narrow : SpeakerScore := {directedAt := floats [0], pathEnergy := 1}
  let risk := guardedReceiver ⟨2,1,18⟩ #[wide,narrow] 0 2
  -- Widths 4 and 0, guard 2, two prepaid radii of 1. Charging
  -- the wide speaker separately would miss 5 units of peer credit.
  check (close risk.1 15 && close risk.2 (22/3) && !close risk.2 (27/3) &&
      guardedReceiver ⟨2,1,18⟩ #[wide,narrow] 0 1 == (0,0) &&
      (guardedReceiver ⟨2,1,40⟩ #[wide,narrow] 0 2).2 == 0 &&
      close (ProbeGrid.guardUsage (2 : Float) (1/4) 16) 16 &&
      close (ProbeGrid.guardPath (1 : Float) 2 (3/4) 4 (-2)) 5)
    "pool only simultaneous clock allowances and apply the listening share before the guard"
  let xs := floats [-1,-1,-1,0,1,-1,0,1]
  let args : Array LatencyInput := #[⟨(0,1), none, (0,2), 0,0,0⟩,
    ⟨(2,1), some (1,1,0), (0,1), 0,0,0⟩]
  let w : Window := ⟨0,8,1⟩
  let measured (width : Float) :=
    let s := scoreSpeaker 1 line line xs w (floats [2,width]) args
    scoreTrace line (.constant 2) #[s,default] w #[0,0]
  let e : Float := Float.exp maxClockLogRateK
  let u := e * (1 + (e-1)*5) + e
  let (ds, dl, dt) := (measured 1).readout
  check (close ds (u*u/8) && close dl ((5+u)/8) && close dt (square (3+u)/8) &&
    !close dl (measured 2).readout.2.1 && close (Readout.center [none,some (1,5),some (3,4)]) 2)
    "use the first cover's right callback, ignore missing peers in the center and retain room normalization"

  let one := scoreSpeaker 1 line line xs w (floats [2,1]) args
  check (close one.requestDelay[0]! 3 && close one.requestDelay[1]! 3 &&
      Readout.requestShift (2 : Float) 6 (7,1.5) 1 4 == -3.5 &&
      Readout.requestShift (2 : Float) 0 (7,1.5) 1 4 != -3.5)
    "subtract the signed error at the right slot, including its affine slope"
  -- Intersect [-4,4] with [1,7]. Omitting the swing loses the lower endpoint.
  let (shift,rad) := ProbeBand.recenter (4 : Float) 2 1 1 (some (5,7))
  check (shift == 2.5 && rad == 1.5 && (1-shift).abs ≤ rad &&
      ProbeBand.recenter (4 : Float) 2 1 0 (some (5,7)) != (shift,rad) &&
      ProbeBand.recenter (4 : Float) 2 1 1 none == (0,4) &&
      ProbeBand.recenter (4 : Float) (-2) 1 1 (some (-7,-5)) == (-shift,rad))
    "intersect signed clock bounds, including drift and the variation across a callback"
  let pair := scoreTrace line (.constant 2) #[one,one] w #[0,0]
  let partialPair := scoreTrace line (.constant 2) #[one,one,default] w #[0,0,0]
  check (ds > 0 && (measured 1).sharedSpread == 0 &&
      close pair.sharedSpread pair.readout.1 &&
      close partialPair.sharedSpread (2*partialPair.readout.1/3) &&
      !close partialPair.sharedSpread partialPair.readout.1)
    "a solo clock cannot cause pairwise desync, two of three speakers owe two thirds of the room allowance"

  let shifted := scoreSpeaker 1 line line xs w (floats [2,1])
    (args.set! 1 {args[1]! with adjustment := (-1,0)})
  let both := scoreTrace line (.constant 2) #[shifted,shifted,default] w #[0,0,0]
  let mixed := scoreTrace line (.constant 2) #[one,shifted,default] w #[0,0,0]
  let small := e * ((e-1)*4) + e
  check (close both.refinedSpread (square small/9) && both.refinedSpread < both.sharedSpread &&
      close both.adjustedError 0 && close mixed.adjustedError (2/(8*9)) &&
      mixed.refinedSpread ≤ mixed.sharedSpread && mixed.adjustedError > mixed.pairParts.2.1)
    "the smaller per-frame bound need not give the more accurate estimate on that draw"

  let weights : EvalWeights Float := ⟨2,3,5,7,11⟩
  -- Each interval is [0,2]. The four joint prices are 8,10,10,4.
  -- Separately taking the three maxima would give 4 + 4 + 8.
  let jointWeights : EvalWeights Float := ⟨2,2,1,0,1⟩
  let price := Readout.pairPrice jointWeights 1 1 2
  let range := some (Readout.delayRange (1,1) (2,2))
  let inputs := #[some (1.0,1.0),some (1.0,1.0)]
  check (range == some (0,2) && price.worst 2 range range == 10 &&
      price.worst 2 range none == 4 && price.worst 2 none none == 0 &&
      price.worst 2 range range != 16 && price.joint 2 0 0 < price.worst 2 range range &&
      jointReadingPrice jointWeights 1 1 2 2 4 8 inputs inputs == 10 &&
      Readout.delayRange (1.0,1.0) (4.0,1.0) == (3.0,3.0))
    "price a single delay per speaker, include opposite endpoints and charge a solo listener once"
  -- In a three-speaker room the separate spread is tighter when every
  -- pair would need opposite endpoints of the same interval.
  let triple := inputs.push (some (1,1))
  let three := Readout.pairPrice {jointWeights with latency := 0, tracking := 0} 1 1 3
  check (close (jointReadingPrice {jointWeights with latency := 0, tracking := 0}
      1 1 2 3 6 12 triple triple) 4 && 3 * three.worst 2 range range > 4 &&
      close (jointReadingPrice jointWeights 1 1 2 0 2 4 #[some (1,1),none,none] triple) (8/3))
    "retain the common spread for incompatible pairs and divide solo prices across all peers"
  let (baseS,baseL,baseT) := Readout.charges weights 4 16 7 9
  let (partS,partL,partT) := Readout.readingCharges weights 2 (3/2) 16 7 9
  let sensor := Readout.deviceCharge weights 2 (3/2) 2
  check (close (sensor+partS+partL+partT) (baseS+baseL+baseT) &&
      sensor+partS+partL < baseS+baseL+baseT &&
      Readout.readingCharges weights 2 (3/2) 0 0 0 == (0,0,0))
    "the exact quadratic tangents recover all three prices, omitting tracking fails"

  -- Two frames have actual latency 3 and delay estimate 5. The other
  -- speaker is silent. Two eight-slot traces give denominator 16.
  let m := measured 1
  let (s,l,t) := m.matched
  let bad := scoreTrace line (.constant 2)
    #[{ (scoreSpeaker 1 line line xs w (floats [2,1]) args) with delay := floats [2,2] },default] w #[0,0]
  check (close s (4/8) && close l (7/8) && close t (25/8) &&
    close m.errorSq (4/8) && close m.estimateSpreadSq 0 && m.matched == (measured 2).matched &&
    bad.costs.latency > 2/8 && bad.costs.latency ≤ bad.matched.2.1)
    "charge the local clock error once per first cover, independently of probe width"
  let x := scoreSpeaker 1 line line xs w (floats [2,1]) args
  let peers y := scoreTrace line (.constant 2) #[x,y,default] w #[0,0,0]
  let opposed := peers {x with delay := floats [3,3]}
  let (control,err,cross) := opposed.pairParts
  check (m.pairParts == (0,0,0) && (peers x).pairParts == (0,0,0) &&
      close control (2*4/(8*9)) && close err control && close cross (-2*control) &&
      close opposed.costs.sync 0 && !close (control+err) opposed.costs.sync &&
      close (Readout.pairCeiling 1 4 0 : Float) 5 && close (Readout.pairCeiling 1 4 4 : Float) 9)
    "clock errors common to both speakers cancel and the signed interaction can erase a predicted offset"

private def testParitySlots (check : Bool → String → IO Unit)
    (cfg : AlgConfig (Fin 3) 2 Float) (p : DerivedParams Float) : IO Unit := do
  let kn := p.knobs
  let costs := p.weights
  let span := freshSpan cfg
  let group := p.fecK
  for quota in [:group+1] do
    let room := freshReserve span group quota
    check (parityLimit span group room == quota &&
      (quota == 0 || parityLimit span group (room-1) == quota-1))
      "the next enabled parity consumes one slot for every intersected group"
    let paced := (List.range' group group).filterMap (pacedParitySlot group quota)
    check (paced == List.range quota && (List.range group).all fun i =>
      (pacedParitySlot group quota i).isNone)
      "distinct previous-group repairs start only after a full group"
  let frameBound := deriveParams {cfg with frames := (freshReserve span group 1) * cfg.capBlock - 1}
    2 costs kn
  check (freshCapacity cfg p && p.fecParities == group && frameBound.fecParities == 0 &&
    feedbackParity p (max 1 kn.fecHighNacks) (List.range group) == group && p.cacheCap ≥ group + (group - 1))
    "frame headroom, feedback escalation and retention until the final paced repair"
  let reports := max 1 kn.fecHighNacks
  let isolated := sortDedupNat [group,0,group,2*group,0]
  check (groupDemand group isolated == 1 && feedbackParity p reports isolated == 1 &&
    nextRoundParity p reports 1 group == 1 && nextRoundParity p 0 1 group == 0 &&
    groupDemand group (sortDedupNat [group,group-1,group+1,group+1]) == 2 &&
    groupDemand group [] == 0)
    "repeated losses and separate groups do not compound the repair quota"
  let slots := freshSlots cfg p
  let fullLane := {p with freshMsgs := slots, freshFrames := slots * cfg.capBlock}
  check (ceilSlots (1.0 : Float) == 1 && ceilSlots (1.25 : Float) == 2 &&
    freshCapacity cfg fullLane && !freshCapacity cfg {fullLane with freshMsgs := slots-1} &&
    !freshCapacity cfg {fullLane with freshFrames := slots * cfg.capBlock - 1})
    "fresh audio requires room in both budgets and rounds up only fractional slots"

private def testReservedGroup (check : Bool → String → IO Unit) (lostPacket : Originals)
    (x : LossInputs Float) (send : Nat → Nat → Option Float → WireAttempt) : IO Unit := do
  let protectedPackets := lostPacket.insert (1,1) ⟨.delivered 0.1 0.15,x,1,default,false,false⟩
  let parityAt (t : Option Float) := {send 2 1 t with handed := some 1}
  let oneRow (t : Option Float) (served : Bool) :=
    auditRank 1 0 1 1 true true served protectedPackets [parityAt t] (· ≤ 0.2) {}
  let lostRow ← IO.ofExcept (oneRow none false)
  let lateRow ← IO.ofExcept (oneRow (some 0.3) false)
  let rescued ← IO.ofExcept (oneRow (some 0.2) true)
  let denied ← IO.ofExcept (auditRank 1 0 1 1 true true false protectedPackets [] (· ≤ 0.2) {}
    fun b q => if b == 1 && q == 2 then .ok (some 0.2) else .error "Wrong unused slot")
  check (protectedGroup 3 2 4 == [7,6,5,4,3] && protectedGroup 3 0 4 == erasureGroup 3 4 &&
    rowOffset 3 4 5 == 0 && rowOffset 3 4 6 == 1 &&
    lostRow.potential == 0.375 && lostRow.observed == 0 && lostRow.unserved == 0 &&
    lateRow.observed == 1 && lateRow.delayed == 1 && lateRow.unserved == 1 &&
    rescued.observed == 1 && rescued.delayed == 0 && rescued.unserved == 0 &&
    denied.withheld == 1 && denied.unserved == 1 && denied.delayed == 0 &&
    (oneRow (some 0.2) false matches .error _) &&
    (auditRank 1 0 1 1 true true false protectedPackets [send 3 1 none] (· ≤ 0.2) {} matches .error _))
    "the lost target needs a surviving row at its own ordinal, on time, including at equality"

private def testMissedSlots (line : Timeline) (w : Window) (a : SpeakerScore)
    (check : Bool → String → IO Unit) (close : Float → Float → Bool) : IO Unit := do
  check (a.breaks == 1 && a.muted == 1 && a.skipped == 2) "gap and skip accounting"
  -- Enumerate every grouping of missing slots over two device blocks.
  -- Keep source position on the nominal timeline, including the drain.
  let slots := 2 * line.block
  let cost (s : SpeakerScore) (win : Window) :=
    (scoreTrace line (Field.path fun _ => 0) #[s] win #[0]).costs
  for mask in [:2^slots] do
    let mut ys := FloatArray.empty
    let mut absent := 0
    for k in [:slots+2] do
      if k < slots && mask.testBit k then
        ys := ys.push (-1)
        absent := absent + 1
      else ys := ys.push k.toFloat
    let win : Window := ⟨0,slots.toFloat,2⟩
    let v := cost (scoreSpeaker 1 line line ys win) win
    check (close (v.missed * slots.toFloat) absent.toFloat && v.roughness == 0 &&
        v.sync == 0 && v.latency == 0 && v.tracking == 0)
      "only the total number of silent slots counts on a nominal timeline"
  check (close ((cost a w).missed * (w.stop-w.warm)) 3)
    "one silent slot and two additional skipped frames must count exactly three misses"
  check (a.validResume && a.resumeLimit == 2 && a.resumeClock > 0 && a.resumeLatency ≥ 2)
    "the two extra frames are charged once at resumption"

private def testRttSignal (check : Bool → String → IO Unit) (close : Float → Float → Bool) :
    IO Unit := do
  let d := population.osPause
  let a := population.osLoad
  let odds := Float.exp a.intercept * Float.exp ((a.slope^2 + a.sd^2)/2)
  let joint (m : Float) := Float.exp a.intercept * m *
    Float.exp (((a.slope+d.slope)^2 + a.sd^2 + d.logSd^2)/2)
  let profile := linkForecast (0 : Float)
  check (close (Float.exp pauseLogOdds) odds &&
      close (odds * profile.hostPauseM1S) (joint d.first) &&
      close (odds * profile.hostPauseM2R) (joint d.second) &&
      close profile.hostPauseRhoS (population.hostLoadCap * odds /
        (1 + odds + Float.exp population.mediumLoad.intercept)) &&
      close (pauseRiskLimit : Float) (min 1 (2*population.hostLoadCap*odds/(1+odds))))
    "the busy host contributes the covariance of its load and both duration scales"
  let both (rho : Float) := 2 * queueForecast rho profile.hostPauseWS
    profile.hostPauseM1S profile.hostPauseM2S 0
  check (both profile.hostPauseRhoS ≤ pauseRiskLimit &&
      pauseRiskLimit < both population.hostLoadCap)
    "charging the entire host load cap as OS work must violate the two-host forecast limit"
  let independent := odds * d.second * Float.exp ((d.slope^2 + d.logSd^2)/2)
  check (!close independent (joint d.second))
    "treating duration and load as independent must fail on the shared host score"
  let c := population.channelLoad
  let e := population.channelStorm
  let busy := Float.exp c.intercept * Float.exp ((c.slope^2 + c.sd^2)/2)
  let phase (m : Float) := Float.exp c.intercept * m *
    Float.exp (((c.slope+e.slope)^2 + c.sd^2 + e.logSd^2)/2)
  let radio := reference profile
  let shifted := reference (linkForecast (1 : Float))
  check (close (Float.exp channelLogOdds) busy &&
      close radio.chStormRho (population.channelLoadCap * busy / (1 + busy)) &&
      close (busy * radio.chStormM1) (phase e.first) &&
      close (busy * radio.chStormM2) (phase e.second) &&
      close radio.chStormW (channelStormWeightK c.slope 0) &&
      radio.chStormRho == shifted.chStormRho && radio.chStormM1 == shifted.chStormM1 &&
      radio.chStormM2 == shifted.chStormM2 && radio.chStormW == shifted.chStormW &&
      !close radio.chCoup shifted.chCoup)
    "the reference changes coupling with the route while averaging over the same channel law"
  check (!close profile.chStormRho radio.chStormRho &&
      !close (busy * e.second * Float.exp ((e.slope^2 + e.logSd^2)/2)) (phase e.second))
    "substituting the actual route forecast or averaging durations independently must fail"
  let med := population.rtt.median
  let slope := population.rtt.slope
  let var := population.sharedNetwork^2 + population.privateNetwork^2
  let noise := (slope*population.routeRtt)^2 + population.rtt.logSd^2
  let expected := slope*var/(slope^2*var+noise)
  let pi := Float.acos (-1)
  let mean := population.privateNetwork / Float.sqrt pi
  let centered := population.sharedNetwork^2 + (1-1/pi)*population.privateNetwork^2
  let a := slope*centered/(slope^2*centered+noise)
  let b := mean - a*(slope*mean)
  let affine := centered*noise/(slope^2*centered+noise)
  check (close (rttAffineGain pi) a && close (rttAffineScore pi med) b &&
      !close (rttAffineScore pi med) (rttNetworkScore med) &&
      close (rttAffineScore pi (2*med)) (b+a*Float.log 2) &&
      close (rttAffineScore pi (med/2)) (b-a*Float.log 2) &&
      close (rttAffineScore pi (med*Float.exp (slope*mean))) mean &&
      close (rttAffineRisk pi a (rttIntercept pi a)) affine &&
      affine < rttAffineRisk pi a 0 && affine < rttAffineRisk pi expected (rttIntercept pi expected))
    "omitting the mean or using the uncentered slope loses information on propagation"
  check (close rttScoreGain expected && close (rttNetworkScore med) 0 &&
      close (rttNetworkScore (2*med)) (expected*Float.log 2) &&
      close (rttNetworkScore (med/2)) (-expected*Float.log 2) &&
      close (rttScoreRisk rttScoreGain) (var * noise / (slope^2*var + noise)) &&
      rttScoreRisk rttScoreGain < rttScoreRisk (0 : Float) &&
      rttScoreRisk rttScoreGain < rttScoreRisk (1/slope))
    "the route and residual variance attenuate positive and negative log RTT evidence"
  -- Revealing the difference between the endpoint scores leaves the
  -- full shared variance and half the private variance unobserved.
  let left := population.sharedNetwork^2 + population.privateNetwork^2/2
  let ideal := left*noise / (slope^2*left + noise)
  let gap := rttScoreRisk expected - ideal
  check (close rttInformedRisk ideal && close rttPosteriorGap gap && gap > 0 &&
      close (rttExcessFloor pi) (rttScoreRisk expected - affine) &&
      close (rttAffineGap pi) (affine - ideal) && 0 < affine - ideal && affine - ideal < gap &&
      close (rttAffineTail pi 2 (2*Float.sqrt (affine-ideal))) 0.5 &&
      close (rttAffineTail pi 0 1) 0 && close (rttAffineTail pi 1 0) 1 &&
      ideal < rttScoreRisk expected &&
      !close ideal (population.sharedNetwork^2*noise / (slope^2*population.sharedNetwork^2+noise)) &&
      close (rttPosteriorTail 1 (1/gap)) (2*Float.exp (-1/(2*gap))) &&
      close (rttPosteriorTail (2*Float.sqrt gap) (2/Float.sqrt gap)) (2*Float.exp (-2)))
    "pricing the full endpoint difference must retain the variance of their average"
  let shared : WorldPrior Float := {population with privateNetwork := 0}
  do
    letI := shared
    check (close (rttPosteriorGap : Float) 0 && close rttInformedRisk (rttScoreRisk rttScoreGain) &&
        close (rttAffineGap pi) 0 && close (rttExcessFloor pi) 0 &&
        close (rttAffineGain pi) rttScoreGain)
      "with identical endpoint scores the base log RTT has an exact linear posterior mean"
  let sd := Float.sqrt (rttScoreRisk (rttScoreGain : Float))
  check (rttScoreTail pi 0 == 1 && 0 < rttScoreTail pi sd &&
      rttScoreTail pi (2*sd) < rttScoreTail pi sd)
    "a wider static score interval reduces the two-sided tail"
  let flat : WorldPrior Float := {population with rtt := {population.rtt with slope := 0}}
  letI := flat
  check (close (rttAffineScore pi (2*med)) mean && close (rttAffineScore pi (med/2)) mean &&
      rttAffineGain pi == 0 && rttNetworkScore (2*med) == 0 && rttScoreGain == (0 : Float))
    "a constant RTT response cannot reveal network impairment"

private def testFrameSettlement (line early : Timeline) (w : Window)
    (check : Bool → String → IO Unit) : IO Unit := do
  let replay := scoreSpeaker 1 line line (floats [0,1,-1,3,1,2]) w
  let drain := scoreSpeaker 1 line line (floats [0,1,2,3,4,5,6]) w
  let atEnd := scoreSpeaker 1 line line (floats [-1,-1,-1,-1,-1,-1,-1,5,6]) w
  let after := scoreSpeaker 1 line line (floats [-1,-1,-1,-1,-1,-1,-1,5,6]) {w with drain := 3}
  let past := scoreSpeaker 1 line line (floats [0,1,-1,3,4,5,-1,-1]) w
  check (frameFrontier (-1 : Float) == 0 && frameFrontier (5.1 : Float) == 6 &&
      atEnd.pendingFrames line w == 1 && after.first[5]! == 7 && after.pendingFrames line w == 0 &&
      past.pendingFrames line w == 0 && ({} : SpeakerScore).pendingFrames early w == 8 &&
      ({} : SpeakerScore).pendingFrames early {w with warm := 2} == 4)
    "an unseen step starting at the last integer can add a cover, earlier holes cannot"
  let beforeDrain := outputGaps atEnd 6 1 0 default
  let settled := beforeDrain.replay (outputGaps after 6 0 0 default)
  check (beforeDrain.heardFrames == 0 && settled.heardFrames == 1 &&
    settled.late == 1 && settled.muted == beforeDrain.muted)
    "a later first cover updates frame credit without changing output accounting"
  check (!replay.crossed 0 && replay.crossed 1 && replay.first[2]! == 5 && !replay.crossed 2 &&
    drain.crossed 5 && drain.first[6]! == 6 && !drain.crossed 6)
    "the crossing count excludes old ground and a step ending exactly at stop"

private def testCopies (cfg : AlgConfig (Fin 3) 2 Float) (p : DerivedParams Float)
    (check : Bool → String → IO Unit) : IO Unit := do
  let kn := p.knobs
  let burst := {p with
    retxMsgs := 10, retxFrames := 8*cfg.capBlock, arqPaced := 2,
    arqReserve := 4, cacheCap := 6}
  let slot := fun t => repairSlots cfg burst 0 [(t,cfg.capBlock)]
  check (slot (-physRateBoundK) == 8 && slot (-physRateBoundK/2) == 7 &&
    repairSlots cfg {burst with retxMsgs := 1} 0 [(0,cfg.capBlock)] == 0 &&
    repairSlots cfg burst 0 [(0,burst.retxFrames)] == 0)
    "the retry quota releases only expired log entries and respects both budgets"
  check (([0,1,2,3,6,7,8,20].map (repairQuota burst)) == [0,1,2,2,2,3,4,6])
    "a backlog uses spare capacity without taking the paced reserve"
  let requested := List.range burst.cacheCap
  let repairState : AlgState (Fin 3) 2 Float :=
    { AlgState.init kn.latGrid with cache := requested.map fun b => (b,b*cfg.capBlock,0,0) }
  let ask : AlgEvent (Fin 3) 2 Float := ⟨0,.received 1 (.feedback 0 requested []) [] 0⟩
  let (sentOnce,firstRetry) := stepHost cfg burst cfg.sender repairState ask
  check (firstRetry.sends.length == 4 && (stepHost cfg burst cfg.sender sentOnce ask).2.sends.isEmpty &&
    (stepHost cfg {burst with retxFrames := cfg.capBlock-1} cfg.sender repairState ask).2.sends.isEmpty)
    "a cached burst leaves the gate intact, a simultaneous repeat and a short budget do not"
  let capEvent : AlgEvent (Fin 3) 2 Float := ⟨0,.handed [(0,0)] 0⟩
  let required := burst.arqReserve + burst.cacheCap
  let window := required + freshSpan cfg + 1
  let covered := {burst with retxMsgs := window, retxFrames := window * cfg.capBlock}
  check (spareWindowFits cfg covered && !spareWindowFits cfg {covered with retxMsgs := window - 1} &&
    !spareWindowFits cfg {covered with retxFrames := window * cfg.capBlock - 1})
    "a full window of copies requires both budgets after the handover window and reserve"
  let fit := {burst with retxMsgs := required+1, retxFrames := (required+1)*cfg.capBlock}
  let before := {repairState with capCount := burst.cacheCap}
  let (after,offer) := stepHost cfg fit cfg.sender before
    ⟨0,.handed [(burst.cacheCap*cfg.capBlock,0)] 0⟩
  let lanes := fun (a : AlgAction (Fin 3) 2 Float) =>
    (a.sends.filter fun x => x.1 == 1).map fun x => laneOfMsg x.2.1 x.2.2
  let shortMsgs := {fit with retxMsgs := required}
  let shortFrames := {fit with retxFrames := fit.retxFrames-1}
  let oneSlot := {fit with retxMsgs := 1, arqReserve := 0, arqPaced := 0}
  let allCached : AlgEvent (Fin 3) 2 Float :=
    ⟨0,.received 1 (.feedback 0 (after.cache.map Prod.fst) []) [] 0⟩
  let (repaired,batch) := stepHost cfg fit cfg.sender after allCached
  check (lanes offer == [.audioFresh,.audioRetx] &&
    lanes (stepHost cfg shortMsgs cfg.sender before capEvent).2 == [.audioFresh] &&
    lanes (stepHost cfg shortFrames cfg.sender before capEvent).2 == [.audioFresh] &&
    lanes (stepHost cfg oneSlot cfg.sender before capEvent).2 == [.audioFresh] &&
    lanes batch == List.replicate fit.cacheCap .audioRetx &&
    repairSlots cfg fit 0 (assocGet repaired.log (.audioRetx,1) []) == fit.arqReserve &&
    lanes (stepHost cfg fit cfg.sender before ⟨0,.handed [] 0⟩).2 == [])
    "a spare copy leaves a full immediate cache burst and the paced reserve intact"
  let more := {covered with retxMsgs := window+1, retxFrames := (window+1)*cfg.capBlock}
  let late := {before with levels := [(0,kn.maxLat),(1,kn.maxLat)]}
  let lag := copyLag cfg more late 1
  let (lateSent,issued) := stepHost cfg more cfg.sender late
    ⟨0,.handed [(late.capCount*cfg.capBlock,0)] 0⟩
  check (lag == more.cacheCap-1 && copyBlocks cfg more late 1 0 == [late.capCount,1] &&
    copyBlocks cfg more {late with cache := []} 1 0 == [late.capCount] &&
    copyBlocks cfg more before 1 0 == [late.capCount] &&
    copyBlocks cfg covered late 1 0 == [late.capCount] &&
    lanes issued == [.audioFresh,.audioRetx,.audioRetx] &&
    repairSlots cfg more 0 (assocGet lateSent.log (.audioRetx,1) []) == required + freshSpan cfg)
    "a delayed copy needs slack, a cached block and one slot beyond the handover reserve"

/-- Scan backwards, reserving later opportunities without looking at
any future value in the sender. Keep the original order in the report. -/
private def waitPrices (marks : List Float) : Float × List Float :=
  marks.foldr (fun x acc =>
    (Experience.waitValue x acc.1, Experience.incremental x acc.1 :: acc.2)) (0,[])

private def checkWaitPrices (marks : List Float) (peak : Float) (xs : List Float) : Bool :=
  let total := (xs.map (max 0)).sum
  marks.length == xs.length && peak == marks.foldl max 0 &&
    decide ((total-peak).abs ≤ 1e-9*(1+peak)) &&
    (marks.zip xs).all fun (x,y) => y.isFinite && min 0 y == min 0 x && decide (y ≤ x)

def selfTest (cfg : AlgConfig (Fin 3) 2 Float) (kn : TightKnobs Float) : IO Unit := do
  let check (ok : Bool) (name : String) := unless ok do throw (IO.userError name)
  let close (a b : Float) := decide (Float.abs (a-b) < 1e-9)
  let marks : List Float := [7,-2,9,4,4,0]
  let (peak,kept) := waitPrices marks
  check (peak == 9 && kept == [0,-2,5,0,4,0] && checkWaitPrices marks peak kept &&
    !checkWaitPrices marks peak marks && !checkWaitPrices marks peak [0,0,5,0,4,0] &&
    waitPrices [-2,-1] == (0,[-2,-1]) && waitPrices [] == (0,[]))
    "waiting must count a repeated gain once and preserve the full downside of each choice"
  let a := Experience.cell (1 : Float) (-1)
  let b := Experience.cell (1 : Float) 1
  let table := Experience.fit [(a,Experience.mark (1/2 : Float) 4 7), (a,-1),
    (b,Experience.mark (1/2 : Float) 4 (-9)), (b,2)]
  check (table.read a == 1 && table.choose a && table.read b == 0 && !table.choose b &&
    !table.choose (false,false) && !table.choose (false,true))
    "paired buffer labels must saturate symmetrically and keep the issued command on ties"
  check (close (Experience.signPrice (-2) 8 2) 1 &&
    close (Experience.signPrice 0 0 1) 0 && close (Experience.signPrice 1 0 3) 0)
    "one-sided sign price must vanish at a tie or on identical training draws"
  testOU check
  testCox check
  testRegimeTiming check close
  testPrefixGap check close
  testComparison check close
  -- At one nominal block the fastest clock has already entered block two.
  let block := cfg.capBlock.toFloat / cfg.rate
  check (handoversThrough cfg 0 == 0 && handoversThrough cfg (block / 2) == 1 &&
    handoversThrough cfg block == 2 && handoversThrough cfg (2 * block) == 3)
    "the handover cutoff must round up and include clock drift"
  let line : Timeline := ⟨4,floats [0,4,8,12,16]⟩
  testClockBand check close line
  let warmPrefix := scoreSpeaker 1 line line (floats [0,1,-1,5,6,7,8,9]) ⟨4,4,2⟩
  check (warmPrefix.skipped == 0 && warmPrefix.prefixSkipped == 2 && warmPrefix.prefixLast == 5 &&
      warmPrefix.restartFits 0 4 && !({warmPrefix with prefixLast := 3}).restartFits 0 4)
    "prefix accounting includes pre-window restarts and excludes drain positions"
  let silent := floats [0,-1,2]
  check (samePlayback silent (floats [0,-1,2,3]) 3 &&
    !samePlayback silent (floats [0,1,2,3]) 3 && !samePlayback silent (floats [0,-1]) 3)
    "reject a replay with a changed position or missing sample"
  let w : Window := ⟨0,6,2⟩
  let replay := fun (warm history : Float) =>
    sampleWorld cfg {w with warm} history ⟨42⟩ 0.005 16 0
  let prefixPath := replay 0 2
  testPropagation cfg prefixPath check close
  let suffixPath := replay 2 2
  let otherPath := replay 2 0
  let longer := sampleWorld cfg {w with drain := w.drain + 1} 2 ⟨42⟩ 0.005 16 0
  let last := prefixPath.cap.line.starts.size - 1
  check (prefixPath.cap.line.starts[last]! == longer.cap.line.starts[last]! &&
    (List.finRange 2).all (fun r =>
      let i := prefixPath.outs[r].line.starts.size - 1
      prefixPath.outs[r].line.starts[i]! == longer.outs[r].line.starts[i]!))
    "extending the drain must preserve even the final interpolation boundaries"
  check (prefixPath.cap.callbacks[0]!.atT == suffixPath.cap.callbacks[0]!.atT &&
      prefixPath.outs[1].line.time 240 == suffixPath.outs[1].line.time 240 &&
      prefixPath.hosts[0].clk.read 3 == suffixPath.hosts[0].clk.read 3 &&
      prefixPath.hosts[0].clk.read 3 != otherPath.hosts[0].clk.read 3)
    "changing only the scoring boundary must preserve the sampled trajectory"
  let early : Timeline := ⟨4,floats [-2,2,6,10,14]⟩
  check (w.firstScoredBlock early == 0 && ({w with warm := 2}).firstScoredBlock early == 1 &&
    ({w with warm := 3}).firstScoredBlock early == 2)
    "include pre-origin capture on full prefixes and include exact warm-up boundaries"
  testFrameSettlement line early w check
  let prefixScore := scoreSpeaker 1 line early (floats [-1,-1,0,1,2,3,4,5]) w
  check (prefixScore.muted == 2 && prefixScore.prefixMissed == 2 &&
    (scoreSpeaker 1 line early (floats [-1,-1,0,1,2,3,4,5]) {w with warm := 1}).muted == 0)
    "include negative device starts only in a full prefix"
  -- One break, one mute, two skipped frames. A speed change 1 -> 1.5
  -- spans midpoints 0.5 and 3.5, even though silence intervened.
  let a := scoreSpeaker 1 line line (floats [0,1,-1,5,6.5,8,9.5,11]) w
  testMissedSlots line w a check close
  let short := scoreSpeaker 1 line line (floats [0,-1,2.5,3.5]) w
  check (short.validResume && short.resumeLimit == 0 && short.resumeLatency > 0)
    "a fractional forward correction has no extra whole-frame charge"
  let cross := scoreSpeaker 1 line line (floats [0,-1,-1,3,4]) ⟨3,5,1⟩
  check (cross.validResume && cross.prefixMissed == 2 && cross.muted == 0 && cross.carry == 2 && cross.resumeClock > 0)
    "the warm-up boundary preserves an open gap"
  let ends := scoreSpeaker 1 line line (floats [-1,-1,2,3,-1,-1,6]) w
  let clipped := scoreSpeaker 1 line line (floats [0,-1,-1,3,-1,-1,-1,7]) ⟨2,6,2⟩
  check (clipped.muted == 3 && clipped.muteRuns == 2 && clipped.longestMute == 2 &&
      clipped.carry == 1 && clipped.muted != clipped.longestMute &&
      ends.muteRuns == 2 && ends.longestMute == 2 && cross.muteRuns == 0 &&
      a.muteRuns == 1 && a.longestMute == 1 && a.longestMute != a.muted + a.skipped)
    "clip gaps at both scoring boundaries, excluding resume skips and out-of-window slots"
  let firstLong := scoreSpeaker 1 line line (floats [-1,-1,-1,3,-1,5,6]) w
  let spans := scoreSpeaker 1 line line (floats [0,-1,-1,-1,-1,-1,-1,7]) ⟨2,6,2⟩
  check (firstLong.muteRuns == 2 && firstLong.longestMute == 3 &&
      spans.muteRuns == 1 && spans.longestMute == 4 && spans.muted == 4 &&
      prefixScore.muteRuns == 1 && prefixScore.longestMute == 2)
    "retain the longest gap even before another run, clipping a single spanning run"
  let exit := scoreSpeaker 1 line line (floats [0,1,2,3,4,5,-1,7]) w
  let g := outputGaps exit 6 0 0 default
  check (g.breaks == 1 && g.exitBreak && g.uninterrupted &&
      !({g with slots := 0}).uninterrupted && !({g with exitBreak := false}).uninterrupted &&
      !({g with skipped := 1}).uninterrupted && !(outputGaps spans 4 0 0 default).uninterrupted)
    "a break into the drain does not interrupt the scored window"
  check (ends.validResume && ends.muted == 4 && ends.resumeClock == 0 && ends.resumeLimit == 0)
    "startup and a return during drain cannot add skips in the scoring window"
  let badStep := scoreSpeaker 1 line line (floats [0,2]) w
  check (!badStep.validResume) "reject an adjacent jump of two frames"
  let badClock := scoreSpeaker 1 line ⟨4,floats [0,8,16]⟩ (floats [0,-1,4]) w
  check (!badClock.validResume) "reject output timing outside the oscillator envelope"
  check (close a.rough (0.25/3)) "roughness charges speed changes across a mute"
  let constant := scoreSpeaker 1 line line (floats [0,1.5,3,4.5]) w
  check (constant.rough == 0) "steady playback has no change in speed"
  let pending := scoreSpeaker 1 line line (floats [0,1,-1,-1,-1,5,6.5]) ⟨0,2,3⟩
  let resolved := scoreSpeaker 1 line line (floats [0,1,-1,-1,-1,5,6.5]) ⟨0,2,5⟩
  let tailCap := roughnessDrainCap (1 : Float) 0.5 3
  check (pending.pendingRough && !resolved.pendingRough && pending.rough == 0 &&
    close resolved.rough (0.25/5) && resolved.rough ≤ tailCap &&
    roughnessDrainCap (1 : Float) 0 3 < resolved.rough)
    "an unresolved speed change needs a drain allowance at the actual speed bound"
  check (close a.coveredSeconds 3) "covered duration excludes muted and skipped source frames"
  check (a.first[3]!.isNaN && close a.first[6]! (3+1/1.5)) "no cover across gaps"
  let b := scoreSpeaker 1 line line (floats [0.5,1.5,0.5,1.5]) w
  check (close b.coveredSeconds 1 && b.heardFrames == 1 && a.heardFrames == 3)
    "only first covers count, even across a gap"
  let credit := RequestBuffer.matchedSlots (1/2 : Float)
  check (close (credit 3 4 4 7 1 7) 4 && close (credit 9 4 5 7 1 7) 6 &&
      close (credit 9 4 7 7 1 6) 6 && close (credit 3 4 7 7 1 4) 4)
    "the stronger count wins only after subtracting the unused quota"
  -- Six actual commands fill six of seven places. With four forced,
  -- using the raw six again against demand four would overpay by two.
  let demand := RequestBuffer.demand 7 1 4 0 0
  let actual := RequestBuffer.demand 7 1 6 0 0
  check (demand.toFloat - credit 9 4 6 7 1 demand == actual.toFloat - 6 &&
      demand.toFloat - RequestBuffer.crossingSlots (1/2 : Float) 9 < actual.toFloat - 6)
    "a decrease in demand and a first cover cannot both pay for the same slot"
  check (close b.first[1]! 0.5 && b.skipped == 2) "first interpolated cover and repeated frames"
  let c := scoreSpeaker 1 line line (floats [0,1,-1,-1,4,5]) ⟨2,4,2⟩
  check (c.breaks == 0 && c.muted == 2 && c.skipped == 0) "a mute starting before the scored interval remains a miss"
  let d := scoreSpeaker 1 line line (floats [-1,0,1,2,3,4,5,6,7]) w
  let e := scoreSpeaker 1 line line (floats [-1,-1,0,1,2,3,4,5,6]) w
  let target := Field.path (fun t => if t < 3 then 1 else 2)
  let pair := scoreTrace line target #[d,e] w #[0,1]
  let v := pair.costs
  check (close pair.staticSync v.sync && close pair.residualSync 0)
    "signed static offsets remove a fixed delay from the residual"
  let partialPair := scoreTrace line target #[d,e,{ e with first := floats [] }] w #[0,1,100]
  check (close partialPair.staticSync (1/9) && close partialPair.residualSync 0)
    "an unplayed speaker contributes only to the normalization"
  check (close v.sync 0.25 && close v.latency 1.5 && close v.tracking 0.5 &&
    close v.missed 0.25 && close v.roughness 0) "source-frame scoring"
  let left := speakerAccount line target line d w
  let right := speakerAccount line target line e w
  let prices : EvalWeights Float := ⟨1,1,1,1,1⟩
  let quiet := scoreSpeaker 1 line line (floats [-1,-1,-1,-1,-1,-1,-1,-1]) w
  let single := scoreTrace line target #[d,quiet] w #[0,1]
  let missBill (xs : List Float) :=
    let trace := scoreSpeaker 1 line line (floats xs) w
    (scoreTrace line target #[trace] w #[0]).costs.missed * (w.stop - w.warm)
  check (close (missBill [-1,-1,2,3,4,5]) 2 && close (missBill [0,1,-1,-1,4,5]) 2 &&
      close (missBill [0,1,2,3,-1,-1]) 2 && close (missBill [0,-1,2,-1,4,5]) 2 &&
      close (missBill [0,1,-1,-1,6,7]) 4)
    "two silent slots have the same miss price in any grouping and two extra skips add two"
  check (close pair.pairSeconds 6 && close pair.maxSeparation 1 &&
      (pair.pairRms 2 6).any (fun x => close x 1) &&
      close partialPair.pairSeconds 6 && (partialPair.pairRms 3 6).any (fun x => close x 1) &&
      single.pairSeconds == 0 && (single.pairRms 2 6).isNone)
    "pair spacing uses joint playback time and is undefined when nobody plays together"
  let localSaving := (left.saving prices 0 + right.saving prices 0) / 2
  check (close (localSaving - v.sync) (1 - v.weightedSum prices) &&
    !close localSaving (1 - v.weightedSum prices) &&
    close (left.saving prices 0 / 2) (1 - single.costs.weightedSum prices) &&
    !close (left.saving prices 0) (1 - single.costs.weightedSum prices))
    "charge pair sync once and keep every output slot when only one speaker plays"
  let oldAccount := {left with pending := 1}
  let later := oldAccount.replay {right with pending := 0}
  check (close later.costs.latency right.costs.latency && close later.costs.missed left.costs.missed &&
    later.pending == 1 && close (later.saving prices 1) (later.saving prices 0 - 1))
    "replay updates frame timing and preserves the original missed outputs and roughness allowance"
  let (s,l,t) := frameCosts #[some 2,none,some 5] 1 2 0.5
  check (close s 0.5 && close l (5/6) && close t (5/6)) "partial coverage normalization"
  let held : Held := (∅ : Held).insert (0,0)
  let ys := recordBlock line 1 0 4 1 held [(0,0),(1,1),(2,2),(3,3)] w true w.stop (1,3)
    none (fun _ _ => none) {}
  check (commandSkip (0.25 : Float) 100 111 10 == 0 && commandSkip (0.25 : Float) 100 116 10 == 5 &&
      commandSkip (0.25 : Float) 100 101.25 0 == 0 && commandSkip (0.25 : Float) 0 2.125 1 == 0)
    "charge only forward jumps beyond the gap and preserve whole skips"
  -- Erasing the middle position merges the two fractional advances into one skip.
  let audible := (extraMissed (0 : Float) 4 2).toFloat
  let offered := commandSkip (0.25 : Float) 0 1.25 0 + commandSkip (0.25 : Float) 1.25 4 1
  check (audible == 1 && offered == 0.5 && audible == offered + erasedSkipPrice 0.25 1 &&
      offered + 0.25 < audible)
    "pay for both advances adjacent to an erased position"
  check (ys.late == 2 && ys.policy == 0 && ys.erasedPlays == 2 && ys.issuedAdvance == 0)
    "a late prefix with all commands issued counts only the late samples"
  let certify (t : Float) (out : List (Nat × Float)) (n : Nat) :=
    recordBlock line t 0 4 1 held out w true w.stop (0,0) none
      (fun _ k => if out.any (·.1 == k) then none else some .delivery) {}
      (certificate := some (fun _ _ => n))
  let afterLate := certify 1 [(0,0),(1,1),(2,2),(3,3)] 2
  let separated := certify (-1) [(0,0),(2,2)] 1
  check (afterLate.consistent && afterLate.coveredSlots == 2 &&
      separated.consistent && separated.coveredSlots == 2 &&
      !(certify (-1) [(0,0),(2,2)] 2).consistent &&
      !(certify 1 [(0,0),(1,1),(2,2),(3,3)] 3).consistent)
    "a run begins after late erasures and cannot claim a hole or cross a callback boundary"
  let ys := ys.samples
  check (ys[0]! < 0 && ys[1]! < 0 && ys[2]! == 2 && ys[3]! == 3) "partial late callback"
  check (!playableAt held 0 4 2 3.5 && !playableAt held 0 4 2 4.5 &&
    playableAt held 0 4 1 3) "strict lookahead boundary"
  check ((authorize held 0 2 (some (0,2))).isNone && recovered 3 [2,0] == [0,2] &&
    recovered 3 [3,0,4] == [0,1,2]) "FEC authorization and reconstruction"
  check (dueOrder (1,2,99) (1,3,0) == .lt && dueOrder (1,3,1) (1,3,2) == .lt &&
    dueOrder (2,0,0) (1,1,1) == .gt) "event order"
  let clk := clockPath ⟨-1,0.1,40⟩ (fun t => t/10000) 1000
  check (close (clk.timeAt (clk.read 1.234)) 1.234 && close (clk.read 0) 1000) "clock inversion"
  let (x0,w0) := networkDraw ⟨42⟩ 0
  let (x,w1) := networkDraw ⟨42⟩ 3
  let phi (y : Float) := Float.exp (-y*y/2)
  check (w0 == 1 && x0 == Rng.g ⟨42⟩ 1 && close (w1*(phi x+phi (x-3))/2) (phi x))
    "network mixture density correction"
  -- A disjoint FEC group does not authorize the intervening block. The
  -- actual receiver must suppress even a proposed play in the missing block.
  let hole := held.insert (0,2)
  let gated := recordBlock line (-1) 0 4 1 hole [(0,5)] w true w.stop (1,3)
    none (fun last _ => some (if last == some (0,5,0,0) then .delivery else .startup)) {}
  check (gated.unavailable == 1 && gated.samples[0]! < 0 && gated.policy == 3 && gated.duringRise == 2)
    "transport rejects a hole in the receiver's history"
  check (gated.causes.delivery == 3) "classification uses proposals even when authorization fails"
  testResumeFallback check line w hole
  testShortPlayback check
  let broken := recordBlock line (-1) 0 4 1 hole [] w true w.stop (0,0) none (fun _ _ => none) {}
  check (!broken.consistent) "reject unaccounted fresh mutes"
  let startup := fun cutoff => recordBlock line (-1) 0 4 1 hole [] w true cutoff
    (0,0) none (fun _ _ => some .startup) {}
  check ((startup w.stop).consistent && !(startup 3).consistent)
    "a negative first target exactly at the startup cutoff violates the bound"
  let cache := addHeldFrames 4 2 [] ([0,1,2,3] ++ [8,9,10,11])
  check (cache == [(0,4),(8,12)] && !frameHeld cache 5) "FEC preserves missing blocks"
  check (addHeldFrames 4 1 cache [4,5,6,7] == [(0,12)] &&
    addHeldFrames 4 1 [] [8,9,10,11,0,1,2,3] == [(8,12)]) "merge before eviction"
  for la in [1:5] do
    for i in [0:48] do
      let y := i.toFloat / 4
      check (candPlayableK la cache y == playableAt hole 0 4 la y) "controller lookahead vs transport"
  let costs : EvalWeights Float := ⟨cfg.rate,0,0,0,1⟩
  let p := deriveParams cfg 2 costs kn
  -- Expire at equality, exclude recovered IDs on both sides of the cut,
  -- and never reopen a gap on a duplicate or reordered packet.
  check (receiveGaps 4 5 10 [2,3] [3,6,8,10] == (true,2,[7,9]) &&
    receiveGaps 4 5 6 [1,2,3] [5,6] == (false,2,[3]) &&
    receiveGaps 4 11 10 [7,9] [7] == (false,0,[9]) &&
    receiveGaps 0 2 5 [] [3,5] == (true,2,[]))
    "a gap crossing the repair boundary must charge only unrecovered blocks"
  let jump := 1000000000
  check (liveBlockRange 3 0 jump == [jump-2,jump-1,jump])
    "a billion-block outage must scan only the grace window"
  let remote : AlgState (Fin 3) 2 Float :=
    { AlgState.init kn.latGrid with sync := some ⟨0,0,0,[],[],0,0,true⟩ }
  let resume := fun st => receiveAudio cfg {p with grace := 3} (cfg.host 0) st 0
    jump (jump*cfg.capBlock) 0 0 [jump*cfg.capBlock, (jump-2)*cfg.capBlock, jump*cfg.capBlock]
  let (recovered, nacks) := resume remote
  let (dup, more) := resume recovered
  let hist := fun (st : AlgState (Fin 3) 2 Float) =>
    assocGet st.curRoundStats 0 (AlgSpeakerStats.empty kn.latGrid)
  check (recovered.missing == [jump-1] && nacks.length == 1 &&
    (hist recovered).total == jump && (hist recovered).unrecovered == jump-2 &&
    dup.missing == recovered.missing && more.isEmpty && (hist dup).total == jump &&
    (hist (resume {remote with sync := none}).1).total == 0)
    "on resumption count each expired block once, only with a fresh clock estimate"
  testFirstProbe cfg p line hole
  testCopies cfg p check
  -- Only speaker 0 needs to buffer. Speaker 1's falling level cannot pay for that pause.
  let old : List (Fin 2 × Float) := [(0,0.125), (1,0.75)]
  let short := { p with weights := {costs with latency := 2*cfg.rate/kn.ermRoundDur} }
  let price := jumpThreshold cfg short old (fun r => if r == 0 then 0.625 else 0.25)
  let base := 2 * cfg.rate * kn.speedBound
  check (close price (cfg.rate * 0.5 / kn.ermRoundDur) && base < price &&
    close (jumpThreshold cfg short old (fun _ => 0)) base &&
    jumpThreshold cfg p old (fun _ => 0) == 0 &&
    close (jumpThreshold cfg p old (fun _ => 0.14)) (cfg.rate * (0.14-0.125) / kn.ermRoundDur))
    "charge only positive delay changes from the actual previous commands"
  check (holdCharge price price == price && holdCharge price (price+1) == 0 &&
    holdCharge price (-1) == 0 && holdCharge base price < price)
    "a tie can hold, accepting clears the charge, and speed alone can underprice a large rise"
  -- Three possible deadlines. Waiting for the longest removes the
  -- remaining forecast risk but costs more than the exposed audio.
  let small := {p with knobs := {kn with latGrid := 2, maxLat := 1}
                       weights := {costs with latency := 2*cfg.rate/kn.ermRoundDur}}
  let full := fun _ : Fin 2 => 1.0
  let risk := fun lv : Fin 2 → Float =>
    if lv 0 < 0.25 then 2*cfg.rate else if lv 0 < 1 then cfg.rate / kn.ermRoundDur else 0
  let durable := {small with weights := {costs with latency := cfg.rate/kn.ermRoundDur}}
  let gradual := {small with weights := {costs with latency := 1}, syncErrGate := kn.speedBound}
  let high : List (Fin 2 × Float) := [(0,1),(1,1)]
  let prompt := [onTimeTable 2, onTimeTable 2]
  let wanted := chooseBayesErmList cfg gradual prompt 0
  let proposal := chooseLevelsHystBaseList cfg gradual prompt 0 high wanted
  let descent := drainFloor gradual high 0
  check (wanted == [0,0] && proposal == wanted && 2 < base && !allowDownwardJump cfg gradual &&
    0.25 < descent && descent < 1 && close (1-descent) (drainStep gradual) &&
    gridPoint 2 (1 : Float) (gridBucket 2 1 descent) == 1)
    "a saving below the speed charge starts a fractional descent even when grid rounding would stall"
  let retained := retainedDelivery cfg gradual
    [1,0.25,0]
  check (retained 0.25 descent == 0 && retained 0.25 1 == costs.missed*cfg.rate/4 &&
    retained 1 0.25 < 0)
    "only newly covered grid bins earn delivery credit, reversing the deadlines reverses the sign"
  check (close (initialShare cfg small) 1 && close (initialShare cfg durable) 0.5 &&
      close (initialPrice cfg durable (renewalShare kn.ermRoundDur) [] full) (cfg.rate/kn.ermRoundDur) &&
      initialShare cfg p == 0 && !allowDownwardJump cfg durable)
    "amortize a persistent initial delay over its carrying break-even time"
  let half ← testProbePrice cfg p check close old full
  let room := discountRoom durable
  let saturated := {durable with knobs := {durable.knobs with
    speedBound := smoothRoom durable / durable.knobs.ermRoundDur}}
  let offer := fun r : Fin 2 => if r == 0 then 0.125 + 2*room else 0.25
  check (room > 0 && close (room + kn.speedBound * kn.ermRoundDur) (smoothRoom durable) &&
      close (discountRoom saturated) 0 &&
      close (transitionPrice cfg saturated old offer) (bufferCost cfg saturated old offer) &&
      close (transitionPrice cfg durable old offer) (1.5*room*cfg.rate/kn.ermRoundDur) &&
      close (transitionPrice cfg small old offer) (2*room*cfg.rate/kn.ermRoundDur) &&
      close (transitionPrice cfg p old offer) (room*cfg.rate/kn.ermRoundDur))
    "after reserving one round of speed correction only the remaining range gets a discount"
  testFillPrice cfg kn costs small gradual high check close
  let levels : List (Fin 2 × Float) := [(0,0.625),(1,0.25)]
  let levelAt := fun r => assocGet levels r 0
  let fromEmpty := residualLimit cfg durable [] levels levelAt 0
  let covered := residualLimit cfg small old levels levelAt half
  check (isLargeStep small old levelAt && covered == 0 &&
      close fromEmpty (residualRise cfg durable [] levels) &&
      residualLimit cfg durable [] levels levelAt 1 == 0 && fromEmpty > 0 &&
      close (riseAllowance cfg durable old offer) (room/2) &&
      riseAllowance cfg durable old (fun r => assocGet old r 0) == 0 &&
      covered < residualRise cfg small old levels &&
      unpricedFill cfg small old levels 0 > small.weights.missed * cfg.rate * covered)
    "only rising speakers need credit, and an omitted full payment violates the price limit"
  let cooldown := levelSwitchCooldown cfg durable.knobs
  check (addedDelay old levels == 0.5 && totalDelay levels == totalDelay old &&
      delayBalance cfg durable levels (cooldown-1) == delayBalance cfg durable old 0 &&
      close (delayBalance cfg durable levels cooldown - delayBalance cfg durable old 0)
        (2*drainStep durable) && descentBudget cfg small == small.knobs.maxLat)
    "equal total delay can hide refills and a premature switch earns no cooldown credit"
  let paid := largeStepPrice cfg small half old (fun r => assocGet levels r 0)
  check (paid > 0 && close (unpricedFill cfg small old levels paid) 0 &&
      unpricedFill cfg small old levels 0 >
        small.weights.missed * cfg.rate * residualBalance cfg small levels cooldown &&
      close (residualBalance cfg small levels cooldown) (2*smoothRoom small) &&
      residualCap cfg small (cooldown-1) == 0 &&
      close (residualCap cfg small cooldown) (smoothRoom small) &&
      close (fillCap cfg small cooldown) (2*small.knobs.maxLat) &&
      close (residualCap cfg durable cooldown)
        (refillShare durable * (durable.knobs.maxLat + drainStep durable) + initialReserve cfg durable))
    "an uncharged large switch exceeds the smooth allowance but a paid one leaves no residual"
  let swing := drainStep saturated
  let midpoint : List (Fin 2 × Float) := [(0,swing),(1,swing)]
  let up : List (Fin 2 × Float) := [(0,2*swing),(1,2*swing)]
  let zeroes : List (Fin 2 × Float) := [(0,0),(1,0)]
  check (!revised [] midpoint && !revised midpoint midpoint && revised midpoint up &&
      revised up zeroes && revised old levels &&
      close (revisionCap cfg small 1) (cfg.rate * smoothRoom small) &&
      close (revisionCap cfg durable 1) (cfg.rate * residualCap cfg durable cooldown))
    "count changes in either direction, including redistribution at constant total delay"
  let fastRounds := {p with knobs := {kn with ermRoundDur := cfg.blockDur}}
  let fee := cfg.rate * residualStep cfg p
  let targetHz := Float.exp (maxClockLogRateK + 0.5) / 600
  check (close (triggeredResidualRate cfg p) (fee * (1/kn.ermRoundDur + targetHz)) &&
      fee / kn.ermRoundDur < triggeredResidualRate cfg p &&
      triggeredResidualRate cfg p < residualRate cfg p &&
      close (triggeredResidualRate cfg fastRounds) (residualRate cfg fastRounds) &&
      residualRate cfg fastRounds < cfg.rate * residualStep cfg fastRounds * triggerRate fastRounds)
    "omitting target changes undercharges long rounds and dropping cooldown overcharges short rounds"
  let span := kn.ermRoundDur * (cfg.hosts.length + 1).toFloat
  let counted := prefixRevisionLimit cfg p span
  let opening := cfg.rate * residualCap cfg p 0
  check (close (prefixResidualLimit cfg p 0) opening &&
      close counted ((span + cfg.blockDur) * triggerRate p + 1 + 1) &&
      close (prefixResidualLimit cfg p span) (opening + fee * counted) &&
      opening + fee * counted < cfg.rate * residualCap cfg p (natFloor (span * cfg.rate)))
    "prefix cost takes the tighter of the cooldown and the expected trigger count"
  let balanced := {saturated with syncErrGate := 2*swing/saturated.knobs.lqrGateFrac}
  check (swing > 0 && close (drainStep balanced) swing && close (smoothRoom balanced) swing &&
      close (refillShare balanced) 0.5 &&
      close (residualRate cfg balanced)
        ((residualCap cfg balanced cooldown - residualCap cfg balanced 0) *
          cfg.rate * cfg.rate / cooldown.toFloat) &&
      close (residualRise cfg balanced midpoint up) (2*swing) &&
      close (residualRise cfg balanced midpoint zeroes) 0 &&
      close (residualRise cfg balanced midpoint midpoint) swing &&
      close (residualRise cfg balanced [] midpoint) swing &&
      close (refillShare {balanced with syncErrGate := 0}) 0 &&
      residualRise cfg balanced up zeroes < 0)
    "opposite changes share a single refill allowance, a double descent violates the limit"
  check (close (fillAllowance cfg small 1 0 paid 0) (small.weights.missed * cfg.rate * 0.5) &&
      close (fillAllowance cfg small 1 0 paid paid) 0 &&
      close (fillAllowance cfg small 0.25 0 paid 0) (small.weights.missed * cfg.rate * 0.25))
    "switch budget pays for a single fill after deducting hold, capped by total delay credit"
  testPaidJump check close cfg small
  let first := refineLevels cfg small half [] full full risk
  let free := refineLevels cfg {small with weights := {costs with missed := 0}} half [] full full risk
  check (first.1 0 == 0.25 && first.1 1 == 0.25 &&
      close first.2 (cfg.rate * 0.5 / kn.ermRoundDur) && free.1 0 == 1 && free.2 == 0 &&
      initialPrice cfg small half old full == 0)
    "price initial filling once, retain the incumbent on ties, and honor zero missed weight"
  let emptyStart : AlgState (Fin 3) 2 Float := AlgState.init kn.latGrid
  let fast := {emptyStart with edges := [(1,⟨0,0,0,0.01⟩)]}
  let both := setEdgeEst fast.edges 2 ⟨0,0,0,0.18⟩
  testFirstReview cfg p old fast both check close
  check (syncWait p emptyStart 1 0 == .noEdge && syncWait p fast 1 (p.fenceAge+1) == .expired &&
    syncWait p fast 1 0 == .capture && syncWait p {fast with capCount := 1} 1 0 == .schedule &&
    syncWait p {fast with levels := old} 1 0 == .ready &&
    syncWait {p with syncBudget := 0} {fast with levels := old} 1 0 == .budget)
    "a recent response without a schedule must not count as rejected for uncertainty"
  let tracking := {p with weights := {costs with tracking := cfg.rate}}
  let pricedAt := fun t => computeLevelList cfg tracking both t [[]] []
  let target := kn.maxLat / 2
  let started := (stepHanded cfg tracking cfg.sender {fast with edges := both} 0 [(0,target)] 0).state
  check (started.levels == pricedAt target && started.levels != pricedAt emptyStart.lastTarget)
    "the first audio handover uses its observed target even when all probes arrived earlier"
  let deadline := min kn.maxReplyLag kn.maxLat
  let cutoff := natFloor (Float.ceil (deadline / cfg.blockDur))
  let handed (s : AlgState (Fin 3) 2 Float) (b : Nat) :=
    let t := b.toFloat * cfg.blockDur
    (stepHanded cfg p cfg.sender {s with capCount := b} t [] t).state
  check ((handed fast (cutoff-1)).levels.isEmpty &&
      (handed fast cutoff).levels.length == 2 &&
      (handed emptyStart cutoff).levels.length == 2 &&
      (handed {fast with edges := both} 0).levels.length == 2)
    "capture handovers set every level at timeout, even for a missing capture block"
  check (!handoverDecision cfg p {fast with capCount := cutoff-1} 0 &&
      handoverDecision cfg p {fast with capCount := cutoff} 0 &&
      handoverDecision cfg p {emptyStart with capCount := cutoff} 0 &&
      handoverDecision {cfg with host := fun r => if r == 0 then 0 else 1} p fast 0 &&
      handoverDecision {cfg with host := fun _ => 1} p fast 0)
    "offline speakers have a bounded wait and unrelated hosts never delay startup"
  testClockTerms cfg p old check close
  let scaled := deriveParams cfg 2 { costs with tracking := 3 * cfg.rate } kn
  let fullRisk := deriveParams cfg 2 scaled.weights {kn with syncRisk := 1}
  check (close (3.5 * kn.syncRisk * square scaled.syncBudget) 1 &&
    close (3.5 * square fullRisk.syncBudget) 1 &&
    3.5 * square scaled.syncBudget > 1 &&
    close scaled.syncErrGate 0.25 && scaled.syncErrGate == fullRisk.syncErrGate)
    "risk must scale admission for tracking and sync without discounting the actuator error"
  testStaticCharge check close
  testAdmission cfg kn costs check close
  let bMax := baseRttCeiling scaled.syncBudget kn.maxReplyLag
  let k : Float := maxClockLogRateK
  let floor := Float.exp (-k) * bMax - (Float.exp (2*k)-1)*kn.maxReplyLag
  check (close floor (2*scaled.syncBudget)) "RTT ceiling inverts the clock-corrected floor"
  let pi := Float.acos (-1)
  let hostTilt := 2 * (7/5 : Float) * (3/5)
  -- The first two nonzero terms integrate 1 - t²/2. At zero, both
  -- truncations give exactly half. In the tails retain the ratio bound.
  check (close (normalIntegralStep (1 : Float) 2).1 (1 - 1/6) &&
    close (normalIntegralStep (1 : Float) 3).1 (1 - 1/6 + 1/40) &&
    close (centralCdfUpper pi 0 0) 0.5 &&
    close (centralCdfUpper pi (-1) 1) (0.5 - (1-1/6)/Float.sqrt (2*pi)) &&
    close (centralCdfUpper pi 2 1) (normalCdfUpper pi 2) &&
    centralCdfUpper pi 1 1 < centralCdfUpper pi 1 0)
    "the Gaussian bound must use the correct sign, term count and tail branch"
  let pairs := 1
  -- At the median under the squared endpoint tilt, half of its mass
  -- is admitted. The midpoint is less variable and admits strictly more.
  let medianTilt := Float.exp (2*rttLogVariance) / 1000
  let vp := (7/5 : Float)^2 * (3/5 : Float)^2
  let mid := midpointMassLower pi medianTilt pairs
  let product := productRttSqUpper pi medianTilt pairs
  check (close midpointRttLogVariance (rttLogVariance - vp/2) &&
      0.5 < mid && mid < 1 && midpointMassLower pi 0 pairs == 0 &&
      close (midpointRttSqUpper pi medianTilt pairs)
        (2e-6 * Float.exp (2*rttLogVariance) * (0.5 - (1-rttOrderCap pi pairs)*mid)) &&
      midpointRttSqUpper pi medianTilt pairs < product &&
      !close midpointRttLogVariance (rttLogVariance - vp) &&
      truncatedRttSqUpper pi 0 pairs == 0)
    "shared route variance survives the midpoint and the losing endpoint earns a strict credit"
  testSplitCredit check close pi bMax hostTilt pairs
  check (close (rttOrderCap pi pairs) (centralCdfUpper pi (hostTilt / Float.sqrt 2) pairs) &&
      0 < rttOrderCap pi pairs && rttOrderCap pi pairs < 1 &&
      !close (rttOrderCap pi pairs) (centralCdfUpper pi hostTilt pairs))
    "the squared RTT tilt compares two private host coordinates with variance two"
  check (close (forcedMuteProbUpper pi 0 pairs) 1 && close (staticOffsetSqUpper pi 0 pairs) 0 &&
    forcedMuteProbUpper pi bMax pairs < forcedMuteProbUpper pi (bMax/2) pairs &&
    staticOffsetSqUpper pi bMax pairs > staticOffsetSqUpper pi (bMax/2) pairs)
    "RTT tail and truncated offset move in opposite directions"
  let empty := AlgSpeakerStats.empty kn.latGrid
  let edge : AlgEdgeEst Float := ⟨0,0,0,0.02⟩
  let measured (rtt : Float) := speakerDeliveryForecast cfg p [(1,{edge with minRtt := rtt})] 0 empty
  testRttSignal check close
  testDeliverySlack cfg p check close
  testOpening cfg p check close
  let observedRtt := 0.18
  let direct := cfg.speakerLead 0 + (cfg.capBlock + cfg.outBlock 0 + p.lookahead).toFloat / cfg.rate +
    kn.delayPad + observedRtt/2
  let deadlines := List.range (kn.latGrid+1)
  let grid := gridPoint kn.latGrid kn.maxLat
  let forecast := measured observedRtt
  check (deadlines.all (fun j => decide (direct ≤ grid j) || forecast.getD j 0 == 1) &&
    deadlines.any (fun j => grid j < kn.retxRttMult * observedRtt && forecast.getD j 1 < 1) &&
    deadlines.any (fun j => grid j < observedRtt/2 && (measured 0).getD j 1 < 1))
    "one-way startup floor and partial risk before a retransmission can arrive"
  let risks (stats : AlgSpeakerStats Float) :=
    speakerMissRisk cfg p [(1,edge)] 0 stats
  testDeliveryReports cfg p check close
  testBlockedPricing cfg p edge check close
  let pricing := { p with weights := { costs with latency := 0, tracking := 1 } }
  check (close (floorPrice pricing 1 0 0.5) (-0.75) && close (floorPrice pricing 0 0 0.5) 0.25 &&
    floorPrice pricing 1 0.5 0.5 == 0) "raising a level toward the target credits tracking"
  let split := fun r : Fin 2 => if r == 0 then 0.0 else 1.0
  let spreadTest := {small with weights := {costs with sync := 2}}
  check (close (levelSpread spreadTest split) 1 && close (gridSpread spreadTest split) 1.25 &&
      close (levelSpread spreadTest (fun _ : Fin 2 => 1)) 0)
    "charge a split command at the continuous mean and at its nearest grid anchor"
  let first := risks empty
  let filled := risks (recordDelay kn empty 0.01)
  for row in [first, filled, risks (recordLost empty)] do
    check (row.length == max 1 kn.latGrid + 1 &&
      (row.zip row.tail).all (fun (a,b) => 1 ≥ a && a ≥ b && b ≥ 0))
      "miss probabilities are decreasing on the grid"
  check (first.head? == some 1 && first.getLast?.any (fun v => 0 < v && v < 1) &&
    filled.head? == some 1 && filled.all (fun v => 0 ≤ v && v ≤ 1)) "single miss probability"
  check (close (forecastContribution 3 9 0 0 (1.0 : Float)) 0.25 &&
    close (forecastContribution 3 0 0.1 0.1 (0.25 : Float)) 0.25) "prior weight and startup boundary"
  let lost := recordLost empty
  let delayed := physicalBlock cfg p 0 0 (some 0.1) lost
  let survival := rawTable kn.latGrid delayed
  check (survival.head? == some 1 && survival.getLast? == some 0.5 &&
    (rawTable kn.latGrid empty).all (· == 0)) "future table counts losses and delayed recovery"
  let absent : FirstReceipts := ∅
  let receipts := absent.insert (1,0) 0.1
  let demand := demandAt 4 1 4 (0 : Float) kn.maxLat
  let pair := requests 0.25 ⟨1,1,8,0⟩ 8 (some (0,0,0,8)) 2 demand
  let q : Requests Float := (some ⟨(0,0),0⟩,some ⟨(2,2),kn.maxLat⟩)
  check (pair == some q && requests 0.25 ⟨1,1,8,0⟩ 8 (some (1,0,0,8)) 2 demand == some (q.1,none))
    "a gap allows a second request at the new command"
  let got (b : Nat) := if b == 2 then some (0.1 : Float) else none
  let onTime := service cfg p 0 (fun _ => 0) got 0.2 q
  let tie := service cfg p 0 (fun _ => 0) got 0.1 q
  let slack := service cfg p 0 (fun _ => 0) (fun _ => some 0.1) 0.2 (q.1,none)
  check (onTime == ⟨true,true,true⟩ && tie == ⟨true,false,true⟩ &&
    tie.early == 1 && tie.lower == 0 && tie.upper == 1 &&
    slack.gridMiss == 1 && slack.slack == 1 && slack.upper == 0)
    "receipt ties, recovered fallback and credit for a later callback"
  let observed (miss : Bool) := auditRequests cfg p 0 (kn.maxLat + 2) line absent
    [⟨0,0.2,0.2,(q.1,none),miss,1⟩] default (fun b => line.starts[b]!)
  check ((observed true).isOk) "charge a missing block"
  testOrderedDeadline check p.weights q
  let fault := observed false
  check (fault matches .error _) "an absent block cannot serve the callback"
  let shortDrain := auditRequests cfg p 0 0.2 line absent [⟨0,0.1,0.1,(none,q.2),true,1⟩] default (fun b => line.starts[b]!)
  check (shortDrain matches .error _) "reject unresolved grid deadlines"
  let sameTime := auditRequests cfg p 0 (kn.maxLat+2) line receipts
    [⟨0,0.1,0.1,(q.1,none),false,1⟩] default (fun b => line.starts[b]!)
  check (sameTime matches .error _) "the remote callback precedes an equal-time packet arrival"
  let wrongTime := auditRequests cfg p 0 (kn.maxLat+2) line receipts
    [⟨0,0.2,1 + (cfg.speakerLead 0) * Float.exp maxClockLogRateK,(q.1,none),false,1⟩] default (fun b => line.starts[b]!)
  check (wrongTime matches .error _) "detect a callback earlier than the hardware limit"
  let prices : SenderPrices 2 := (∅ : SenderPrices 2).insert 0 [(0,kn.maxLat)]
  let repeated : List RequestRun := [⟨0,0.2,0.2,(q.1,none),true,cfg.capBlock+1⟩]
  let debit ← IO.ofExcept (auditDemand cfg p 0 (kn.maxLat+2) line absent prices repeated
    (cfg.capBlock+1) default)
  check (debit.nominal == cfg.capBlock && debit.excess == 1 && debit.upper == cfg.capBlock+1)
    "one source block cannot pay for an extra repeated request"
  let partialUse ← IO.ofExcept (auditDemand cfg p 0 (kn.maxLat+2) line absent prices
    [⟨0,0.2,0.2,(q.1,none),true,1⟩] 1 default)
  check (partialUse.unfilled + 1 == cfg.capBlock && partialUse.upper - partialUse.unfilled == 1)
    "return unused frames even for a partially used late block"
  check (lateBlockLimit (6 : Float) 4 3 1 == 2 && lateBlockLimit (0 : Float) 4 3 1 == 1 &&
    lateBlockLimit (6 : Float) 0 3 1 == 1 && lateBlockLimit (6 : Float) 4 0 1 < 1)
    "unscale a source allowance, handle zero weights and detect an undercharge"
  let truncated := auditDemand cfg p 0 (kn.maxLat+2) line absent prices repeated cfg.capBlock default
  check (truncated matches .error _) "detect a dropped request in the demand audit"
  let stale ← IO.ofExcept (auditDemand cfg p 0 (kn.maxLat+2) line receipts prices repeated
    (cfg.capBlock+1) default)
  check (stale.nominal == 0 && stale.reprice == cfg.capBlock+1)
    "a shorter receiver deadline is charged separately"
  let timely (b : Nat) (x : Float) := b == 2 && x ≥ kn.maxLat
  let priced (b : Nat) := if b == 2 then some kn.maxLat else none
  let crossing : Requests Float := (none,some ⟨(1,2),kn.maxLat⟩)
  check (endpoint (some q) == some 2 && correction priced timely (some crossing)
    (served crossing timely) == some .fringe && correction priced timely (some (q.1,none)) false ==
    some .boundary && correction priced timely (some (none,none)) false == some .unpositioned &&
    saved (fun _ => some 0) timely (some q) (served q timely) == 1 && blockCharge cfg.capBlock 0 == 0)
    "fallback credit, earlier block, accounting boundaries and unused capacity"
  let sends : List (Nat × Unit × Option SymbolId) :=
    [(1,(),none),(2,(),some (0,0)),(1,(),some (0,1)),(1,(),some (0,0))]
  check (systematicIndex 1 (0,0) 9 sends == some 11 && systematicIndex 1 (1,0) 9 sends == none &&
    packetLoss true true true true == some .outage && packetLoss false true true true == some .storm &&
    packetLoss false false true true == some .mac && packetLoss false false false true == some .drop)
    "directed offsets, symbol identity and competing packet losses"
  testParitySlots check cfg p
  let shortBuffer := {cfg with capBuffer := 1}
  let cap : Device := ⟨line,#[⟨0.05,0,false,false⟩]⟩
  checkArrivalMisses check
  let adjusted := crossingGap (1 : Float) 100 105 4
  check (adjusted == -11 && coverageOk 1 adjusted 100 96 5 && !coverageOk 1 adjusted 100 95 5)
    "a five-sample initial run cannot hide a separate restart on every output"
  let gap := crossingDeficit (1 : Float) 100 100
  check (coverageOk 1 gap 100 95 1 && !coverageOk 1 gap 100 95 0 && !coverageOk 1 gap 100 94 1)
    "one miss covers at most three crossings beyond the endpoint allowance"
  check (arrivalPrice 2.0 1.0 3.0 1.0 == 5 && arrivalPrice 2.0 1.0 3.0 4.0 == 9 &&
    arrivalPrice 2.0 0.0 3.0 4.0 == 8 && crossingLoss (1 : Float) == 3 &&
    crossingDeficit (1 : Float) 100 100 == 2) "constrained arrival price and crossing allowance"
  -- For latency price 2 and one unit of squared sync, playing at 2
  -- costs 5. Forcing exact alignment at 3 would overcharge by one.
  check (pairedArrivalPrice 2.0 0.0 1.0 0.0 1.0 3.0 == 5 &&
    pairedArrivalPrice 0.0 1.0 1.0 0.0 0.0 2.0 == 2 &&
    pairedArrivalPrice 0.0 1.0 1.0 5.0 0.0 2.0 == 0 &&
    pairedArrivalPrice 2.0 0.0 0.0 0.0 1.0 3.0 == 2 &&
    pairedArrivalPrice 2.0 0.0 1.0 0.0 1.0 (-1.0) == 2)
    "finite sync prices permit partial alignment and free common waiting"
  let refs := advanceFrames (floats [1,2,6,7,12]) 4 2 2 0.5 1
  check (refs == #[7,7,15,15,0] && advanceDelay 0.5 1 6 4 1 == 2 &&
      advanceSlope 0.5 1 4 8 2 == 2 && advanceSlope 0.5 1 4 8 1 == 4 &&
      advancePrice (1 : Float) 2 1 3 5 == 9 &&
      advancePrice (1 : Float) 2 1 3 0.5 == 1.5 && advancePrice (1 : Float) 0 1 3 5 == 3)
    "future deadlines, bounded tracking gradient and latency-only prices"
  testRequestMiss check
  testRecoveryPrices check
  let offers := floats [1,9,1,7,7,1]
  let (total,allowance) ← IO.ofExcept (arrivalCharge offers 10 1.5)
  check (total == 24 && allowance == 10.5 && arrivalCut offers 4 1.5 == 4 &&
    arrivalCut offers 10 0 == 10 && arrivalCut offers 10 6 == 0 &&
    arrivalCut offers 10 4 == 1)
    "arrival cap counts within-block spikes, repeated prices and fractional omissions"
  let adjacent := Float.ofBits ((1.0 : Float).toBits + 1)
  let varied := floats [0,-0.0,1,adjacent,0.25,1,3,1e-180]
  for (rank,expected) in [(1,adjacent),(2,1.0),(3,1),(4,0.25),(5,1e-180),(6,0),(7,0)] do
    check (arrivalCut varied 3 rank == expected) "rank across exponents, adjacent doubles and signed zeros"
  check (arrivalCharge (floats [-1,3]) 1 1 matches .error _)
    "negative prices cannot participate in unsigned rank selection"
  testLossClearance
  let x : LossInputs Float := ⟨false,false,0.25,0.5,0.125⟩
  check (x.disruption == 0.0625 && {x with quietMac := x.mac}.disruption == 0.0 &&
    {x with outage := true}.disruption == 0.4375 && {x with drop := 1}.disruption == 0.0)
    "outage and MAC boosts cannot charge the same independent packet loss twice"
  testExposure cfg.rate cfg.capBlock
  check (x.risk == 0.625 && {x with storm := true}.risk == 1.0 &&
    x.sample 0.25 0.5 == none && x.sample 0.1 0.1 == some .mac &&
    x.sample 0.25 0.1 == some .drop) "strict thresholds and disjoint MAC and drop probabilities"
  let timelyPacket : Originals := (∅ : Originals).insert (1,0) ⟨.delivered 0.09 0.1,x,0,⟨0.5,1,0⟩,false,false⟩
  let missing := auditPhysical shortBuffer p 0 cap prices absent timelyPacket ∅ cfg.capBlock default
  check (missing matches .error _) "a timely systematic packet must have a transport receipt"
  let lostPacket : Originals := (∅ : Originals).insert (1,0) ⟨.lost .outage,{x with outage := true},0,default,false,false⟩
  testRetryBands check close shortBuffer p cap prices receipts
  let send (q i : Nat) (t : Option Float) : WireAttempt := ⟨q,i,t,none,fun _ => 0.75⟩
  let immediate := {send 1 0 none with handed := some 0}
  let tries := [send 2 0 (some 0.2),immediate,send 0 0 none]
  let stopped := auditRecovery 2 0 0 0 (send 3 0 none :: tries) (· ≤ 0.2)
  check (stopped.recovered && stopped.remaining == 0.0625 && stopped.attempts == 2 &&
    protection 0.03125 stopped.remaining == 0.5 && protection 0.03125 (0 : Float) == 1)
    "both pivotal chances count, and a send after success cannot lower the product"
  let first := auditRecovery 2 0 0 0
    [send 2 0 (some 0.1),{immediate with arrival := some 0.2},send 0 0 none] (· ≤ 0.2)
  let fallback := auditRecovery 2 0 0 1 [send 2 0 (some 0.1),immediate] (· ≤ 0.2)
  check (stopped.handover == 0.75 && stopped.requested == 0.75 && stopped.copy == 1.5 &&
    first.handover == 0.75 && first.requested == 0 && first.copy == 0.75 &&
    fallback.initial == 0.75 && fallback.handover == 0 && fallback.requested == 0.75)
    "separate copies by send event, stop after success, and charge a first systematic only once"
  let scheduled := auditRecovery 2 0 0 0
    [{send 2 0 (some 0.1) with handed := some 1},immediate,send 0 0 none] (· ≤ 0.2)
  check (scheduled.handover == 0.75 && scheduled.scheduled == 0.75 && scheduled.requested == 0)
    "a scheduled systematic symbol at a later handover earns separate credit"
  let limited ← IO.ofExcept (auditProtection 2 stopped #[])
  check (limited[0]!.credit == 0 && limited[1]!.credit == 0.5 && limited[2]!.credit == 0.75 &&
    limited[2]!.omitted == 0.75 && cappedCredit (0.125 : Float) 0.25 0.75 == 0.5)
    "truncate the crossing packet and omit all later opportunities"
  check (limited[0]!.crossing == 0 && limited[0]!.later == 1.5 &&
    limited[1]!.crossing == 0.25 && limited[1]!.later == 0.75 &&
    limited[2]!.crossing == 0 && limited[2]!.later == 0.75 &&
    throughCredit (0.125 : Float) 0.25 0.75 == 0.75 &&
    throughCredit (0.25 : Float) 0.25 0.75 == 0 && throughCredit (0 : Float) 0 1 == 0 &&
    throughCredit (0 : Float) 1 1 == 1)
    "keep the crossing packet in full and stop at the threshold, including at zero"
  -- After a lost original and an on-time sibling, either of the next
  -- two rows could complete the rank. Only the second lies past 1/4.
  let after (i : Nat) := auditRecovery 2 2 0 0
    [send 3 i (some 0.2),send 2 2 none,send 1 1 (some 0.1),send 0 0 none] (· ≤ 0.2)
  let rows ← IO.ofExcept (auditProtection 3 (after 3) #[])
  let copy ← IO.ofExcept (auditProtection 3 (after 0) #[])
  check (rows[0]!.laterParity == 1.5 && rows[2]!.laterParity == 0.75 &&
    rows[3]!.laterParity == 0 && copy[2]!.later == 0.75 && copy[2]!.laterParity == 0)
    "count each omitted parity row once and exclude copies and the crossing row"
  check (rows[0]!.observedParity == 1 && rows[2]!.observedParity == 1 &&
    rows[3]!.observedParity == 0 && copy[2]!.observedParity == 0)
    "the first parity receipt tests the incoming product even at equality"
  check (stoppedAllowance (0.5 : Float) 0.75 0.25 1 == 0.25 &&
    stoppedAllowance (0.5 : Float) 1.5 1 1 == -0.5 &&
    stoppedAllowance (1 : Float) 0 0 1 == 1 && stoppedAllowance (0 : Float) 1 0 1 == 0)
    "retain signed allowance samples and avoid division at unit budget"
  let rejected := auditProtection 2 {stopped with remaining := -1} #[]
  check (rejected matches .error _) "reject a negative protection product"
  let risks (i : Nat) : Float := if i == 0 then 0.5 else 0.25
  check (erasureCurve 0 2 risks [1,0] == [0,0.375,0.5] &&
      erasureCurve 1 2 risks [1,0] == [0,0.125,0.25] &&
      erasureCurve 0 2 (fun _ => (1.0 : Float)) [1,0] == [0,0,1])
    "joint target erasure mass distinguishes one loss from a whole-group outage"
  check (erasureGroup 3 4 == [5,4,3] && erasureCurve 2 0 risks [2] == [0])
    "a zero parity budget cannot price an erased target"
  testReservedGroup check lostPacket x send
  let bothLost := lostPacket.insert (1,1) ⟨.lost .storm,{x with storm := true},1,default,false,false⟩
  let repeated := [send 2 2 (some 0.1), send 3 2 (some 0.2)]
  let shortRows ← IO.ofExcept (auditGroup 1 0 2 2 true true false bothLost repeated (· ≤ 0.2) #[])
  check (shortRows[1]!.observed == 0 && shortRows[2]!.observed == 1 && shortRows[2]!.parityShort == 1 &&
    shortRows[2]!.dataLate == 0) "duplicate parity cannot cover two erased originals"
  let delayedOriginals := lostPacket.insert (1,1) ⟨.delivered 0.25 0.3,x,1,⟨0.5,1,0⟩,false,false⟩
  let lateRows ← IO.ofExcept (auditGroup 1 0 2 2 true true false delayedOriginals
    (send 1 1 (some 0.3) :: repeated) (· ≤ 0.2) #[])
  check (lateRows[1]!.potential == 0.375 && lateRows[1]!.parityShort == 0 &&
    lateRows[1]!.dataLate == 1) "an unerased symbol after the target deadline still costs rank"
  for (lane,packets') in [(true,lostPacket),(false,bothLost)] do
    let partialRows ← IO.ofExcept (auditGroup 1 0 2 2 lane true true packets'
      [send 2 0 (some 0.1)] (· ≤ 0.2) #[])
    check (partialRows.all fun v => v.potential == 0 && v.observed == 0 && v.outsideRepair == 1)
      "retain actual copy credit outside complete groups and guaranteed fresh lanes"
  let rank := auditRecovery 2 1 0 2 [send 5 0 (some 0.1),send 4 2 (some 0.2),send 3 0 none,
    send 2 0 none,send 1 1 (some 0.1)] (· ≤ 0.2)
  check (rank.recovered && !rank.before && rank.attempts == 2 && rank.copy == 0.75 &&
    rank.parity == 0.75 && rank.rank == 0 && rank.initial == 0.75) "failed copy counts once before parity, later copy earns nothing"
  let dup := auditRecovery 2 2 0 0 [send 2 2 (some 0.1), send 1 2 (some 0.1), send 0 0 none] (· ≤ 0.2)
  check (!dup.recovered && dup.parity == 0 && dup.rank == 0 && dup.attempts == 0)
    "repeating a parity row cannot increase rank or earn completion credit"
  let other := auditRecovery 2 2 0 0 [send 4 0 (some 0.1), send 3 1 (some 0.1),
    send 2 2 (some 0.1), send 1 2 (some 0.1), send 0 0 none] (· ≤ 0.2)
  check (other.recovered && other.attempts == 1 && other.rank == 0.75 && other.parity == 0 && other.copy == 0)
    "another systematic symbol can complete rank, duplicate parity cannot"
  let ok := auditRecovery 2 1 0 0 [send 0 0 (some 0.1)] (· ≤ 0.2)
  let prior := auditRecovery 2 1 0 1 [send 1 0 none,send 0 0 (some 0.1)] (· ≤ 0.2)
  check (ok.initial == 0.75 && prior.initial == 1 && prior.recovered)
    "average ordinal zero when selected, preserve it when earlier than selection"
  let delayedWire : WireAttempt := ⟨0,0,some 2,some 0,fun timely => retryMass 0.5 0.5
    (fun u => timely (macRetryBackoffK 0.5 u))⟩
  let late := auditRecovery 2 1 0 0 [send 1 0 (some 0.1),delayedWire] (· ≤ 1)
  check (late.initial == 3/8 && late.copy == 0.75 && !late.before && late.recovered)
    "a late arrival still earns deadline mass, and the later copy is not clipped"
  let wire : WireGroups := (∅ : WireGroups).insert (1,0) [send 1 0 (some 0.1)]
  let repaired ← IO.ofExcept (auditPhysical shortBuffer p 0 cap prices receipts lostPacket wire 0 default)
  check (deadlineCounts 1.0 1 (.lost .outage) false == ⟨0,1,0⟩ &&
    deadlineCounts 1.0 1 .unsent false == ⟨0,0,1⟩ &&
    deadlineCounts 1.0 1 (.lost .mac) true == ⟨0,0,0⟩ &&
    deadlineCounts 2.0 1 (.lost .mac) false == ⟨1,0,0⟩)
    "inclusive deadlines and recovery at the first possible observation"
  let tooLate := auditPhysical shortBuffer p 0 cap prices receipts lostPacket wire 0 default (fun _ => 10)
  check (tooLate matches .error _) "reject a repair observed before physical readiness"
  let noWire := auditPhysical shortBuffer p 0 cap prices receipts lostPacket ∅ 0 default
  check (noWire matches .error _) "reject recovery without a packet witness"
  check (repair 3 2 0 ([0].contains ·) == some .copy &&
    repair 3 2 0 ([1,2,3].contains ·) == some .decode &&
    repair 3 2 0 ([1,1,3].contains ·) == none &&
    repair 3 1 0 ([1,2,4].contains ·) == none) "duplicate and unallocated symbols add no rank"
  check (repaired.outage == cfg.capBlock && repaired.recoveredLoss == repaired.total &&
    repaired.lostOnWire == repaired.repairedOnWire && repaired.risk == cfg.capBlock.toFloat &&
    repaired.overlap == 0.75 * cfg.capBlock.toFloat)
    "recovery cancels an original packet outage"
  let deadline := physicalDelay cfg p 0 0 0.1
  let diagnose := failure cfg p 0 0 0.05 deadline true
  check (diagnose (.delivered 0.1 0.1) == none && diagnose (.delivered 0.1 0.2) == some .receiver &&
    diagnose (.delivered 0.2 0.2) == some .transit && diagnose .unsent == some .gate &&
    failure cfg p 0 0 0.2 deadline true (.lost .drop) == some .handover &&
    failure cfg p 0 0 0.2 deadline false .unsent == some .capture)
    "inclusive deadlines, userspace pause and late handover precedence"
  let tabs := physicalTable cfg p line receipts 0 2
  check (tabs[0]?.bind List.getLast? == some 0.5 && tabs[1]?.bind List.getLast? == some 1)
    "speaker-specific receipts and missing blocks"
  let topGrid := [kn.maxLat,kn.maxLat]
  let withMiss := evalBayesErmScoreList cfg pricing tabs 0 topGrid
  let noMiss := evalBayesErmScoreList cfg pricing (List.replicate 2 (onTimeTable kn.latGrid)) 0 topGrid
  check (close (withMiss-noMiss) (cfg.rate*1.5) &&
    close (lateBudget 0 withMiss noMiss) (cfg.rate*1.5) &&
    !close (lateBudget 0 withMiss 0) (cfg.rate*1.5))
    "three late speaker-blocks out of two source blocks, with the full command price deducted"
  check (close (intervalMovement cfg p [1,0.5] [0.75,0] 0 1) (cfg.rate/4) &&
    close (intervalMovement cfg p [1,0.5] [0.75,0.25] 0 1) 0) "common losses cancel"
  check (close (intervalMovement cfg p [1,0] [1,0.25] 0 1) (-cfg.rate/4) &&
    close (intervalMovement cfg p [1,0] [1,0.25] 1 0) (cfg.rate/4))
    "signed prior contributions reverse with the two decisions"
  let short := intervalCharge cfg p [1,0] [1,0.25] 0 1
  let long := intervalCharge cfg p [1,0] [1,0.25] 1 0
  check (close short (cfg.rate/4) && close long 0 &&
    close (intervalCharge cfg p [0,0] [1,0] 0 0) 0) "only adverse changes in relative prices count"
  let unassigned ← IO.ofExcept (auditWindows cfg p w line absent #[])
  check (unassigned.uncovered == 2) "unassigned scored blocks are visible"
  let uncoveredLate ← IO.ofExcept (auditWindows cfg p w line absent #[] prices)
  let uncoveredTimely ← IO.ofExcept (auditWindows cfg p w line receipts #[] prices)
  check (close (uncoveredLate.outsideFrames - uncoveredTimely.outsideFrames)
      (cfg.capBlock.toFloat / ((w.stop-w.warm)*2)))
    "a timely handover outside the scored commitments consumes no delivery allowance"
  let noDrain := auditWindows cfg p {w with drain := 0} line absent #[]
  check (noDrain matches .error _) "truncated future audit is rejected"
  let old : AlgState (Fin 3) 2 Float := { AlgState.init kn.latGrid with
    curRoundStats := [(0,lost)], roundHist := [[(0,delayed)]] }
  let rolled := { old with epochId := old.epochId+1, roundHist := [old.curRoundStats] }
  check ((decisionStats p old old 0).total == 3 && (decisionStats p old rolled 0).total == 1)
    "rollover uses trimmed feedback exactly once"
  IO.println "Trace, transport, controller, sampling and clock tests passed."

structure Options where
  runs : Nat := 12
  seconds : Nat := 60
  warm : Nat := 30
  history : Option Nat := none
  drain : Nat := 5
  seed : Nat := 42
  meshUs : Nat := 5000
  bands : Nat := 128
  -- The first omitted integral term is ≤ 1 / (25 * 12!) at the
  -- central cutoff after normalization, below the nine printed decimals.
  cdfPairs : Nat := 6
  staticRuns : Nat := 0
  staticTilt : Option Int := none
  netTilt : Int := 0
  -- Replay the former unit-spread price. Its coefficient of RTT²
  -- becomes four times as large when expressed per squared half RTT.
  -- This benchmark setting is independent of the supplied population.
  syncRisk : Float := 4 * splitVarianceCap (1 : Float)
  -- Preserve the historical split for the default numerical probes.
  jitterShare : Float := 1/4
  -- Default to the maximum relative capture/output clock slip.
  jumpRefill : Float := Float.exp (2 * maxClockLogRateK) - 1
  -- Historical regression window, shared by the evaluator and the controller.
  devWinHalf : Nat := 40
  traceLevels : Bool := false
  priceRequest : Option PriceRequest := none
  priceThrough : Option Nat := none
  windows : Bool := false
  limitsOnly : Bool := false
  profile : Option String := none
  weights : Option (EvalWeights Float) := none
  scoreAs : Option String := none
  scoreWeights : Option (EvalWeights Float) := none
  blockFrames : Option Nat := none
  leadUs : Option Nat := none
  transitUs : Option Nat := none

/-- A proof deadline measured from the earliest capture handover.
It never changes the hardware contract, sampled path or controller. -/
private def Options.transit (o : Options) (cfg : AlgConfig (Fin H) R Float) : Fin R → Float :=
  match o.transitUs with
  | some n => fun _ => n.toFloat / 1000000
  | none => cfg.speakerLead

/-- Keep the five prices explicit. Missing or unknown keys must fail before
any decisions are made. A zero weight deliberately disables a price. -/
private def readWeights (input : String) : Except String (EvalWeights Float) := do
  let obj ← (← Lean.Json.parse input).getObj?
  let names := ["sync","latency","tracking","roughness","missed"]
  unless obj.size == names.length && names.all obj.contains do
    throw s!"Expected exactly the five weights {String.intercalate ", " names}"
  let get (name : String) : Except String Float := do
    let some (.num n) := obj.get? name | throw s!"Expected a number for weight {name}"
    let x := n.toFloat
    unless x.isFinite && x ≥ 0 && (x != 0 || n.mantissa == 0) do
      throw s!"Weight {name} must be finite, nonnegative and representable"
    return x
  return ⟨← get "sync", ← get "latency", ← get "tracking", ← get "roughness",
    ← get "missed"⟩

def parseOptions (o : Options) : List String → Except String Options
  | [] => .ok o
  | "--limits-only" :: xs => parseOptions { o with windows := true, limitsOnly := true } xs
  | "--windows" :: xs => parseOptions { o with windows := true } xs
  | "--trace-levels" :: xs => parseOptions { o with traceLevels := true } xs
  | "--price-higher" :: epoch :: index :: xs => do
    let some a := epoch.toNat? | throw "Expected a timer epoch"
    let some j := index.toNat? | throw "Expected a deadline index"
    if a == 0 || j == 0 || o.priceRequest.isSome then throw "Choose one positive timer epoch and grid index"
    parseOptions { o with priceRequest := some (.higher a j) } xs
  | "--price-epochs" :: first :: last :: xs => do
    let some a := first.toNat? | throw "Expected a first sender epoch"
    let some b := last.toNat? | throw "Expected a last sender epoch"
    if a == 0 || b < a || o.priceRequest.isSome then throw "Choose one ordered positive epoch range"
    parseOptions { o with priceRequest := some (.epoch a), priceThrough := some b } xs
  | "--price-admission" :: block :: speaker :: xs => do
    if o.priceRequest.isSome then throw "Choose only one sender decision"
    let some b := block.toNat? | throw "Expected a capture block number"
    let some r := speaker.toNat? | throw "Expected a speaker index"
    parseOptions { o with priceRequest := some (.admission b r) } xs
  | "--sync-risk" :: num :: den :: xs =>
    match num.toNat?, den.toNat? with
    | some a, some b =>
      if b == 0 || !a.toFloat.isFinite || !b.toFloat.isFinite then
        .error "Expected a finite nonnegative numerator and finite positive denominator"
      else parseOptions {o with syncRisk := a.toFloat / b.toFloat} xs
    | _, _ => .error "Use --sync-risk NUM DEN with natural numbers"
  | "--jump-refill" :: num :: den :: xs =>
    match num.toNat?, den.toNat? with
    | some a, some b =>
      if b == 0 || !a.toFloat.isFinite || !b.toFloat.isFinite then
        .error "Expected a finite nonnegative numerator and finite positive denominator"
      else parseOptions {o with jumpRefill := a.toFloat / b.toFloat} xs
    | _, _ => .error "Use --jump-refill NUM DEN with natural numbers"
  | "--jitter-share" :: num :: den :: xs =>
    match num.toNat?, den.toNat? with
    | some a, some b =>
      if b == 0 || a > b || !b.toFloat.isFinite then
        .error "Expected 0 <= numerator <= denominator and a finite positive denominator"
      else parseOptions {o with jitterShare := a.toFloat / b.toFloat} xs
    | _, _ => .error "Use --jitter-share NUM DEN with natural numbers"
  | "--weights" :: json :: xs => do
    if o.profile.isSome || o.weights.isSome then throw "Select one of --weights or --profile once"
    parseOptions { o with weights := some (← readWeights json) } xs
  | "--profile" :: name :: xs =>
    if o.profile.isSome || o.weights.isSome then .error "Select one of --weights or --profile once"
    else parseOptions { o with profile := some name } xs
  | "--score-weights" :: json :: xs => do
    if o.scoreAs.isSome then throw "Choose one scoring objective"
    parseOptions { o with scoreAs := some "Comparison", scoreWeights := some (← readWeights json) } xs
  | "--score-as" :: name :: xs =>
    if o.scoreAs.isSome then .error "Choose one scoring objective"
    else parseOptions { o with scoreAs := some name } xs
  | k :: arg :: xs => do
    if k == "--static-tilt" || k == "--net-tilt" then
      let some z := arg.toInt? | throw s!"Expected an integer after {k}"
      unless (square (AlgScalar.ofInt z : Float)).isFinite do
        throw s!"Non-finite likelihood exponent for {k}"
      return ← parseOptions (if k == "--net-tilt" then { o with netTilt := z }
        else { o with staticTilt := some z }) xs
    let some n := arg.toNat? | throw s!"Expected a natural number after {k}"
    if (k == "--block-frames" || k == "--lead-us" || k == "--transit-us") && (n == 0 || !n.toFloat.isFinite) then
      throw s!"Expected a finite positive integer after {k}"
    let next ← match k with
      | "--price-epoch" | "--price-rise" =>
        if n == 0 || o.priceRequest.isSome then throw "Choose one positive sender epoch"
        pure { o with priceRequest := some (if k == "--price-rise" then .rise n else .epoch n) }
      | "--block-frames" => pure { o with blockFrames := some n }
      | "--lead-us" => pure { o with leadUs := some n }
      | "--transit-us" => pure { o with transitUs := some n, windows := true }
      | "--dev-win-half" => pure { o with devWinHalf := n }
      | "--seed" => pure { o with seed := n }
      | "--warm" => pure { o with warm := n }
      | "--history" => pure { o with history := some n }
      | "--seconds" => pure { o with seconds := n }
      | "--drain" => pure { o with drain := n }
      | "--runs" => pure { o with runs := n }
      | "--static-runs" => pure { o with staticRuns := n }
      | "--mesh-us" => pure { o with meshUs := n }
      | "--bands" => pure { o with bands := n }
      | "--cdf-pairs" => pure { o with cdfPairs := n }
      | _ => throw s!"Unknown argument {k}"
    parseOptions next xs
  | [k] => .error s!"Missing value for {k}"

/-- Inputs of this experiment, shared by all profiles. -/
private def exampleDeployment : EvalDep Float :=
  { rate := 48000, capBlock := 240, outBlock := 240, capBuffer := 100
    speakerLead := 0.015, lookahead := 2 }

private def exampleSpeedBound : Float := 1 / 1200

/-- The hardware contract is common to all rows, including when pricing
another row's realized playback. Keep prices fixed as hardware changes. -/
private def Options.deployment (o : Options) : EvalDep Float :=
  let block := o.blockFrames.getD exampleDeployment.capBlock
  let lead := (o.leadUs.map (fun n => n.toFloat / 1000000)).getD exampleDeployment.speakerLead
  { exampleDeployment with capBlock := block, outBlock := block, speakerLead := lead }

structure Profile where
  name : String
  weights : EvalWeights Float
  relativeTo : Option String := none

/-- The first four examples retain the prices of the five remaining terms.
In each other example the indicated disturbance costs as much as missing
one capture block each second. These prices do not enter the population law. -/
def profiles : List Profile :=
  let unit : EvalWeights Float := ⟨1,1,1,1,1⟩
  let hifi := { unit with sync := 5e7, latency := 10, tracking := 100 }
  let live := { hifi with sync := 1e7, latency := 2000 }
  let lip := { hifi with sync := 1e7, tracking := 5e4 }
  let frames := exampleDeployment.capBlock.toFloat
  let period := frames / exampleDeployment.rate
  let block := frames * live.missed
  let monitor := { live with latency := block / period, tracking := 0 }
  [⟨"Unit",unit,none⟩, ⟨"HiFi",hifi,none⟩, ⟨"Live",live,none⟩, ⟨"LipSync",lip,none⟩,
   -- One block of mean latency or RMS error relative to the application target.
   ⟨"Monitor",monitor,some "Live"⟩,
   ⟨"Video",{ lip with latency := 0, tracking := block / square period },some "LipSync"⟩,
   -- RMS speed derivative of one allowed excursion per block.
   ⟨"Smooth",{ live with roughness := block / square (exampleSpeedBound / period) },some "Live"⟩,
   -- Stage monitoring. One ms of mean delay costs a reference block per second.
   ⟨"Stage",{ monitor with latency := block / (1 / 1000) },some "Monitor"⟩]

/-- Each profile samples from the same seed, even when run alone. -/
def selectedProfiles (o : Options) : Except String (List Profile) :=
  match o.profile, o.weights with
  | some _, some _ => .error "Cannot combine --weights with --profile"
  | none, some w => .ok [⟨"Custom",w,none⟩]
  | none, none =>
    match o.scoreWeights with
    | some w => .ok (profiles ++ [⟨"Comparison",w,none⟩])
    | none => .ok profiles
  | some label, none =>
    match profiles.find? (fun x => x.name == label) with
    | some entry => .ok [entry]
    | none => .error s!"Unknown profile {label}. Choose from {String.intercalate ", " (profiles.map (·.name))}"

/-- Check the exchange rates by scoring a physical cost vector. A
second charge on the disabled objective must leave the price unchanged. -/
private def testProfilePrices : IO Unit := do
  let frames := exampleDeployment.capBlock.toFloat
  let input := r#"{"latency":0.25,"sync":8,"missed":7,"tracking":0,"roughness":2}"#
  let opts ← IO.ofExcept (parseOptions {} ["--weights",input])
  let [custom] ← IO.ofExcept (selectedProfiles opts) | throw (IO.userError "Expected one custom row")
  let w := custom.weights
  let price (sync delay : Float) := CostVec.weightedSum w {CostVec.zero with sync,latency := delay}
  unless price 1 0 == 8 && price 0 1 == 0.25 && price 1 0 != price 0 1 &&
      w.tracking == 0 && w.roughness == 2 && w.missed == 7 do
    throw (IO.userError "Custom prices must be independent of one another and of JSON order")
  let both ← IO.ofExcept (parseOptions {} ["--profile","Video","--score-weights",input])
  let [row] ← IO.ofExcept (selectedProfiles both) | throw (IO.userError "Expected one controller")
  let sweep ← IO.ofExcept (selectedProfiles {both with profile := none})
  unless row.name == "Video" && row.weights.latency == 0 &&
      both.scoreWeights.any (fun v => v.latency == w.latency) &&
      sweep.length == profiles.length+1 && sweep.getLast?.any (fun v => v.name == "Comparison") do
    throw (IO.userError "Repricing must preserve the controller and include its reference in a sweep")
  for args in [["--score-weights",input,"--score-as","Video"],["--score-as","Live","--score-weights",input],
      ["--profile","Video","--weights",input],["--weights",input,"--profile","Live"],
      ["--weights",input,"--weights",input],["--weights","{}"],
      ["--weights",input.replace "{" r#"{"discontinuities":1,"#],
      ["--score-weights",input.replace "{" r#"{"discontinuities":0,"#],
      ["--weights",input.replace "latency" "delay"],["--weights",input.replace "0.25" "-1"],
      ["--weights",input.replace "0.25" "null"]] do
    unless (parseOptions {} args).toOption.isNone do
      throw (IO.userError "Invalid or ambiguous objective accepted")
  let period := frames / exampleDeployment.rate
  let missing : CostVec Float := { CostVec.zero with missed := frames }
  let check (name : String) (costs : CostVec Float) : IO Unit := do
    let [entry] ← IO.ofExcept (selectedProfiles {profile := some name})
      | throw (IO.userError s!"Missing weight profile {name}")
    let w := entry.weights
    let expected := missing.weightedSum w
    unless expected > 0 && (costs.weightedSum w - expected).abs ≤ 1e-12 * expected &&
        ({costs with missed := frames}).weightedSum w > expected do
      throw (IO.userError s!"{name} must price its reference error like a missed block")
  check "Monitor" {CostVec.zero with latency := period, tracking := 1}
  check "Video" {CostVec.zero with tracking := square period, latency := 1}
  check "Smooth" {CostVec.zero with roughness := square (exampleSpeedBound / period)}
  check "Stage" {CostVec.zero with latency := 1 / 1000, tracking := 1}

private def summarizeSamples (xs : List Float) (base : Float) : String :=
  let n := xs.length.toFloat
  let mean := xs.sum / n
  let ss := (xs.map fun x => square (x - mean)).sum
  let se := if xs.length < 2 then "n/a" else fmtF (Float.sqrt (ss/(n*(n-1)))) 5
  s!"{fmtF (base + mean) 5} (SE {se})"

/-- Unnormalized importance estimator. Estimate variance across independent
worlds, never across the highly correlated samples within a run. -/
def summarizeShifted (ts : List Trial) (base : Float) (g : Trial → Float) : String :=
  summarizeSamples (ts.map fun t => t.weight * g t) base

/-- Split by whole paths. Fit a shared upward command per starting vector
using only the training half. The held paths play no role in the lookup.
The paired standard errors within a fold condition on its training data. -/
private def reportWaitingFit (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float)
    (ts : List Trial) : IO Unit := do
  if ts.length < 2 then return
  let a := ts.take (ts.length / 2)
  let b := ts.drop a.length
  for (train,test) in [(a,b),(b,a)] do
    let data := train.flatMap fun t => t.audit.examples.map fun e =>
      (e.start, {e.outcome with weight := t.weight * e.outcome.weight})
    let mut policy : List (List Float × List Float) := []
    for (x,_) in data do
      if policy.any (fun z => z.1 == x) then continue
      let rows := data.filterMap fun (s,d) => if s == x then some d else none
      let y := (List.finRange R).map (fitLater cfg p rows fun r => x.getD r.val 0)
      unless (x.zip y).all (fun (i,j) => i ≤ j) do
        throw (IO.userError "Fitted command decreased a deadline")
      policy := (x,y) :: policy
    let known := fun e : WaitingCase => policy.lookup e.start
    let gain := fun e : WaitingCase =>
      let cost := evalBayesErmScoreList cfg p e.outcome.rows e.outcome.target
      cost e.start - cost ((known e).getD e.start)
    let total := fun (f : WaitingCase → Float) (t : Trial) =>
      (t.audit.examples.map fun e => e.outcome.weight * f e).sum
    let learned := (train.map fun t => t.weight * total gain t).sum / train.length.toFloat
    let top := (train.map fun t => t.weight * t.audit.waiting.joint).sum / train.length.toFloat
    unless learned.isFinite && -1e-7 ≤ learned && learned ≤ top + 1e-7 do
      throw (IO.userError "Shared command lost on its own training sample or exceeded hindsight")
    for t in test do
      for e in t.audit.examples do
        unless gain e ≤ e.joint + 1e-7 * (1+e.joint.abs) do
          throw (IO.userError "Held command beat the upward minimum")
    let avg := fun f => summarizeShifted test 0 (total f)
    IO.println (s!"  joint transfer, cells {policy.length} train gain {fmtF learned 5} " ++
      s!"held gain {avg gain} regret {avg (fun e => e.joint - gain e)} " ++
      s!"unseen gain {avg (fun e => if (known e).isSome then 0 else e.joint)} " ++
      s!"matched {avg (fun e => if (known e).isSome then R.toFloat else 0)} " ++
      s!"coverage {avg (fun _ => R.toFloat)}")

/-- Use the same paired draws as the parity and service charges. Only the timing
balance and the playback gap carry independent propagation uncertainty.
Individual signs can differ from the sign of a population difference. -/
private def reportPrefixGap (trials : List Trial) (w : EvalWeights Float)
    (playback : Trial → Float) (staticMean expectedGap : Float)
    (se : (Trial → Float) → String) : IO Unit := do
  let part (t : Trial) := prefixGap w t.result.costs t.arrival t.staticEnvelope
  let played (t : Trial) := playback t - t.arrival.floorFromZero
  let missed (t : Trial) := (part t).missed
  let timing (t : Trial) := (part t).timing
  for t in trials do
    let scale := 1 + (playback t).abs + t.arrival.floorFromZero + (missed t).abs + (timing t).abs
    unless (played t).isFinite && (missed t + timing t - played t).abs ≤ 1e-8 * scale do
      throw (IO.userError "The two playback balances must sum to playback less the joint floor")
  let avg (f : Trial → Float) := (trials.map fun t => t.weight * f t).sum / trials.length.toFloat
  let mean := summarizeShifted trials 0
  let shift := w.sync * staticMean
  let gap := shift + avg timing + avg missed
  unless gap.isFinite && (gap - expectedGap).abs ≤ 1e-8 * (1 + shift.abs + (avg timing).abs +
      (avg missed).abs + expectedGap.abs) do
    throw (IO.userError "The propagation correction must enter the playback gap once")
  IO.println (s!"  joint floor allocation/s compulsory misses {mean (fun t => (part t).compulsory)} " ++
    s!"remaining {mean (fun t => t.arrival.floorFromZero - (part t).compulsory)}")
  IO.println (s!"  playback minus floor/s {fmtF gap 5} (SE {se played}) " ++
    s!"misses above allocation {mean missed} " ++
    s!"signed timing balance {fmtF (shift + avg timing) 5} (SE {se timing})")

/-- Report additive contributions to *joint* ratios. Changing weights can
change the entire controller trajectory, so the displayed half-space
describes only rescoring these traces. No oracle is run here. -/
private def reportPrefix (kind : String) (weights : EvalWeights Float) (observed charged : CostVec Float)
    (floor silence : Float) : IO Unit := do
  let ratio (x y : Float) := if y > 0 then fmtF (x/y) 9 else "undefined"
  let u := charged.weightedSum weights
  let sim := observed.weightedSum weights
  let components (v : CostVec Float) :=
    [v.sync, v.latency, v.tracking, v.roughness, v.missed]
  let names := ["sync", "latency", "tracking", "roughness", "missed"]
  let prices := [weights.sync, weights.latency, weights.tracking, weights.roughness,
    weights.missed]
  IO.println (s!"  joint prefix estimates, blind/floor {ratio sim floor} " ++
    s!"charge/blind {ratio u sim} charge/floor {ratio u floor} " ++
    s!"twice charge/silence {ratio (2*u) silence}, blind/oracle unavailable")
  IO.println "  weighted contributions to joint ratios, charge/floor, blind/floor, 2*charge/silence"
  for name in names, w in prices, a in components charged, b in components observed do
    IO.println s!"    {name} {ratio (w*a) floor} {ratio (w*b) floor} {ratio (2*w*a) silence}"
  if weights.missed > 0 then
    let room := silence / weights.missed / 2 - charged.missed
    let rest := charged.weightedSum {weights with missed := 0}
    unless (2*u < silence) == (rest < room * weights.missed) ||
        (2*u - silence).abs ≤ 1e-8 * (1 + silence) do
      throw (IO.userError "Inconsistent prefix weight region")
    if room > 0 || charged.sync < 0 || rest < 0 then
      IO.println (s!"  fixed-trace region for twice the {kind} charge below silence, " ++
        s!"{fmtF charged.sync 12}*sync + {fmtF charged.latency 9}*latency + " ++
        s!"{fmtF charged.tracking 12}*tracking + {fmtF charged.roughness 9}*roughness " ++
        s!"< {fmtF room 7}*missed")
    else
      IO.println "  no nonnegative weights pass the fixed-trace twice-charge test"
  else
    IO.println "  zero missed weight makes the strict silence test impossible"

private def settleTrial (cfg : AlgConfig (Fin H) R Float) (params : DerivedParams Float)
    (world : Sample H R) (w : Window) (o : Options) (i : Nat) (takeProposal : Bool) :
    IO (Trial × Array FloatArray) := do
  let drain := frameDrain cfg params
  let extended := {w with drain := max w.drain drain}
  -- The window audit checks identities for the original minimizer.
  -- The intervention is scored on the resulting playback only.
  let account := o.scoreAs.isSome && !takeProposal
  let (trial,outputs) ← IO.ofExcept (simulateCell cfg params world w (o.transit cfg) o.cdfPairs
    (o.traceLevels && !takeProposal)
    (o.windows && !takeProposal) account o.priceRequest takeProposal)
  if trial.result.pendingFrames == 0 || drain ≤ w.drain then return (trial,outputs)
  -- Replay just the unresolved draws on the same sampled world. Preserve
  -- the original output window, requests, receipts and decision audit.
  let (extra,replayed) ← IO.ofExcept (simulateCell cfg params world extended (o.transit cfg) o.cdfPairs
    false false account
    o.priceRequest takeProposal (o.windows && !takeProposal))
  for r in List.finRange R do
    unless samePlayback outputs[r.val]! replayed[r.val]! (world.outs[r].line.before (w.stop+w.drain)) do
      throw (IO.userError s!"Frame replay changed playback at seed {o.seed+i}, speaker {r.val}")
  let old := trial.result
  let new := extra.result
  unless old.costs.sync ≤ new.costs.sync && old.costs.latency ≤ new.costs.latency &&
      old.costs.tracking ≤ new.costs.tracking do
    throw (IO.userError s!"Frame cost decreased during replay at seed {o.seed+i}")
  let costs := replayedCosts old.costs new.costs
  let accounts := trial.accounts.zipWith SpeakerAccount.replay extra.accounts
  let gaps := trial.gaps.zipWith OutputGaps.replay extra.gaps
  let result := {old with
    costs, staticSync := new.staticSync, residualSync := new.residualSync, coverage := new.coverage,
    pairSeconds := new.pairSeconds, maxSeparation := new.maxSeparation,
    readout := new.readout, sharedSpread := new.sharedSpread
    refinedSpread := new.refinedSpread, jointReading := new.jointReading, adjustedError := new.adjustedError
    requestReading := new.requestReading, requestParts := new.requestParts
    matched := new.matched, errorSq := new.errorSq, estimateSpreadSq := new.estimateSpreadSq,
    pairParts := new.pairParts, sharedClock := new.sharedClock, guardedClock := new.guardedClock}
  let addedFrameCost := costs.weightedSum params.weights - old.costs.weightedSum params.weights
  return ({trial with
    result, addedFrameCost, accounts, gaps, visit := extra.visit,
    probeMoment := extra.probeMoment, receiverMoment := extra.receiverMoment,
    excessMoment := extra.excessMoment, senderMoment := extra.senderMoment, atCeiling := extra.atCeiling},replayed)

private def pairedTrial (cfg : AlgConfig (Fin H) R Float) (params : DerivedParams Float)
    (world : Sample H R) (w : Window) (o : Options) (i : Nat)
    (diagnose : Option (EvalWeights Float)) : IO Trial := do
  let extended := {w with drain := max w.drain (frameDrain cfg params)}
  let (trial,outputs) ← settleTrial cfg params world w o i false
  let timing ← match diagnose with
    | none => pure []
    | some prices => IO.ofExcept (priceCoverage cfg world params.lookahead extended prices)
  let trial := {trial with fullTiming := timing}
  let some visit := trial.visit | return trial
  if !visit.decision.changed then return trial
  let (alt,replayed) ← settleTrial cfg params world w o i true
  unless alt.visit == trial.visit && alt.silenceRate == trial.silenceRate &&
      alt.gapRates.callback == trial.gapRates.callback &&
      (alt.result.costs.weightedSum params.weights).isFinite do
    throw (IO.userError s!"Invalid paired sender decision at seed {o.seed+i}")
  for r in List.finRange R do
    unless samePlayback outputs[r.val]! replayed[r.val]! (world.outs[r].line.before visit.atT) do
      throw (IO.userError s!"Different playback before decision at seed {o.seed+i}, speaker {r.val}")
  unless alt.gaps.map (·.slots) == trial.gaps.map (·.slots) do
    throw (IO.userError s!"The alternate decision changed the device slots at seed {o.seed+i}")
  return {trial with
    continuation := some alt.result, continuationGaps := alt.gaps,
    extraCommandSeconds := alt.commandSeconds - trial.commandSeconds}

/-- All replays branch separately from the same world. Verify that
selecting a different event to log leaves the issued trajectory alone. -/
@[noinline] def runTrial (cfg : AlgConfig (Fin H) R Float) (params : DerivedParams Float)
    (w : Window) (o : Options) (i : Nat) (diagnose : Option (EvalWeights Float)) : IO Trial := do
  let extended := {w with drain := max w.drain (frameDrain cfg params)}
  let world := sampleWorld cfg extended (o.history.getD o.warm).toFloat ⟨(o.seed+i).toUInt64⟩
    (o.meshUs.toFloat/1000000) o.bands (AlgScalar.ofInt o.netTilt)
  let t ← pairedTrial cfg params world w o i diagnose
  let some last := o.priceThrough | return t
  let some (.epoch first) := o.priceRequest | throw (IO.userError "Expected an epoch range")
  let mut later := []
  for j in [first+1:last+1] do
    let alt := {o with
      priceRequest := some (.epoch j), traceLevels := false, windows := false, scoreAs := none}
    let u ← pairedTrial cfg params world w alt i none
    let x := t.result.costs
    let y := u.result.costs
    unless x.sync == y.sync && x.latency == y.latency && x.tracking == y.tracking &&
        x.roughness == y.roughness && x.missed == y.missed && t.result.pending == u.result.pending do
      throw (IO.userError s!"Issued cost changed before replay at seed {o.seed+i}, epoch {j}")
    later := u.continuation :: later
  return {t with laterReplays := later.reverse}

private structure RunningMoment where
  avg : Float := 0
  ss : Float := 0

private def RunningMoment.push (m : RunningMoment) (n x : Float) : RunningMoment :=
  let delta := x - m.avg
  let avg := m.avg + delta / n
  ⟨avg, m.ss + delta * (x-avg)⟩

private def RunningMoment.se (m : RunningMoment) (n : Float) : Float :=
  Float.sqrt (m.ss / (n*(n-1)))

/-- For known positive quantities, distinguish a small value from underflow. -/
private def fmtTail (x : Float) (digits : Nat) : String :=
  if x == 0 then "underflow"
  else if x * (10 ^ digits : Nat).toFloat < 1 then
    s!"10^({fmtF (Float.log x / Float.log 10) digits})"
  else fmtF x digits

private def reportPropagation (cfg : AlgConfig (Fin H) R Float) (o : Options)
    (label : String) (ceiling cap elapsed u room : Float) (weights : EvalWeights Float) :
    IO RunningMoment := do
  let price := weights.sync
  let mark := centralMarkMass (Float.acos (-1)) o.cdfPairs
  let unitCost := outagePrice cfg.rate u weights.missed weights.latency
  unless u < 1 && 0 ≤ mark && mark ≤ 1 && unitCost.isFinite && 0 ≤ unitCost do
    throw (IO.userError "Invalid outage floor inputs")
  let mut outage : RunningMoment := {}
  let mut beacon : RunningMoment := {}
  let mut beaconSq : RunningMoment := {}
  let mut inverse : RunningMoment := {}
  let mut risk : RunningMoment := {}
  let lateDelay := lateTrackingDelay cfg.rate u weights
  let mut latePath : RunningMoment := {}
  let mut forward : RunningMoment := {}
  let mut clipped : RunningMoment := {}
  let mut nic : RunningMoment := {}
  let mut nicSq : RunningMoment := {}
  let remote := (List.finRange R).filter fun r => cfg.host r != cfg.sender
  let mut sampled : RunningMoment := {}
  let mut integrated : RunningMoment := {}
  let mut difference : RunningMoment := {}
  let mut mass := 0.0
  let mut sqMass := 0.0
  -- Keep the two sample means independent when they are added below.
  let start := if o.limitsOnly then o.seed else o.seed + o.runs
  let tilt := o.staticTilt.getD o.netTilt
  for i in [:o.staticRuns] do
    let seed : Rng := ⟨(start+i).toUInt64⟩
    let (global,weight) := networkDraw seed (AlgScalar.ofInt tilt)
    let draw := propagationDraw cfg seed global ceiling elapsed
    let x := weight * (frameCosts (draw.toArray.map fun d => some d.offset) 0 0 1).1
    let y := weight * propagationCharge cfg draw
    let n := (i+1).toFloat
    if !remote.isEmpty then
      -- Average within each population draw so repeated hosts and the
      -- common sender never count as independent samples in the SE.
      let m := remote.foldl (fun t r => t + draw[r].nic) 0
      let v := remote.foldl (fun t r => t + square draw[r].nic) 0
      let prob := remote.foldl (fun t r =>
        t + outageProbability cfg.rate u mark draw[r].score) 0 / R.toFloat
      unless prob.isFinite && 0 ≤ prob && prob ≤ 1 && (weight * prob).isFinite do
        throw (IO.userError s!"Invalid outage contribution at static draw {start+i}")
      outage := outage.push n (weight * prob)
      let peak := remote.foldl (fun t r => t + draw[r].beacon) 0
      let peakSq := remote.foldl (fun t r => t + square draw[r].beacon) 0
      beacon := beacon.push n (weight * peak / remote.length.toFloat)
      beaconSq := beaconSq.push n (weight * peakSq / remote.length.toFloat)
      let inv := remote.foldl (fun t r => t + draw[r].inverseSq) 0
      let failures := (remote.filter fun r => draw[r].driftRisk).length
      inverse := inverse.push n (weight * inv / remote.length.toFloat)
      risk := risk.push n (weight * failures.toFloat / remote.length.toFloat)
      -- The competing policy need not use our admission gate.
      let total := remote.foldl (fun t r => t + draw[r].forward) 0
      let paid := remote.foldl (fun t r => t + min room draw[r].forward) 0
      let long := (remote.filter fun r => lateDelay ≤ draw[r].forward).length
      forward := forward.push n (weight * total / remote.length.toFloat)
      clipped := clipped.push n (weight * paid / remote.length.toFloat)
      latePath := latePath.push n (weight * long.toFloat / remote.length.toFloat)
      nic := nic.push n (weight * m / remote.length.toFloat)
      nicSq := nicSq.push n (weight * v / remote.length.toFloat)
    sampled := sampled.push n x
    integrated := integrated.push n y
    difference := difference.push n (y-x)
    mass := mass + weight
    sqMass := sqMass + weight*weight
  unless sqMass > 0 && [sampled,integrated,difference,nic,nicSq,inverse,risk,beacon,beaconSq,
      forward,clipped,latePath].all (fun m => m.avg.isFinite && m.ss.isFinite) do
    throw (IO.userError "Invalid propagation samples or likelihood weights")
  let n := o.staticRuns.toFloat
  let showMillionths (m : RunningMoment) :=
    let se := if o.staticRuns < 2 then "n/a" else fmtF (1e6 * m.se n) 6
    s!"{fmtF (1e6*m.avg) 6} (SE {se})"
  IO.println (s!"{label} prior propagation only, runs={o.staticRuns} seed={start} netTilt={tilt} " ++
    s!"meanWeight={fmtF (mass/n) 6} effective={fmtF (mass*mass/sqMass)} " ++
    s!"all pairs ms² {showMillionths sampled} weighted cap minus estimate/s {fmtF (price*(cap-sampled.avg)) 6}")
  IO.println (s!"  split charge ms² {showMillionths integrated} paired difference ms² {showMillionths difference} " ++
    s!"weighted cap minus split charge/s {fmtF (price*(cap-integrated.avg)) 6}")
  if !remote.isEmpty then
    let cost := unitCost * outage.avg
    IO.println s!"  ungated forward mean µs {showMillionths forward}"
    if 0 < room then
      IO.println s!"  forward mean clipped at {fmtF (1000*room) 6} ms, µs {showMillionths clipped}"
    if 0 < lateDelay then
      IO.println s!"  forward delays reaching tracking threshold per million {showMillionths latePath}"
    let pos := weights.latency > 0 && weights.missed > 0
    let se := if o.staticRuns < 2 then "n/a" else
      if outage.ss == 0 || !pos then "0" else fmtTail (unitCost * outage.se n) 12
    IO.println (s!"{label} outage floor estimate, span {fmtF ((outageSpan : Float)*1000) 8} ms, " ++
      s!"{outageSlots u} slots, mark mass ≥ {fmtF mark 10}, speaker average " ++
      s!"{if pos then fmtTail cost 12 else "0"} /s (SE {se}), overlaps the receiver floor")
    IO.println (s!"  gated NIC half round trip per remote, mean µs {showMillionths nic} " ++
      s!"second moment ms² {showMillionths nicSq}")
    IO.println (s!"  gated beacon peak per forward link, mean µs {showMillionths beacon} " ++
      s!"second moment ms² {showMillionths beaconSq}")
    let invSe := if o.staticRuns < 2 then "n/a" else fmtF (inverse.se n / 1e6) 7
    IO.println (s!"  inverse RTT² ms⁻² {fmtF (inverse.avg / 1e6) 7} (SE {invSe}) " ++
      s!"drift envelope exceeds RTT per million {showMillionths risk}")
  return integrated

/-- Allocate the device lead between host work and callback jitter.
With tolerance t = slow * lead - a and block gap g, the uncapped
charges are J ∝ (3g + t)/t⁴ and W ∝ 1/a up to a = g. Their sum is
convex there. Compare a J (12g + 3t) with W t (3g + t) to locate the
minimum. Any interior allocation is a valid witness for the bound. -/
private def pauseSplit (rate lead : Float) (block : Nat) : Float := Id.run do
  let slow := Float.exp (-(maxClockLogRateK : Float))
  let budget := slow * lead
  let gap := slow * (block.toFloat / rate)
  let mut lo := 0.0
  let mut hi := min gap budget
  let mut best := min gap (budget / 2)
  let mut cost := firstLateLimit rate lead block best
  while lo < hi do
    let a := lo + (hi-lo)/2
    if !(lo < a && a < hi) then break
    let t := budget - a
    let (j,w) := firstLateRates rate lead block a
    if j+w < cost then
      best := a
      cost := j+w
    if a*j*(12*gap+3*t) < w*t*(3*gap+t) then lo := a else hi := a
  return best

/-- Minimize exp(rhs − v·a) + v·a²/2 for this one sample.
The derivative changes sign where log a + v·a = rhs. Stop when no
Float separates the endpoints. Any returned tilt gives a real bound. -/
private def callbackTilt (t : Float) : Float := Id.run do
  let v : Float := callbackVariance
  let rhs := callbackLogRatio t + v / 2
  if v == 0 then return 0
  let mut lo := 0.0
  let mut hi := max 1 (min (rhs / v) (Float.exp rhs))
  if !hi.isFinite then return 0
  while lo < hi do
    let mid := lo + (hi - lo) / 2
    if mid == lo || mid == hi then break
    if Float.log mid + v * mid < rhs then lo := mid else hi := mid
  return hi

private def captureOffer (rate latency : Float) (block la : Nat) (limit deficit : Float) :
    IO (Float × Float × Float) := do
  let mut prices := FloatArray.empty
  for j in [:block] do
    prices := prices.push (capturePrice rate latency block la j)
  IO.ofExcept (rankedCharge prices limit deficit)

private def fmtCharge (x : Float) (digits : Nat) : String :=
  if x == 0 then "0" else fmtTail x digits

/-- Search only over allocations of the known hardware lead in the
lower bound. No simulated arrival or receiver action enters this search. -/
private def reportLead (cfg : AlgConfig (Fin H) R Float) (u : Float) (la : Nat) (label : String)
    (c : EvalWeights Float) (z pi : Float) (pairs : Nat) : IO Float := do
  let rate := cfg.rate
  let slow := Float.exp (-(maxClockLogRateK : Float))
  let mut total := 0.0
  for r in List.finRange R do
    let block := cfg.outBlock r
    let lead := cfg.speakerLead r
    let remote := cfg.host r != cfg.sender
    let mut best := (0.0,0.0,0.0)
    for i in [:pairs+1] do
      let e := lead * i.toFloat / (pairs+1).toFloat
      let pause := pauseSplit rate (lead-e) block
      if !(0 ≤ e && e < lead && 0 < pause && pause < slow * (lead-e)) then continue
      let value := leadRate rate u c cfg.capBlock la block z lead e pause pi pairs remote
      unless value.isFinite && 0 ≤ value && value ≤ playbackRateCap c.missed rate do
        throw (IO.userError s!"Invalid device lead bound for {label} speaker {r.val}")
      if best.2.2 == 0 || best.1 < value then best := (value,e,pause)
    let (value,e,pause) := best
    unless 0 < pause do throw (IO.userError "Device lead too small to price at Float precision")
    let credit := leadCredit rate u c z e
    let debit := leadDebit rate u c cfg.capBlock block z lead e pause
    let late := firstLateLimit rate (lead-e) block pause
    unless credit.isFinite && 0 ≤ credit && credit ≤ slow * e && debit.isFinite && 0 ≤ debit do
      throw (IO.userError "Invalid allowance for late callback requests")
    total := total + value
    IO.println (s!"{label} Bellman device lead r{r.val} reserve ms {fmtF (1000*e) 9} " ++
      s!"credit ms {fmtF (1000*credit) 9} pause ms {fmtF (1000*pause) 9} " ++
      s!"exposed frames {fmtF (leadExposure cfg.capBlock block) 6} " ++
      s!"late blocks/s {fmtF late 9} debit/s {fmtCharge debit 9} floor/s {fmtCharge value 12}")
  return total / R.toFloat

/-- Return both the arrival floor and the propagation cap used to
compare its clipped mean with independent samples of the same law. -/
private def reportCapture (cfg : AlgConfig (Fin H) R Float) (u : Float) (la : Nat) (label : String)
    (c : EvalWeights Float) (pairs : Nat) : IO (Float × Float) := do
  if R == 0 then return (0,0)
  let rate := cfg.rate
  let block := cfg.capBlock
  let slow := Float.exp (-maxClockLogRateK) * rate
  let short := Float.exp (-maxClockLogRateK) / rate
  let blocks := slow / block.toFloat
  let limit := captureCap u c
  let deficit := captureDeficit rate u / blocks
  let (z,gross,debit) ← captureOffer rate c.latency block la limit deficit
  let lower := captureRate rate u c block la z
  unless lower.isFinite && 0 ≤ lower && lower ≤ playbackRateCap c.missed rate &&
      gross == captureBlockPrice rate c.latency block la z do
    throw (IO.userError "Invalid capture lower bound")
  IO.println (s!"{label} Bellman capture lower bound (Float) {fmtCharge lower 12} /s, " ++
    s!"gross {fmtCharge (blocks*gross) 12} /s, omission debit {fmtCharge (blocks*debit) 12} /s, " ++
    s!"cap {fmtCharge z 14} per crossing, overlaps other floors")
  let pi := Float.acos (-1)
  let transit := speakerMean fun r =>
    transitRate rate u c block la z pi pairs (cfg.host r != cfg.sender)
  let room := transitRoom rate u c z true
  unless room.isFinite do throw (IO.userError "Transit allowance overflows Float at these weights")
  let mean := forwardMeanLower pi room pairs
  let smaller := propagationMeanLower pi room pairs
  unless room.isFinite && 0 ≤ room && smaller ≤ mean && mean ≤ room && transit.isFinite && 0 ≤ transit &&
      transit ≤ playbackRateCap c.missed rate do
    throw (IO.userError "Invalid capture and transit lower bound")
  IO.println (s!"{label} Bellman capture and transit lower bound (Float) {fmtCharge transit 12} /s, " ++
    s!"remote clipped mean lower ms {fmtCharge (1000*mean) 9}, " ++
    s!"smaller direction ms {fmtCharge (1000*smaller) 9}, " ++
    s!"increment {fmtCharge (max 0 (transit-lower)) 12} /s, overlaps other floors")
  let device ← reportLead cfg u la label c z pi pairs
  IO.println (s!"{label} Bellman capture, transit and device lead lower bound (Float) " ++
    s!"{fmtCharge device 12} /s, increment {fmtCharge (max 0 (device-transit)) 12} /s, overlaps other floors")
  let d := lateTrackingDelay rate u c
  unless d.isFinite do throw (IO.userError "Tracking allowance overflows Float at these weights")
  let mass := if d > 0 then longRttMass pi (d+d) pairs / 2 else 0
  let fraction := trackingMass rate u c pi pairs
  let first := trackingLayer rate u c pairs 0
  let late := speakerMean fun r => lateTrackingRate rate u c pi pairs (cfg.host r != cfg.sender)
  unless d.isFinite && 0 ≤ first && first ≤ d && trackingLayer rate u c pairs pairs == d &&
      mass.isFinite && 0 ≤ mass && fraction.isFinite && mass ≤ fraction + 1e-12 && fraction ≤ 1 &&
      late.isFinite && 0 ≤ late && late ≤ playbackRateCap c.missed rate do
    throw (IO.userError "Invalid long-link tracking floor")
  IO.println (s!"{label} Bellman late tracking lower bound (Float) {fmtCharge late 12} /s, " ++
    s!"forward threshold ms {fmtCharge (1000*d) 9}, mass lower {fmtCharge mass 12}, " ++
    s!"cap {fmtCharge limit 12} per crossing, overlaps other floors")
  IO.println (s!"{label} Bellman tracking price layers {pairs+1}, " ++
    s!"first threshold ms {fmtCharge (1000*first) 9}, full threshold ms {fmtCharge (1000*d) 9}, " ++
    s!"cap fraction lower {fmtCharge fraction 12}, full threshold alone {fmtCharge mass 12}")
  let captureOnly := lower
  let lower := max (max (max lower transit) device) late
  if c.tracking == 0 || c.latency == 0 || limit == 0 then return (lower,room)
  -- Balance the fourth-moment penalty and the price of omissions.
  -- The tangent trades one unit of capture price for tracking relief.
  let share := captureDeficit rate u / slow
  let w := balancedTargetScale rate u
  unless 0 < w && w.isFinite && (targetMean : Float).isFinite do
    IO.println s!"{label} target comparison outside Float range"
    return (lower,room)
  let mean := targetMean - targetDiscount w - targetCut w * share
  let wait := captureOnly / (slow * short * c.latency)
  let slope := min c.latency (limit / (short * targetCut w))
  let v := min (max 0 (mean - wait)) (slope / (2 * c.tracking))
  let residual := c.latency - trackingSlope c.tracking v
  let reserve := trackingCredit rate c.tracking v * targetCut w
  unless 0 ≤ residual && reserve ≤ limit && v.isFinite do
    IO.println s!"{label} target comparison unavailable at Float precision"
    return (lower,room)
  let (cut,_,_) ← captureOffer rate residual block la (limit - reserve) deficit
  let joint := captureTargetRate rate u c block la cut v w
  unless 0 ≤ joint && joint.isFinite && joint ≤ playbackRateCap c.missed rate &&
      cut + reserve ≤ limit do
    throw (IO.userError "Invalid joint target lower bound")
  IO.println (s!"{label} Bellman capture and tracking lower bound (Float) {fmtCharge joint 12} /s, " ++
    s!"mean target {fmtF (1e3 * targetMean) 6} ms, tangent {fmtF (1e3*v) 6} ms, " ++
    s!"quartic scale {fmtF (1e3*w) 6} ms, residual latency weight {fmtF residual 8}, " ++
    s!"cap {fmtCharge (cut+reserve) 14} per crossing, overlaps other floors")
  return (max lower joint,room)

private def reportReceiver (cfg : AlgConfig (Fin H) R Float) (label : String)
    (c : EvalWeights Float) : IO Float := do
  if R == 0 then return 0
  let mut total := 0.0
  for r in List.finRange R do
    let lower := receiverRate cfg.rate (cfg.speakerLead r) (cfg.outBlock r) callbackTilt
    unless 0 ≤ lower && lower.isFinite && lower ≤ cfg.rate do
      throw (IO.userError s!"Invalid receiver lower bound on speaker {r.val}")
    let lead := cfg.speakerLead r
    let block := cfg.outBlock r
    let slow := Float.exp (-(maxClockLogRateK : Float))
    let pause := pauseSplit cfg.rate lead block
    let (jitter,busy) := firstLateRates cfg.rate lead block pause
    let physical := cfg.rate * Float.exp maxClockLogRateK / block.toFloat
    let rate := firstLateLimit cfg.rate lead block pause
    let slots := lateSlotLimit cfg.rate lead block pause
    let lost := lostCreditLimit c.missed cfg.rate lead block pause
    let whole := block.toFloat * rate
    unless rate == min physical (jitter + busy) do
      throw (IO.userError s!"Invalid callback service price on speaker {r.val}")
    unless slots.isFinite && rate ≤ slots && slots ≤ whole + 1e-9*(1+whole) &&
        lost.isFinite && lost == c.missed * slots do
      throw (IO.userError s!"Invalid issued credit loss on speaker {r.val}")
    IO.println (s!"{label} issued credit loss r{r.val} slots /s {fmtF slots 9} " ++
      s!"weighted /s {fmtF lost 9}, whole block /s {fmtF whole 9}, " ++
      "long-run upper bound for late requests only")
    unless jitter.isFinite && busy.isFinite && 0 ≤ jitter && 0 ≤ busy &&
        0 < pause && pause < slow*lead do
      throw (IO.userError s!"Invalid first-output delay bound on speaker {r.val}")
    IO.println (s!"{label} late first command r{r.val} pause allowance ms {fmtF (1000*pause) 9} " ++
      s!"FIFO /s {fmtF jitter 9} host /s {fmtF busy 9} limit /s {fmtF rate 9} " ++
      s!"all blocks /s {fmtF physical 9}")
    total := total + lower
  let avg := total / R.toFloat
  let cost := if c.missed == 0 then "0" else fmtTail (c.missed * avg) 12
  IO.println (s!"{label} Bellman receiver lower bound (Float), log variance {fmtF callbackVariance 8}, " ++
    s!"{fmtTail avg 12} forced misses/s per speaker, weighted {cost} /s")
  return c.missed * avg

private def serviceLimits (cfg : AlgConfig (Fin H) R Float) (c : EvalWeights Float) :
    Float × Float :=
  let rate := cfg.rate
  let pause (r : Fin R) := pauseSplit rate (cfg.speakerLead r) (cfg.outBlock r)
  let erased := speakerMean fun r =>
    lostCreditLimit 1 rate (cfg.speakerLead r) (cfg.outBlock r) (pause r)
  (erased, c.missed * erased)

/-- Sum the remaining charges directly. Subtracting the old sync cap
from a total can lose all the smaller terms at large sync weights. -/
private def probeFixed (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float)
    (c : EvalWeights Float) (pairs : Nat) : Float :=
  let (_, latency, tracking) := timingCharges cfg p c (Float.acos (-1)) pairs
  let tail := overflowTail cfg.rate c (square (guardSeconds p))
  tail + latency + tracking + c.roughness * smoothRoughRate cfg p

private def probeOther (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float)
    (c : EvalWeights Float) (pairs : Nat) : Float :=
  let (erased, closure) := serviceLimits cfg c
  let skip := restartSkipRate cfg.rate p.knobs.speedBound c.missed
  let extra := forecastExtra cfg.rate p.knobs.speedBound c
  skip + probeFixed cfg p c pairs + extra * erased + closure

private def reportAdmission (label : String) (cfg : AlgConfig (Fin H) R Float)
    (p : DerivedParams Float) (c : EvalWeights Float) (pairs : Nat) : IO Unit := do
  let rate := cfg.rate
  let radius := p.syncBudget
  let linear := c.latency * radius
  let quadratic := admissionPrice R p.knobs.syncRisk c * square radius
  unless radius.isFinite && 0 < radius && radius ≤ p.knobs.maxLat &&
      linear.isFinite && quadratic.isFinite do
    throw (IO.userError "Invalid synchronization admission price")
  IO.println (s!"{label} Bellman admission radius ms {fmtF (1000*radius) 9}, " ++
    s!"latency exposure /s {fmtF linear 9}, clock risk /s {fmtF quadratic 9}, " ++
    s!"joint budget /s {fmtF (c.missed*rate) 9}")
  let lo := -(admissionSwitchUpper R true rate p.knobs.syncRisk radius radius c)
  let hi := admissionSwitchUpper R false rate p.knobs.syncRisk radius radius c
  let center := admissionMargin R rate p.knobs.syncRisk radius radius c
  unless lo.isFinite && hi.isFinite && center.isFinite do
    throw (IO.userError "Invalid clock overlap price")
  IO.println (s!"{label} peer overlap at cutoff, proxy savings /s [{fmtF lo 9}, {fmtF hi 9}], " ++
    s!"midpoint {fmtF center 9}, worst play regret /s {fmtF (max 0 (-lo)) 9}")
  let pi := Float.acos (-1)
  let gate := baseRttCeiling radius p.knobs.maxReplyLag
  let price := peerPrice R c * p.knobs.syncRisk
  let short := price * (truncatedRttSqUpper pi gate pairs / 4)
  let tail := price * square radius * forcedMuteProbUpper pi gate pairs
  unless short.isFinite && 0 ≤ short && tail.isFinite && 0 ≤ tail do
    throw (IO.userError "Invalid propagation contribution to clock admission")
  IO.println (s!"{label} admission propagation /s short {fmtF short 9} tail {fmtF tail 9} " ++
    s!"sum {fmtF (short + tail) 9}, plus excess squared radius (requires positive miss price)")

private def addOutputCosts (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float)
    (c : EvalWeights Float) (timing : Float) : Float :=
  let jump := playbackRateCap c.missed cfg.rate * jumpShare p
  timing + c.roughness * carriedRoughRate cfg p + jump + (serviceLimits cfg c).2

/-- Joint non-sync cost with all jumps charged at the controller's cap.
Used for both the probe comparison and the delivery deadline test. -/
private def serviceFixedCost (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float)
    (c : EvalWeights Float) (pairs : Nat) : Float :=
  let (_, latency, tracking) := timingCharges cfg p c (Float.acos (-1)) pairs
  let tail := overflowTail cfg.rate c (square (guardSeconds p))
  addOutputCosts cfg p c (tail + latency + tracking)

/-- Use one hardware block as the receiver radius for the tangent.
Only the analysis uses this choice. The theorem permits any positive ratio. -/
private def clockSplit (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float) :
    Float × Float :=
  let base := ProbeBand.base cfg p
  let ratio := cfg.blockDur / Float.sqrt base
  (ratio, p.weights.sync * ProbeBand.fixedPart ratio base)

/-- Roundoff in a signed budget scales with its magnitude on either side of zero. -/
private def agrees (x y : Float) : Bool :=
  x.isFinite && y.isFinite && decide ((x-y).abs ≤ 1e-10 * max 1 (max x.abs y.abs))

/-- Reuse the same threshold when a failed probe can cost timing
accuracy, missed requests, or both. The theorems allow any z ≥ 0. -/
private def probeThreshold (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float)
    (r : Fin R) (d : Float) : Float :=
  let ref := max 0 (Float.log (p.knobs.syncWin / p.tick))
  let k := max 1 (ProbeGrid.attempts p d)
  -- Four private draws on the ping and four on its reply.
  let windows := (ProbeGrid.starts cfg p r d).toFloat
  max ref (Float.log (4+4) + Float.log (windows * cfg.rate * p.knobs.syncWin) / k.toFloat)

private def reportProbeDeadlines (label : String) (cfg : AlgConfig (Fin H) R Float)
    (p : DerivedParams Float) (c : EvalWeights Float) (pairs : Nat) (left : Float) : IO Unit := do
  let pi := Float.acos (-1)
  let ds := probeDeadlines p cfg.blockDur pairs
  let normal := speakerMean fun r => ProbeGrid.initialEnergy cfg p r ds
  let sum := fun f => speakerMean fun r => ProbeGrid.charges cfg p r f ds
  let propagation := sum (fun d => Transit.routeTail pi d pairs)
  let known := speakerMean fun r => ProbeGrid.knownEnergy cfg p r pi pairs ds
  let path r := ProbeGrid.pathEnergy cfg p r pi pairs ds
  let directional r := ProbeGrid.directionalEnergy cfg p r pi pairs ds
  let layered := speakerMean path
  let affine := speakerMean directional
  let intercept := Float.sqrt (speakerMean fun r => (ProbeGrid.gridIntercept cfg p r pairs ds)^2)
  let rounding := ProbeGrid.gridRounding p pi pairs
  let asymmetry := Float.sqrt (staticOffsetSqUpper pi (ProbeGrid.exclusionThreshold p) pairs)
  let mean := ProbeGrid.rttMeanUpper pi pairs
  let deviation := ProbeGrid.splitDeviationUpper pi pairs
  let triangle (r : Fin R) := if cfg.host r == cfg.sender then 0 else
    (ProbeGrid.gridIntercept cfg p r pairs ds + rounding + asymmetry)^2
  let base := ProbeGrid.base cfg p
  let priorCharge := c.sync * ProbeBand.sync base (speakerMean fun r => min (path r) (triangle r))
  let saved := speakerMean fun r => ProbeGrid.propagationSaving cfg p r pi pairs ds
  let excluded := speakerMean fun r => ProbeGrid.excludedSaving cfg p r pi pairs
  let cap := speakerMean fun r => ProbeGrid.energy cfg p r p.syncBudget
  let total := sum (fun _ => 1)
  let charge := c.sync * ProbeBand.sync base known
  let room := if left ≤ charge then "none" else if c.sync == 0 then "any"
    else fmtF (1e6*((Float.sqrt (left/c.sync) - Float.sqrt base)^2 - known)) 6
  unless [normal,propagation,known,saved,excluded,cap,total,charge,layered,
      affine,intercept,rounding,asymmetry,mean,deviation,priorCharge].all
      (fun x => x.isFinite && 0 ≤ x) &&
      deviation ≤ 1/2 && (charge ≤ priorCharge || agrees charge priorCharge) &&
      agrees (normal + total) cap && saved + excluded ≤ normal + propagation &&
      agrees (normal + propagation) (layered + saved + excluded) &&
      agrees known (speakerMean (fun r => min (path r) (directional r))) do
    throw (IO.userError "Invalid probe deadline accounting")
  let clipped := ProbeGrid.squareLayers pi (p.syncBudget + p.syncBudget) pairs 0 ds
  let beforeGate := c.sync * ProbeBand.sync base (layered + excluded)
  let beforeGrid := c.sync * ProbeBand.sync base layered
  IO.println (s!"{label} excluded paths RTT threshold ms {fmtF (1000*ProbeGrid.exclusionThreshold p) 6} " ++
    s!"prior mass lower {fmtF (longRttMass pi (ProbeGrid.exclusionThreshold p) pairs) 12} " ++
    s!"clock reduction ms² {fmtF (1e6*excluded) 9} sync reduction /s at zero remaining energy " ++
    s!"{fmtF (beforeGate - beforeGrid) 6}")
  IO.println (s!"{label} shared propagation clipped RTT lower ms² {fmtF (1e6*clipped) 6} " ++
    s!"clock reduction ms² {fmtF (1e6*saved) 6} " ++
    s!"sync reduction /s at zero remaining energy {fmtF (c.sync * ProbeBand.sync base (layered+saved+excluded) - beforeGate) 6}")
  IO.println (s!"{label} clock mixed terms RTT mean upper ms {fmtF (1e3*mean) 6} " ++
    s!"conditional split deviation upper {fmtF deviation 9} triangle ms² {fmtF (1e6*speakerMean triangle) 6} " ++
    s!"sync reduction /s at zero remaining energy {fmtF (priorCharge-charge) 6}")
  IO.println (s!"{label} directional clock grid intercept RMS ms {fmtF (1e3*intercept) 6} " ++
    s!"remote RTT rounding RMS ms {fmtF (1e3*rounding) 6} asymmetry RMS ms {fmtF (1e3*asymmetry) 6} " ++
    s!"layered ms² {fmtF (1e6*layered) 6} directional ms² {fmtF (1e6*affine) 6} " ++
    s!"sync reduction /s at zero remaining energy {fmtF (beforeGrid-charge) 6}")
  IO.println (s!"{label} probe deadlines {ds.length} ms {fmtF (1000*(ds.headD 0)) 6} " ++
    s!"to {fmtF (1000*(ds.getLast?.getD 0)) 6} energy ms² first {fmtF (1e6*normal) 6} " ++
    s!"propagation {fmtF (1e6*propagation) 6} known {fmtF (1e6*known) 6} " ++
    s!"sync cost {fmtF charge 6} margin {fmtF (left-charge) 6} " ++
    s!"packet room ms² {room} (zero remaining requests and packet excess, both rates open)")
  if let some last := ds.getLast? then
    -- One tail event per timer stream per history window, then tighten
    -- the threshold where few disjoint attempts fit. Analysis only.
    let ref := max 0 (Float.log (p.knobs.syncWin / p.tick))
    let cutoff := probeThreshold cfg p
    let plain := speakerMean fun r => ProbeGrid.noiseEnergy cfg p r (fun _ => ref) ds
    let noise := speakerMean fun r => ProbeGrid.noiseEnergy cfg p r (cutoff r) ds
    let worst := (List.finRange R).foldl (fun a r => max a (cutoff r last)) ref
    let withNoise := c.sync * ProbeBand.sync base (known+noise)
    unless [ref,worst,plain,noise,withNoise].all (fun x => x.isFinite && 0 ≤ x) &&
        (noise ≤ plain || agrees noise plain) && (plain ≤ total || agrees plain total) do
      throw (IO.userError "Invalid fresh packet risk")
    IO.println (s!"{label} probe draws attempts {ProbeGrid.attempts p (ds.headD last)} to " ++
      s!"{ProbeGrid.attempts p last} with one ping and its first reply, " ++
      s!"tail threshold {fmtF ref 6} to {fmtF worst 6} risk ms² fixed {fmtCharge (1e6*plain) 9} " ++
      s!"adjusted {fmtCharge (1e6*noise) 9} margin {fmtF (left-withNoise) 6} " ++
      "(zero remaining requests and outages with bounded packet draws, both rates open)")

-- Use one capture block as a physical reference for this diagnostic.
-- The proof takes a separate delivery budget for each speaker.
private def reportProbeExchanges (label : String) (cfg : AlgConfig (Fin H) R Float)
    (p : DerivedParams Float) (c : EvalWeights Float) (pairs : Nat) (left : Float)
    (withTransit : Bool := false) : IO Unit := do
  let delay := cfg.blockDur
  let lag := ProbeGrid.replyLag p delay
  let rtt := ProbeGrid.roundTrip p delay
  let room := ProbeGrid.maxPongAge p - (p.tick + rtt + p.tick)
  if p.pingMsgs ≤ 2 || room ≤ 0 || lag > p.knobs.maxReplyLag || rtt > 2*p.knobs.maxLat then
    IO.println s!"{label} one-block probe budget outside timer or reply limits"
    return
  let pi := Float.acos (-1)
  let price := ProbeGrid.exchangePrice p delay
  let normal := speakerMean fun r => ProbeGrid.energy cfg p r price
  let extra := speakerMean fun r => ProbeGrid.premium cfg p r delay
  let base := ProbeGrid.base cfg p
  let residual := if left ≤ c.sync * ProbeBand.sync base normal then "none"
    else if c.sync * ProbeBand.sync base (normal + extra) < left then "any"
    else s!"< {fmtF (100*((Float.sqrt (left/c.sync) - Float.sqrt base)^2 - normal)/extra) 6}%"
  unless [delay,lag,rtt,price,normal,extra].all (fun x => x.isFinite && 0 ≤ x) do
    throw (IO.userError s!"Invalid probe exchange budget for {label}")
  if withTransit then
    let roomAtZero := left - c.sync * ProbeBand.sync base normal
    unless roomAtZero.isFinite do throw (IO.userError "Invalid residual budget")
    IO.println (s!"{label} after rises with probes /s remaining budget at zero packet premium " ++
      s!"{fmtF roomAtZero 6}, packet share {residual} at zero remaining cost " ++
      "(separate intercepts, both prior rates open)")
    let mass := longRttMass pi delay pairs
    IO.println (s!"{label} base RTT above {fmtF (1000*delay) 6} ms on ≥ {fmtF (100*mass) 6}% " ++
      s!"of remote paths, single cutoff premium on that mass ms² {fmtF (1e6*mass*extra) 6}")
    reportProbeDeadlines label cfg p c pairs left
    return
  IO.println (s!"{label} probe delivery sum ms {fmtF (1000*delay) 6} usable probe window ms {fmtF (1000*room) 6} " ++
    s!"reply lag ms {fmtF (1000*lag) 6} measured RTT ms {fmtF (1000*rtt) 6} " ++
    s!"ordinary ms² {fmtF (1e6*normal) 6} " ++
    s!"packet premium ms² {fmtF (1e6*extra) 6} " ++
    s!"packet share {residual} at the slow clock issue rate (packet and service rates open)")

private def ordinaryCutoffs (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float)
    (d : Float) : (Fin R → Float) × (Float → Float) :=
  let z (r : Fin R) :=
    let base := probeThreshold cfg p r d
    let mac := ProbeGrid.macCut (.retry base)
    if mac > 0 then min base (Float.log (3 / mac)) else base
  let law := population.drop
  let variance := responseVariance law.slope networkVariance law.sd
  let slope (x : Float) :=
    if variance > 0 then max 0 (-(law.intercept + 1 + x) / variance) else 0
  (z,slope)

/-- Use a common integer shift on the capture grid. Both inequalities
are checked on every remote speaker. The first and last sample period
provide slack for rounding the shift and its timing margin. -/
private def playbackShift (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float) (width : Float) :
    Option (Nat × Float) := Id.run do
  let e := Float.exp maxClockLogRateK
  let rs := (List.finRange R).filter fun r => cfg.host r != cfg.sender
  if rs.isEmpty then return none
  let reach := rs.foldl (fun x r => max x (ProbeGrid.advance cfg p r width)) 0
  let n := (reach * cfg.rate * e * e).toUInt64.toNat + 1
  let b := p.knobs.syncWin/e - e*((n+1).toFloat/cfg.rate) - guardSeconds p
  if b.isFinite && 0 < b && ProbeGrid.latest cfg p n b ≤ p.knobs.syncWin &&
    rs.all (fun r => ProbeGrid.advance cfg p r width ≤ (n.toFloat/cfg.rate)/e/e &&
      p.knobs.syncWin ≤ e * ProbeGrid.remoteLag cfg p r + outputSyncAge cfg p r) then
    return some (n,b)
  return none

/-- Failing one of these tests is sufficient to pay for a failed
probe history. A smaller timestamp margin shortens the history but
increases the price of exceeding the margin. -/
private structure PlaybackPrice (R : Nat) where
  deadline : Float
  margin : Float
  horizon : Float
  gates : Vector Float R
  retries : Nat
  ceiling : Option Float
  route : Vector Float R
  delay : Vector Float R
  tail : Vector Float R
  remaining : Vector Float R
  risk : Float

private def playbackLine (p : DerivedParams Float) (width d z horizon : Float)
    (test : ProbeGrid.RetryScreen Float) : ProbeGrid.ExposureLine Float :=
  let n := ProbeGrid.attemptsIn p d (ProbeGrid.playbackWindow p width)
  let q := ProbeGrid.trialRisk (.screen z test.floor)
  let trim := if q < 1 then min n (q/(1-q)).toUInt64.toNat else 0
  -- Price the unobstructed interval directly, without a per-slot union floor.
  ProbeGrid.exposureLineFor n z (ProbeGrid.playbackSlots p d horizon) (n+1) 0 test.floor (some trim)

/-- Split the total allowance for exposed probe slots by the processes
that occupy them. These are contributions to a union bound, with all
costs reported before clipping the combined share at one. -/
private def reportPlaybackExposure (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float)
    (label : String) (pi : Float) (pairs : Nat) (width : Float) (row : PlaybackPrice R) : IO Unit := do
  let d := row.deadline
  let (z,_) := ordinaryCutoffs cfg p d
  let slots := ProbeGrid.playbackSlots p d row.horizon
  let n := ProbeGrid.attemptsIn p d (ProbeGrid.playbackWindow p width)
  let test : ProbeGrid.RetryScreen Float := .limited row.retries row.ceiling
  for r in List.finRange R do
    if cfg.host r == cfg.sender then continue
    let gate := row.gates.get r
    let q := ProbeGrid.trialRisk (.screen (z r) test.floor)
    let line := playbackLine p width d (z r) row.horizon test
    let factor := slots.toFloat * 2 * line.slope
    let outage := ProbeGrid.legExposure cfg p pi d gate pairs false
    let (mac,starts) := ProbeGrid.routeStallMoments pi gate pairs
    let both := outage + ProbeGrid.sendPairExposure cfg p d mac starts
    let link := ProbeGrid.releasedExposure cfg p pi d gate pairs
    let host := ProbeGrid.routeHostMoments pi gate pairs
    let pause := ProbeGrid.hostPairExposure cfg p d host.1 host.2
    let medium := ProbeGrid.stormExposureWith cfg p pi d gate pairs (0,0)
    let other := ProbeGrid.survivingExposure cfg p pi d gate pairs
    let total := ProbeGrid.combinedShare slots (link + other) line
    let tail := row.tail.get r
    let fixed := row.route.get r - tail - total
    let width := ProbeGrid.releaseWindow cfg p d
    let a := ProbeGrid.delayWindow pi gate width pairs
    let allMarks := 2 * (2 * (1 + width * ProbeGrid.exposureMean population.hostRedraw) +
      (1 + width * (2 * ProbeGrid.exposureMean population.linkRedraw)))
    let reserve := (d-gate) / ((pairs+1 : Nat).toFloat+1)^2
    let room := ProbeGrid.afterBeacons d gate reserve reserve
    let retry := test.backoff (z r)
    let x := markLimit a room (z r) retry pairs
    let mean := if a.first.level > 0 then max 0 (Float.log (allMarks * room / a.first.level)) else 0
    let old := {a with arrivals := allMarks}
    let full := old.risk room mean (z r) retry
    let price := a.risk room x (z r) retry
    unless 0 ≤ a.arrivals && (a.arrivals ≤ allMarks || agrees a.arrivals allMarks) &&
        x.isFinite && 0 ≤ x && agrees price (row.delay.get r) do
      throw (IO.userError "Inconsistent route or mark limit on a probe exchange")
    IO.println (s!"{label} playback jitter r{r.val} marks {fmtF a.arrivals 4}/{fmtF allMarks 4} " ++
      s!"limit {fmtF x 6} delay risk {fmtF price 8} previous at same gate {fmtF full 8}")
    unless agrees (min 1 (line.base + factor*(link+other))) total &&
        (0 ≤ fixed || agrees (tail+total) (row.route.get r)) do
      throw (IO.userError "Inconsistent allocation of playback exposure")
    IO.println (s!"{label} playback exposure r{r.val} slots {slots}/{ProbeGrid.admissionSlots p d} trials {n} risk {fmtF q 6} " ++
      s!"tail {fmtF tail 8} fixed {fmtF fixed 8} queues {fmtF total 8} " ++
      s!"private {fmtF line.base 8} outage {fmtF (factor*outage) 8} MAC {fmtF (factor*(both-outage)) 8} " ++
      s!"FIFO {fmtF (factor*(link-both)) 8} host {fmtF (factor*pause) 8} " ++
      s!"medium {fmtF (factor*medium) 8} channel {fmtF (factor*(other-pause-medium)) 8}")

private structure PlaybackCurve (R : Nat) where
  tests : List (PlaybackPrice R)
  charges : Vector Float R
  moment : Float
  pathSaving : Float

/-- Prepend a deadline. Only the first radius is paid unconditionally.
Each subsequent increase is paid on failure of the preceding test. -/
private def priceEarlier (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float)
    (rms : Vector Float R) (q : PlaybackPrice R) (rest : Option (PlaybackCurve R)) :
    PlaybackCurve R :=
  let tests := rest.map (·.tests) |>.getD []
  let ds := tests.map (·.deadline)
  let ordinary (r : Fin R) :=
    ProbeGrid.playbackLayer (ProbeGrid.increment cfg p r q.deadline ds) q.margin
      (rms.get r) (q.route.get r) (q.delay.get r)
  let charges := Vector.ofFn fun r =>
    match rest with
    | none => ProbeGrid.finalLayer (ProbeGrid.increment cfg p r q.deadline []) q.margin
        (rms.get r) (q.route.get r) (q.delay.get r) (q.tail.get r) (q.remaining.get r)
    | some t => ordinary r + t.charges.get r
  let moment := speakerMean fun r =>
    ProbeGrid.initialEnergy cfg p r (q.deadline :: ds) + charges.get r
  let saving := match rest with
    | none => speakerMean fun r => ordinary r - charges.get r
    | some t => t.pathSaving
  ⟨q :: tests,charges,moment,saving⟩

/-- Retain the least expensive suffix for each starting deadline. Adding
an earlier test depends on the suffix only through that first deadline
and the mean of its remaining charges. Every singleton is available. -/
private def playbackPrice (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float)
    (c : EvalWeights Float) (pi : Float) (pairs : Nat) (τ : Fin R → Float)
    (width : Float) (shift : Nat) (b bill : Float) : IO (Option (PlaybackPrice R × Float × PlaybackCurve R)) := do
  let ds := probeDeadlines p cfg.blockDur pairs
  let speakers := List.finRange R
  let cuts := Vector.ofFn fun r => (transitGates pi (τ r) pairs).longest
  let rms := Vector.ofFn fun r => lateRms cfg p c pi pairs r
  let steps := (pairs+1).toFloat
  let count := (pairs+1)*(pairs+1)
  let mut single : Option (PlaybackPrice R × Float) := none
  let mut curves : List (PlaybackCurve R) := []
  for d in ds.reverse do
    if !speakers.all (fun r => bill ≤ c.sync * ProbeGrid.initialEnergy cfg p r [d]) then continue
    let (z,tilt) := ordinaryCutoffs cfg p d
    let release := ProbeGrid.releaseWindow cfg p d
    -- Keep the original margin and subdivide it on the existing
    -- proof grid. Each deadline may use a different reading margin.
    let margins := b :: (List.range pairs).map fun i => b * (i+1).toFloat / steps
    let ceilings := none :: (List.range pairs).map fun i =>
      some (Float.log ((i+1).toFloat / (pairs-i).toFloat))
    let lines := ceilings.flatMap fun ceiling =>
      (List.range (population.retryLimit+1)).map fun j =>
        let test : ProbeGrid.RetryScreen Float := .limited j ceiling
        let histories := margins.map fun margin =>
          let horizon := ProbeGrid.latest cfg p shift margin
          let line := Vector.ofFn fun r => playbackLine p width d (z r) horizon test
          (margin,horizon,line)
        (j,test,histories)
    let mut best : Option (PlaybackPrice R) := none
    let mut last : Option (PlaybackPrice R × PlaybackCurve R) := none
    for i in [:count] do
      let g (r : Fin R) := probeCut (cuts.get r) d count i
      let v (r : Fin R) := (d-g r)/(steps+1)^2
      let room (r : Fin R) := ProbeGrid.afterBeacons d (g r) (v r) (v r)
      if !speakers.all (fun r => 0 < g r && 0 < v r && 0 < room r &&
          0 ≤ z r && 0 ≤ tilt (z r)) then continue
      let windows := Vector.ofFn fun r => ProbeGrid.delayWindow pi (g r) release pairs
      let exposure := Vector.ofFn fun r =>
        ProbeGrid.playbackExposure cfg p r pi d (g r) (z r) (tilt (z r)) (v r) (v r) pairs pairs
      let tail := Vector.ofFn fun r =>
        if cfg.host r == cfg.sender then 0 else (exposure.get r).tail
      let remaining := Vector.ofFn fun r => ProbeGrid.finalRoute cfg p r pi d (g r) pairs
      unless speakers.all (fun r => 0 ≤ remaining.get r && remaining.get r ≤
          ProbeGrid.increment cfg p r d [] * tail.get r) do
        throw (IO.userError "Invalid propagation deduction on the last deadline")
      for (j,test,histories) in lines do
        let delay := Vector.ofFn fun r =>
          if cfg.host r == cfg.sender then 0 else
            let a := windows.get r
            let retry := test.backoff (z r)
            a.risk (room r) (markLimit a (room r) (z r) retry pairs) (z r) retry
        for (margin,horizon,line) in histories do
          if !(0 < margin && horizon ≤ p.knobs.syncWin) then continue
          let route := Vector.ofFn fun r =>
            ProbeGrid.playbackRoute cfg p r pi d (g r) horizon (exposure.get r) test (line.get r)
          let risk := speakerMean fun r =>
            ProbeGrid.playbackLayer 1 margin (rms.get r) (route.get r) (delay.get r)
          unless risk.isFinite && speakers.all (fun r =>
              0 ≤ route.get r && 0 ≤ delay.get r) do
            throw (IO.userError "Invalid exposure for playback clock history")
          let row : PlaybackPrice R := ⟨d,margin,horizon,Vector.ofFn g,j,test.ceiling,route,delay,tail,remaining,risk⟩
          if best.isNone || best.any (fun old => risk < old.risk) then best := some row
          let alone := priceEarlier cfg p rms row none
          if last.isNone || last.any (fun a => alone.moment < a.2.moment) then
            last := some (row,alone)
    let some row := best | continue
    let some (terminal,alone) := last | continue
    let prepend := priceEarlier cfg p rms row
    if single.isNone || single.any (fun old => alone.moment < old.2) then
      single := some (terminal,alone.moment)
    let mut chosen := alone
    for later in curves do
      let candidate := prepend (some later)
      if candidate.moment < chosen.moment then chosen := candidate
    unless chosen.moment.isFinite && 0 ≤ chosen.moment && alone.moment.isFinite &&
        0 ≤ chosen.pathSaving && chosen.pathSaving.isFinite do
      throw (IO.userError "Invalid price for playback clock history")
    curves := chosen :: curves
  let some (row,alone) := single | return none
  let some curve := curves.minOn? (·.moment) | return none
  return some (row,alone,curve)

private def reportComparison (label : String) (cfg : AlgConfig (Fin H) R Float)
    (p : DerivedParams Float) (T floor : Float) (c : EvalWeights Float) (pairs : Nat)
    (τ : Fin R → Float) : IO Unit := do
  reportAdmission label cfg p c pairs
  let rate := cfg.rate
  let u := p.knobs.speedBound
  let drain := frameDrain cfg p
  let z := drain * drain
  let step := stepPrice rate u c
  let slot := outputPrice rate u c
  let early := (preCaptureBounds (Float.acos (-1)) rate).2
  let startup := slot * early
  let frame := framePrice rate drain c z
  let cut := comparisonThreshold rate u drain c z
  let tail := overflowTail rate c z
  let boundary := overflowBoundary rate u drain c z early
  unless z > 0 && cut.isFinite && tail.isFinite && boundary.isFinite &&
      0 ≤ tail && 0 ≤ boundary && 0 ≤ cut do
    throw (IO.userError "Invalid Bellman comparison threshold or tail")
  IO.println (s!"{label} Bellman clipping z {fmtF z 6} s² fourth moment {fmtTail targetFourth 12} s⁴ " ++
    s!"step {fmtF step 8} slot {fmtF slot 8} skips {fmtF c.missed 8} " ++
    s!"frame {fmtF frame 8} startup {fmtF startup 8}")
  let longRun := if c.tracking == 0 then "≤ 0 /s"
    else if tail == 0 then "underflow" else s!"≤ {fmtTail tail 14} /s"
  IO.println (s!"{label} Bellman comparison threshold {fmtF cut 6} /s (coarse finiteness bound), " ++
    s!"overflow at this threshold ≤ {fmtF (boundary / T + tail) 12} /s over {T} s from zero, " ++
    s!"long-run {longRun}")
  let g := guardSeconds p
  let pi := Float.acos (-1)
  let (sync, latency, tracking) := timingCharges cfg p c pi pairs
  let timed := timingRate cfg p c pi pairs
  let uniform := outputRate rate u c
  let muteBound := muteAndRoughnessRate rate u c
  let smooth := c.roughness * smoothRoughRate cfg p
  let gross := controllerOutputRate cfg p c
  let slots := creditedOutputRate cfg p c
  let skips := speakerMean (skipRemainder cfg p c)
  let full := playbackRateCap c.missed rate
  let separate := sync + latency + tracking + skips
  let frames := timingFrameRate cfg p c pi pairs
  let targetTail := overflowTail rate c (square g)
  let replay := coarseRate rate u drain c z
  let usable := R > 0 && g > 0 && g.isFinite && timed.isFinite && slots ≤ timed &&
    0 ≤ skips && skips ≤ full
  let carried := c.roughness * carriedRoughRate cfg p
  let jump := full * jumpShare p
  let carriedUpper := targetTail + (sync + latency + tracking) + (carried + (full + jump))
  let (q,b) := unplayedShares cfg p c
  let retained := max 0 (1 - (1+u)*q)
  let refund := q * c.missed * (rate / Float.exp maxClockLogRateK)
  let net := targetTail + (sync + latency + tracking) + (carried + (1-b)*jump)
  let shared := full + max 0 (net - refund)
  let previous := min (min replay timed) carriedUpper
  let frameRoom := unplayedRoom cfg p c
  let (cross,unused) := skipShares u frameRoom
  let factor := skipMultiplier u unused
  let skipCost := factor * (u + max 0 p.playout.jumpRefill) * full
  let repaid := cross * c.missed * (rate / Float.exp maxClockLogRateK)
  let coupled := full + max 0 (targetTail + (sync + latency + tracking) + (carried + skipCost) - repaid)
  let independent := min previous shared
  let upper := if usable then min independent coupled else replay
  if usable then
    unless 0 ≤ carried && carried.isFinite && carriedUpper.isFinite && full ≤ carriedUpper && 0 ≤ jump && jump ≤ full do
      throw (IO.userError s!"Invalid carried pace allowance for {label}")
    IO.println (s!"{label} Bellman carried pace /s roughness {fmtF carried 9} " ++
      s!"misses {fmtF (full+jump) 6} timing {fmtF (targetTail+sync+latency+tracking) 6} " ++
      s!"upper {fmtF carriedUpper 6} saved {fmtF (min replay timed - previous) 6}")
    IO.println (s!"{label} Bellman forward jumps reserve {fmtF p.playout.jumpCap 3} frames, " ++
      s!"refill {fmtF p.playout.jumpRefill 9} frames/slot, extra skips ≤ {fmtF (jumpShare p * rate * Float.exp maxClockLogRateK) 6} /s, weighted {fmtF jump 6} /s")
    let skipRate := restartSkipRate rate u c.missed
    let fixed := coverageFixed cfg p c pi pairs
    let price := mutePrice rate u c
    let margin := c.missed * rate * Float.exp (-maxClockLogRateK) - fixed
    unless fixed.isFinite && price.isFinite && 0 ≤ fixed && 0 ≤ price &&
        fixed == skipRate + targetTail + (sync + latency + tracking) + smooth &&
        price == c.missed + step / 3 + c.missed * (1-u) do
      throw (IO.userError s!"Invalid mute comparison for {label}")
    let room := if margin > 0 && price > 0 then s!"< {fmtF (margin / price) 6} /s"
      else "none"
    IO.println (s!"{label} Bellman coverage skip base /s {fmtF skipRate 6} fixed /s {fmtF fixed 6} " ++
      s!"miss, skip and roughness bound per mute {fmtF price 9} " ++
      s!"sufficient mute rate {room} (actual prior rate open)")
    let (erased, closure) := serviceLimits cfg c
    unless 0 ≤ q && 0 ≤ b && b ≤ 1 && (1+u)*q ≤ 1+1e-12 &&
        q+b ≤ unplayedRoom cfg p c + 1e-12 && net.isFinite && shared.isFinite &&
        full ≤ shared && shared ≤ carriedUpper + 1e-12 * (1+carriedUpper) do
      throw (IO.userError s!"Invalid shared timing and miss allowances for {label}")
    let fixedShared := net + retained*closure - refund
    let needs := if retained*c.missed > 0 && fixedShared < retained*full then
        s!"> {fmtF (fixedShared / (retained*c.missed)) 6} slots/s" else "none"
    IO.println (s!"{label} Bellman uncovered frames shares {fmtF q 9} {fmtF b 9} " ++
      s!"timing refund /s {fmtF refund 6} skip refund /s {fmtF (b*jump) 6} " ++
      s!"upper {fmtF shared 6} saved {fmtF (previous-independent) 6}")
    unless 0 ≤ cross && 0 ≤ unused && unused ≤ 1 && 0 ≤ factor && coupled.isFinite &&
        (1+u)*cross ≤ (1+u*factor)*(1+1e-12) && cross+unused ≤ frameRoom+1e-12 &&
        0 ≤ skipCost && full ≤ coupled do
      throw (IO.userError s!"Invalid joint skip and timing allowance for {label}")
    IO.println (s!"{label} Bellman joint skips shares {fmtF cross 9} {fmtF unused 9} " ++
      s!"timing refund /s {fmtF repaid 6} skip allowance /s {fmtF skipCost 6} " ++
      s!"upper {fmtF coupled 6} saved {fmtF (independent-upper) 6}")
    IO.println (s!"{label} shared timing and misses /s fixed {fmtF fixedShared 6} " ++
      s!"per issued play {fmtF (retained*c.missed) 9} sufficient issued rate {needs} (prior rate open)")
    let extra := forecastExtra rate u c
    -- Use the actual regulator's pace bound across gaps. The skip
    -- allowance has its own mute slope, independent of roughness.
    let carriedPrice := c.missed + skipPerMute u c.missed
    let carriedFixed := targetTail + (sync + latency + tracking) + carried + skipRate +
      (skipPerMute u c.missed * erased + closure)
    let remaining := c.missed * rate * Float.exp (-maxClockLogRateK) - carriedFixed
    let allowed := if remaining > 0 && carriedPrice > 0 then
        s!"< {fmtF (remaining / carriedPrice) 6} slots/s" else "none"
    IO.println (s!"{label} carried command budget /s fixed {fmtF carriedFixed 6} " ++
      s!"per predicted mute {fmtF carriedPrice 9} sufficient prediction rate {allowed} " ++
      "(prior prediction rate open)")
    let jumpFixed := targetTail + (sync + latency + tracking) + carried + jump + closure
    let balanceLeft := c.missed * rate * Float.exp (-maxClockLogRateK) - jumpFixed
    let jumpAllowed := if balanceLeft > 0 && c.missed > 0 then
        s!"< {fmtF (balanceLeft / c.missed) 6} slots/s" else "none"
    IO.println (s!"{label} jump-limited command budget /s fixed {fmtF jumpFixed 6} " ++
      s!"per predicted mute {fmtF c.missed 9} sufficient prediction rate {jumpAllowed} " ++
      "(prior prediction rate open)")
    let erasedPrice := erasedSkipPrice u c.missed
    IO.println (s!"{label} skip allowance per erased play {fmtF erasedPrice 9} " ++
      s!"weighted /s {fmtF (erasedPrice * erased) 9} in addition to issued advances " ++
      s!"(prior command rate open)")
    let base := fixed + extra * erased + closure
    let balance := c.missed * rate * Float.exp (-maxClockLogRateK) - base
    let clockBase := ProbeBand.base cfg p
    let fixedOther := probeOther cfg p c pairs
    let available := c.missed * rate * Float.exp (-maxClockLogRateK) - fixedOther
    let room := if available ≤ c.sync*clockBase then "none" else if c.sync == 0 then "unlimited"
      else s!"< {fmtF (1000*(Float.sqrt (available/c.sync) - Float.sqrt clockBase)) 6} ms"
    IO.println (s!"{label} probe budget /s excluding sync {fmtF fixedOther 6} " ++
      s!"command and device RMS {fmtF (1000*Float.sqrt clockBase) 6} ms, " ++
      s!"covered clock RMS {room} at zero forecast charge (prior moments open)")
    let senderBase := ProbeGrid.base cfg p
    let serviceFixed := serviceFixedCost cfg p c pairs
    let left := c.missed * (rate / Float.exp maxClockLogRateK) - serviceFixed
    let senderRoom := if left ≤ c.sync*senderBase then "none" else if c.sync == 0 then "unlimited"
      else s!"< {fmtF (1000*(Float.sqrt (left/c.sync) - Float.sqrt senderBase)) 6} ms"
    IO.println (s!"{label} sender probes {ProbeGrid.cells p} cells of {fmtF (ProbeGrid.step p) 6} s, " ++
      s!"interval {fmtF (ProbeGrid.probeWindow p) 6} s, max pong age {fmtF (ProbeGrid.maxPongAge p) 6} s, " ++
      s!"fixed /s {fmtF serviceFixed 6} base RMS {fmtF (1000*Float.sqrt senderBase) 6} ms, " ++
      s!"sender RMS {senderRoom} at the slow clock issue rate (both prior rates open)")
    reportProbeExchanges label cfg p c pairs left
    unless extra == c.missed * (1-u) + step / 3 && base.isFinite && fixed ≤ base do
      throw (IO.userError s!"Invalid forecast budget for {label}")
    let region := if balance > 0 then s!"< {fmtF balance 6} /s" else "none"
    IO.println (s!"{label} Bellman command budget /s fixed {fmtF base 6} " ++
      s!"including erasures {fmtF (extra * erased) 6} " ++
      s!"closures {fmtF closure 6}, extra per predicted mute {fmtF extra 9}, " ++
      s!"sufficient forecast charge {region} (actual prior rate open)")
    unless muteBound ≥ 0 && smooth ≥ 0 && smooth.isFinite &&
        gross == min uniform (muteBound + smooth) && 0 ≤ slots && slots ≤ gross do
      throw (IO.userError s!"Invalid output comparison for {label}")
    IO.println (s!"{label} Bellman output /s uniform {fmtF uniform 6} " ++
      s!"misses and cross-gap roughness {fmtF muteBound 6} smooth {fmtF smooth 6} " ++
      s!"before credit {fmtF gross 6} saved {fmtF (uniform-gross) 6}")
    let room := skipRoom cfg p c
    let direct := deliveryCredit cfg p c .uniform
    let runs := deliveryCredit cfg p c .restart
    let advance := deliveryCredit cfg p c .advance
    let price := runAdvancePrice c.missed (stepPrice rate u c) u advance
    let slow := rate / Float.exp maxClockLogRateK
    let previous := min (uniform - slow*direct) (muteBound + smooth - slow*runs)
    let advanced := rate*Float.exp maxClockLogRateK*price + smooth - slow*advance
    unless room.isFinite && 0 ≤ direct && direct ≤ room && 0 ≤ runs && runs ≤ room &&
        0 ≤ advance && advance ≤ room && advanced.isFinite &&
        (slots - min previous advanced).abs ≤ 1e-10 * max 1 gross do
      throw (IO.userError s!"Invalid delivery credit for {label}")
    IO.println (s!"{label} Bellman run advance {fmtF (1+u) 9} frames/step, " ++
      s!"credit {fmtF advance 9} price {fmtF price 9} /slot, " ++
      s!"advanced /s {fmtF advanced 6} previous /s {fmtF previous 6} saved {fmtF (previous-slots) 6}")
    IO.println (s!"{label} Bellman credit per crossing uniform {fmtF direct 9} " ++
      s!"runs {fmtF runs 9} skip room {fmtF room 9} at {fmtF slow 5} frames/s, " ++
      s!"charged output /s {fmtF slots 6} saved {fmtF (gross-slots) 6}")
    IO.println (s!"{label} Bellman latency horizon {fmtF p.knobs.maxLat 8} s, " ++
      s!"command limit {fmtF (commandLimit cfg p) 8} s, " ++
      s!"command envelope {fmtF (commandEnvelope cfg p (commandLimit cfg p)) 8} s, " ++
      s!"charged {fmtF (latencySeconds cfg p) 8} s before read errors")
    IO.println (s!"{label} Bellman coordination hold budget {fmtF (holdBudget cfg p) 6}, " ++
      s!"miss spread budget {fmtF (missSpreadBudget cfg p) 6}, " ++
      s!"grid price {fmtF (gridTimingPrice p) 6} per other speaker, " ++
      s!"split ceiling {fmtF (splitCeiling R p) 8} s, " ++
      s!"preserved {preservesSplit p (splitCeiling R p)}, " ++
      s!"radius cap {fmtF (commandRadiusCap cfg p) 8} s, " ++
      s!"command radius {fmtF (commandRadius cfg p) 8} s, " ++
      s!"centered in sender time {fmtF (coordinatedRadius cfg p) 8} s, " ++
      s!"sync radius {fmtF (syncRadius cfg p) 8} s before read errors")
    let anchored := c.sync * syncMeanSq cfg p c pi pairs false
    let crossing := c.sync * syncMeanSq cfg p c pi pairs true
    unless anchored.isFinite && crossing.isFinite && sync == min anchored crossing do
      throw (IO.userError s!"Invalid synchronization comparison for {label}")
    IO.println (s!"{label} Bellman sync /s command {fmtF anchored 6} " ++
      s!"crossing {fmtF crossing 6} separate {fmtF sync 6} saved {fmtF (anchored-sync) 6} " ++
      s!"crossing radius {fmtF (crossingRadius cfg p) 8} s before drift and timestamps")
    IO.println (s!"{label} Bellman source skips /s full {fmtF full 6} separate " ++
      s!"supplement {fmtF skips 6} saved {fmtF (full-skips) 6}, slots {fmtF slots 6}")
    let premium := crossingPremium cfg p c
    let joint := crossing + premium + tracking
    unless frames == (if c.sync > 0 then min separate joint else separate) &&
        timed == slots + targetTail + frames && frames ≥ 0 do
      throw (IO.userError s!"Invalid combined frame charge for {label}")
    let offer := if c.sync > 0 then fmtF joint 6 else "disabled"
    IO.println (s!"{label} Bellman frames /s separate {fmtF separate 6} " ++
      s!"joint {offer} charged {fmtF frames 6} saved {fmtF (separate-frames) 6} " ++
      s!"shift {fmtF (timingShift c) 8} s premium {fmtF premium 6}")
    let rmsShare := max 0 (1/2 - Float.sqrt (splitMomentCap population.splitCap))
    let share := splitShareLower pi population.splitCap pairs
    unless 0 ≤ rmsShare && rmsShare ≤ share && share ≤ 1/2 do
      throw (IO.userError "Invalid lower bound on the shorter direction of the round trip")
    IO.println (s!"{label} Bellman smaller share mean lower {fmtF share 9} " ++
      s!"RMS alone {fmtF rmsShare 9}")
    for r in List.finRange R do
      let t := clockTerms cfg p r
      let before := t.network + t.slope
      let reserve := clockReserve before cfg.rate c
      let mean := propagationMeanLower pi (before - reserve) pairs
      let gate := baseRttCeiling p.syncBudget p.knobs.maxReplyLag
      let rms := fixedClockRms pi before reserve gate pairs
      let chord := (before + reserve) * mean
      let grid := clockSaving before reserve pairs (fun cap => propagationMeanLower pi cap pairs)
      let moments := clockShare pi pairs * clockMomentSaving pi before reserve pairs
      let extra := excludedClockSaving pi before reserve gate pairs
      let saved := gatedClockSaving pi before reserve gate pairs
      unless 0 ≤ mean && chord ≤ grid && grid ≤ saved && extra ≥ 0 &&
          saved == max grid moments + extra && saved.isFinite &&
          saved ≤ (before-reserve)*(before+reserve) &&
          reserve ≤ rms && rms ≤ before && rms.isFinite do
        throw (IO.userError s!"Invalid propagation deduction on speaker {r.val}")
      IO.println (s!"{label} Bellman clock {r.val} in ms, admission plus slope {fmtF (1000*before) 7} " ++
        s!"reserved {fmtF (1000*reserve) 7} minimum mean deduction {fmtF (1000*mean) 7} " ++
        s!"remaining RMS cap {fmtF (1000*rms) 7}")
      IO.println (s!"{label} Bellman clock deduction {r.val} in ms², chord {fmtF (1e6*chord) 7} " ++
        s!"grid {fmtF (1e6*grid) 7} moments {fmtF (1e6*moments) 7} " ++
        s!"excluded {fmtF (1e6*extra) 7} saved {fmtF (1e6*saved) 7} intervals {pairs+1}")
      IO.println (s!"{label} Bellman tracking {r.val} in s, span {fmtF (g + Float.exp maxClockLogRateK / rate) 8} " ++
        s!"floor {fmtF (trackingFloor cfg p c r) 8} RMS {fmtF (trackingRadius cfg p c r) 8} " ++
        s!"using target moments {useTargetMoments cfg p c r}")
    let tailText := if c.tracking == 0 then "0" else fmtTail targetTail 12
    IO.println (s!"{label} Bellman separate /s sync {fmtF sync 6} latency {fmtF latency 6} " ++
      s!"tracking {fmtF tracking 6} skips {fmtF skips 6}")
    IO.println (s!"{label} Bellman timing guard {fmtF g 8} s, weighted /s output {fmtF slots 6} " ++
      s!"frames {fmtF frames 6} " ++
      s!"target tail {tailText} timing U {fmtF timed 6} replay U {fmtF replay 6}")
  else
    IO.println s!"{label} Bellman timing unavailable in Float, using replay bound"
  let silenceLo := c.missed * rate * Float.exp (-maxClockLogRateK)
  let ratio (x y : Float) :=
    let digits := 4
    if y ≤ 0 then "undefined"
    else if x / y * (10 ^ digits : Nat).toFloat ≥ UInt64.size.toFloat then
      s!"10^({fmtF ((Float.log x - Float.log y) / Float.log 10) digits})"
    else fmtF (x/y) digits
  let mut best := upper
  if usable then
    -- Test both ends of the admissible interval. The longer test
    -- buys more trials at the cost of an earlier capture anchor.
    let reserve := playbackRateCap ((cross+unused)*c.missed) rate
    let mut plans : List (Float × Nat × PlaybackPrice R × Float × PlaybackCurve R) := []
    for width in [ProbeGrid.probeWindow p, p.knobs.syncWin / 2].eraseDups do
      if let some (shift,margin) := playbackShift cfg p width then
        if let some plan ← playbackPrice cfg p c pi pairs τ width shift margin reserve then
          plans := (width,shift,plan) :: plans
    if let some (width,shift,row,alone,curve) := plans.minOn? (fun (_,_,_,_,curve) => curve.moment) then
      let sync (m : Float) := c.sync * ProbeBand.sync (ProbeGrid.base cfg p) m
      let price (m : Float) :=
        full + max 0 (targetTail + (sync m + latency + tracking) + (carried + skipCost) - repaid)
      let clock := sync curve.moment
      let moments (r : Fin R) :=
        ProbeGrid.initialEnergy cfg p r (curve.tests.map (·.deadline)) + curve.charges.get r
      let (lt, tr) := ProbeGrid.playbackCharges cfg p c pi pairs moments
      let total := full + max 0 (targetTail + (clock + lt + tr) + (carried + skipCost) - repaid)
      unless clock.isFinite && 0 ≤ clock && total.isFinite && full ≤ total &&
          curve.moment ≤ alone && (total ≤ price curve.moment || agrees total (price curve.moment)) &&
          agrees (speakerMean moments) curve.moment && (List.finRange R).all (fun r => 0 ≤ moments r) &&
          0 ≤ lt && (lt ≤ latency || agrees lt latency) && 0 ≤ tr && (tr ≤ tracking || agrees tr tracking) do
        throw (IO.userError "Invalid bound from playback timestamps")
      best := min upper total
      reportPlaybackExposure cfg p label pi pairs width row
      let deadlines := String.intercalate ", " (curve.tests.map fun t => fmtF (1000*t.deadline) 6)
      let margins := String.intercalate ", " (curve.tests.map fun t => fmtF t.margin 6)
      let slots := String.intercalate ", " (curve.tests.map fun t =>
        s!"{ProbeGrid.playbackSlots p t.deadline t.horizon}/{ProbeGrid.admissionSlots p t.deadline}")
      IO.println (s!"{label} playback clock shift {shift} frames interval {fmtF width 6} s margin {fmtF row.margin 6} s " ++
        s!"horizon {fmtF row.horizon 6} s failure logit {row.ceiling.map (fun h => fmtF h 6) |>.getD "uncapped"} " ++
        s!"single deadline ms {fmtF (1000*row.deadline) 6} mean gate ms {fmtF (1000*speakerMean row.gates.get) 6} retries {row.retries} " ++
        s!"route {fmtF (speakerMean row.route.get) 8} delay {fmtF (speakerMean row.delay.get) 8} " ++
        s!"RMS ms {fmtF (1000*Float.sqrt alone) 6} single U {fmtF (min upper (price alone)) 6}")
      IO.println s!"{label} playback margins s [{margins}] slots [{slots}]"
      IO.println (s!"{label} playback deadlines ms [{deadlines}] RMS ms {fmtF (1000*Float.sqrt curve.moment) 6} " ++
        s!"sync /s {fmtF clock 6} previous U {fmtF upper 6} saved /s {fmtF (upper-min upper (price curve.moment)) 6} " ++
        s!"from layers /s {fmtF (min upper (price alone) - min upper (price curve.moment)) 6} " ++
        s!"same deadlines without path credit U {fmtF (min upper (price (curve.moment+curve.pathSaving))) 6}")
      IO.println (s!"{label} playback timing /s latency {fmtF lt 6} from {fmtF latency 6} " ++
        s!"tracking {fmtF tr 6} from {fmtF tracking 6} " ++
        s!"previous U {fmtF (min upper (price curve.moment)) 6} saved /s {fmtF (min upper (price curve.moment) - best) 6}")
  let upper := best
  unless upper.isFinite && floor.isFinite && 0 ≤ floor && floor ≤ upper &&
      playbackRateCap c.missed rate ≤ upper do
    throw (IO.userError "Invalid Bellman comparison rates")
  IO.println (s!"{label} long-run Float comparison (coarse finiteness bound) U {fmtF upper 6} " ++
    s!"F {fmtCharge floor 12} U/F {ratio upper floor} gap cap {fmtF (upper-floor) 6} /s, " ++
    s!"2U/SilenceLower {ratio (2*upper) silenceLo}. No weights exclude silence with this U. " ++
    "No simulated oracle.")

/-- The tracking price at which this particular playback ties silence.
Hold all four other prices fixed. A negative crossing means that even
free tracking cannot pay for the other costs. -/
private def trackingTie (c : CostVec Float) (w : EvalWeights Float) (slots : Float) :
    Option Float :=
  if c.tracking > 0 then
    some ((w.missed * slots - c.weightedSum {w with tracking := 0}) / c.tracking)
  else none

/-- Miss price above which this playback beats silence. Both sides
pay for misses, including skipped source frames on resumption. If
playback saves no misses, raising their price cannot help it win. -/
private def missedTie (c : CostVec Float) (w : EvalWeights Float) (slots pending : Float) :
    Option Float :=
  if slots > c.missed then
    some ((c.weightedSum {w with missed := 0} + pending * w.roughness) / (slots - c.missed))
  else none

private def selectedPrices (name : String) (o : Options := {}) : Except String (EvalWeights Float) := do
  if let some w := o.scoreWeights then return w
  if let some w := o.weights then
    if name == "Custom" then return w
  let [entry] ← selectedProfiles {profile := some name}
    | throw s!"Expected a single objective for {name}"
  return entry.weights

/-- Report raw per-seed results before any importance weighting. Prices
here do not affect the controller or its forecasts. -/
private def reportPlayback (label objective : String) (seed : Nat) (w : EvalWeights Float)
    (t : Trial) (pending : Float) : IO Unit := do
  let c := t.result.costs
  let paid := c.weightedSum w
  let silence := w.missed * t.silenceRate
  unless paid.isFinite && silence.isFinite && (paid + pending*w.roughness).isFinite do
    throw (IO.userError s!"Non-finite playback price for {objective}, seed {seed}")
  let ms (d : Option Float) := (d.map fun x => fmtF (1000*x) 6).getD "n/a"
  let coverage := t.result.coverage
  let latency := if coverage > 0 then some (c.latency / coverage) else none
  let tie := ((trackingTie c w t.silenceRate).map fun x => fmtF x 6).getD "n/a"
  let miss (extra : Float) :=
    ((missedTie c w t.silenceRate extra).map fun x => fmtCharge x 9).getD "n/a"
  let a := t.transit
  IO.println (s!"Playback {label} seed={seed} objective={objective} loss={fmtF paid 6} " ++
    s!"silence={fmtF silence 6} saving={fmtF (silence-paid) 6} muted={fmtF t.result.muted 6} " ++
    s!"slots={fmtF t.silenceRate 6} missed={fmtF c.missed 6} coverage={fmtF coverage 8} " ++
    s!"playedLatencyMs={ms latency} trackingMs2={fmtF (1e6*c.tracking) 6} trackingTie={tie} " ++
    s!"wireMedianMs={ms a.median} wireP95Ms={ms a.p95} wireLost={a.lost}/{a.delivered+a.lost} " ++
    s!"pendingCharge={fmtCharge (pending*w.roughness) 12} missedTie={miss 0} " ++
    s!"missedTieWithPending={miss pending}")

/-- Reconcile the recorded group score with the saving contributed by
each speaker before synchronization. Holding all messages and decisions
fixed, each positive saving is also a witness against total silence. -/
private def reportSpeakers (label objective : String) (seed count : Nat) (c : EvalWeights Float)
    (t : Trial) (pending : Float) : IO Unit := do
  unless count > 0 && t.accounts.length == count &&
      (t.accounts.map SpeakerAccount.pending).sum == t.result.pending do
    throw (IO.userError "Incomplete per-speaker playback accounting")
  let n := count.toFloat
  let tail := if t.result.pending == 0 then 0 else pending * n / t.result.pending.toFloat
  let sync := c.sync * t.result.costs.sync
  let silence := c.missed * t.silenceRate
  let mut saved := 0.0
  for (a,i) in t.accounts.zipIdx do
    let unresolved := tail * a.pending.toFloat
    let tie := ((missedTie a.costs c a.slots unresolved).map fun x => fmtCharge x 9).getD "n/a"
    let gain := a.saving c tail
    let timing := c.latency * a.costs.latency + c.tracking * a.costs.tracking
    let speed := c.roughness * (a.costs.roughness + unresolved)
    unless a.costs.sync == 0 && gain.isFinite do throw (IO.userError "Invalid individual charge")
    saved := saved + gain
    IO.println (s!"SpeakerSaving {label} seed={seed} objective={objective} speaker={i} " ++
      s!"coverage={fmtF a.coverage 8} savedMisses={fmtF (a.slots-a.costs.missed) 6} " ++
      s!"timing={fmtF timing 6} roughnessWithPending={fmtCharge speed 9} " ++
      s!"saving={fmtF gain 6} missedTieWithPending={tie} " ++
      s!"onlySpeakerLoss={fmtF (silence-gain/n) 6}")
  let charge := t.result.costs.weightedSum c + c.roughness * pending
  let balance := saved/n - sync
  IO.println (s!"GroupSaving {label} seed={seed} objective={objective} " ++
    s!"meanSpeakerSaving={fmtF (saved/n) 6} sync={fmtF sync 6} " ++
    s!"saving={fmtF balance 6} residual={fmtF (balance - (silence-charge)) 12}")

/-- One diagnostic per seed, using the comparison prices even when
only a different controller setting is run. Sum before taking ratios. -/
private def reportFullTiming (objective : String) (seed : Nat) (c : EvalWeights Float)
    (seconds : Float) (xs : List FullTiming) : IO Unit := do
  if xs.isEmpty then return
  let ratio (a b : Float) := if b > 0 then fmtCharge (a/b) 9 else "n/a"
  let report (speaker : String) (ys : List FullTiming) := do
    let norm := seconds * ys.length.toFloat
    let slots := (ys.map FullTiming.slots).sum.toFloat
    let total := (ys.map FullTiming.requested).sum
    IO.println (s!"FullTiming {objective} seed={seed} speaker={speaker} " ++
      s!"freeDelay={(fmtCharge ((ys.map FullTiming.unconstrained).sum/norm) 9)} " ++
      s!"earliest={fmtCharge (total/norm) 9} silence={fmtCharge (slots*c.missed/norm) 9} " ++
      s!"missedTie={ratio total slots} " ++
      s!"atLeastOneMiss={ratio (ys.map FullTiming.expensive).sum (ys.map FullTiming.duration).sum}")
  for (x,i) in xs.zipIdx do report (toString i) [x]
  report "all" xs

/-- Separation is defined only for pairs that rendered a common frame. -/
private def reportQuality (label : String) (seed n : Nat) (duration : Float) (m : Measured) : IO Unit := do
  let separation := ((m.pairRms n duration).map fun x => fmtF (1000*x) 9).getD "n/a"
  IO.println (s!"Quality {label} seed={seed} pairSeconds={fmtF m.pairSeconds 9} " ++
    s!"pairRmsMs={separation} pairPeakMs={if m.pairSeconds > 0 then fmtF (1000*m.maxSeparation) 9 else "n/a"}")

/-- Only the cell can be queried by the decision. Price the result on
the held worlds using both the bounded label and all five raw costs. -/
structure EpochSample where
  cell : Experience.Cell
  weight : Float
  mark : Float
  gain : Float
  changed : Bool

def reportEpochFit (label : String) (train test : List EpochSample) : IO Unit := do
  if train.isEmpty || test.isEmpty then return
  let table := Experience.fit (train.map fun x => (x.cell, x.weight * x.mark))
  let selected (x : EpochSample) := table.choose x.cell
  let avg (f : EpochSample → Float) := summarizeSamples (test.map fun x => x.weight * f x) 0
  let mut empiricalPrice := 0.0
  for k in [(false,false),(false,true),(true,false),(true,true)] do
    let count := fun (xs : List EpochSample) => (xs.filter fun x => x.cell == k).length
    unless (table.read k).isFinite do throw (IO.userError "Nonfinite buffer training price")
    -- Evaluate the formula on the finite training distribution.
    -- Keep zero contributions from all worlds outside this cell.
    let m := table.read k / train.length.toFloat
    let v := (train.map fun x =>
      square ((if x.cell == k then x.weight*x.mark else 0) - m)).sum / train.length.toFloat
    let price := Experience.signPrice m v train.length
    empiricalPrice := empiricalPrice + price
    unless v.isFinite && empiricalPrice.isFinite do throw (IO.userError "Nonfinite sign price")
    IO.println (s!"EpochCell {label} flow={k.1} review={k.2} train={count train} test={count test} " ++
      s!"sum={table.read k} take={table.choose k} " ++
      s!"empiricalMean={m} empiricalVariance={v} empiricalSignPrice={price} " ++
      s!"heldContribution={avg fun x => if x.cell == k then x.mark else 0}")
  IO.println (s!"EpochFit {label} train={train.length} test={test.length} " ++
    s!"changed={(test.filter fun x => x.changed && selected x).length} " ++
    s!"marked={avg fun x => if selected x then x.mark else 0} " ++
    s!"gain={avg fun x => if selected x then x.gain else 0} " ++
    s!"review={avg fun x => if x.cell.2 then x.gain else 0} " ++
    s!"positivePart={avg fun x => max 0 x.gain} empiricalSignPrice={empiricalPrice}")
  IO.println "  Empirical sign prices use the training distribution. They do not certify population error."

/-- A hindsight comparison among single changes. Clip both complete
scores before limiting the gain to one round of exposure. The bounds
on the peak include pending changes of speed on either trajectory. -/
private def reportWaiting (label : String) (seed first : Nat)
    (cap exposure miss : Float) (w : EvalWeights Float) (pending : Trial → Float)
    (t : Trial) : IO Unit := do
  let base := t.result.costs.weightedSum w
  let charge (result : Measured) := w.roughness * pending {t with result}
  let price (x y : Float) := Experience.mark exposure miss (clippedDifference cap x y)
  let outcomes := (t.continuation :: t.laterReplays).map fun choice =>
    match choice with
    | none => (0,0,0)
    | some u =>
      let alt := u.costs.weightedSum w
      (price base alt, price base (alt + charge u), price (base + charge t.result) alt)
  let marks := outcomes.map Prod.fst
  let (peak,xs) := waitPrices marks
  let low := (outcomes.map (·.2.1)).foldl max 0
  let high := (outcomes.map (·.2.2)).foldl max 0
  unless checkWaitPrices marks peak xs && low ≤ peak && peak ≤ high && high.isFinite do
    throw (IO.userError s!"Inconsistent waiting prices at seed {seed}")
  for ((x,y),j) in (marks.zip xs).zipIdx first do
    IO.println (s!"EpochWait {label} seed={seed} epoch={j} mark={x} " ++
      s!"overlap={x-y} incremental={y}")
  IO.println (s!"WaitPrice {label} seed={seed} first={first} last={first+t.laterReplays.length} " ++
    s!"separate={(marks.map (max 0)).sum} peak={peak} low={low} high={high} " ++
    s!"perSpeakerSec=true hindsight=true")

/-- Signed paired differences. A missed commitment and an identical
proposal each contribute zero. Keep all draws and use the controller's
own five prices, even when the ordinary playback is also repriced. -/
private def reportDecision (label : String) (request : PriceRequest) (seed : Nat)
    (rate roundDuration : Float) (score : Window) (w : EvalWeights Float)
    (pending : Trial → Float) (ts : List Trial) : IO Unit := do
  let diff (t : Trial) := match t.continuation with
    | none => CostVec.zero
    | some alt => t.result.costs.add (alt.costs.scale (-1))
  let gain (t : Trial) := (diff t).weightedSum w
  let mean := summarizeShifted ts 0
  let cap := playbackRateCap w.missed rate
  let clipped (t : Trial) := match t.continuation with
    | none => 0
    | some alt => clippedDifference cap (t.result.costs.weightedSum w) (alt.costs.weightedSum w)
  let exposure := roundDuration / (score.stop - score.warm)
  let reviewPayment (t : Trial) : Float × Float :=
    match t.visit with
    | some ⟨_, _, .levels _ _ pred _ review⟩ =>
      -- Both terms use the units of the entire scored window.
      let credit := exposure * review.credit (w.missed*rate) pred
      (credit, reviewResidual (review.gain pred) credit (clipped t))
    | _ => (0,0)
  let lo (t : Trial) := match t.continuation with
    | none => 0
    | some alt => gain t - w.roughness * pending {t with result := alt}
  let hi (t : Trial) := if t.continuation.isSome then gain t + w.roughness * pending t else 0
  let (tag,what) := match request with
    | .epoch n => ("EpochPrice",s!"epoch={n}")
    | .rise n => ("RisePrice",s!"epoch={n}")
    | .higher n j => ("HigherPrice",s!"epoch={n} grid={j}")
    | .admission b r => ("AdmissionPrice",s!"handover={b} speaker={r}")
  for (t,i) in ts.zipIdx do
    let info := match t.visit with
      | none => "commit=false"
      | some v =>
        let duration := score.stop - score.warm
        let gaps : List OutputGaps := if t.continuation.isSome then t.continuationGaps else t.gaps
        let alt := t.continuation.getD t.result
        let rms := ((alt.pairRms gaps.length duration).map (fun x => fmtF (1000*x) 9)).getD "n/a"
        let misses := (gaps.map fun g : OutputGaps => g.muted + g.skipped).sum
        let slots := (gaps.map OutputGaps.slots).sum
        let pct := if slots == 0 then "n/a" else fmtF (100 * misses.toFloat / slots.toFloat) 8
        let alternative :=
          s!"altClean={gaps.all OutputGaps.uninterrupted} " ++
            s!"altMissed={misses} altMissedPct={pct} altLongestSlots={(gaps.map OutputGaps.longest).foldl max 0} " ++
            s!"altUndelivered={(gaps.map fun g : OutputGaps => g.causes.delivery).sum} altLate={(gaps.map OutputGaps.late).sum} " ++
            s!"altTiming={(gaps.map fun g : OutputGaps => g.causes.timing).sum} altSkipped={(gaps.map OutputGaps.skipped).sum} " ++
            s!"altPairSeconds={alt.pairSeconds} altPairRmsMs={rms}"
        let choice := match v.decision with
          | .higher issued proposed pred =>
            s!"{alternative} issued={issued} proposed={proposed} predictedPerSpeakerSec={pred}"
          | .rise issued proposed room step linear quadratic pred audit =>
            -- The solver prices the renewal tail to infinity. Also
            -- intersect each predicted round with the actual score
            -- window so the discarded tail is visible separately.
            let overlap := max 0 (min score.stop (v.atT+roundDuration) - max score.warm v.atT)
            let billed := min (rate*w.missed) pred
            let q := audit.additional / (1+audit.additional)
            let exposure := overlap/duration
            let later := holdExposure score v.atT roundDuration q
            let finite := exposure*audit.move + later*audit.held
            let first := exposure*audit.firstMove + later*audit.firstHeld
            let extra := (exposure/2+later)*step
            s!"exposure={overlap/duration} estimatedGainPerSec={billed*overlap/duration} " ++
              s!"laterExposure={later} extraRounds={audit.additional} finiteGain={finite} " ++
              s!"moveGain={audit.move} heldGain={audit.held} firstMs={1000*audit.firstStep} " ++
              s!"firstFiniteGain={first} firstLatency={w.latency*(exposure/2+later)*audit.firstStep} " ++
              s!"forecastExtraMs={1000*extra} commandExtraMs={1000*t.extraCommandSeconds} " ++
              s!"{alternative} issued={issued} proposed={proposed} roomMs={1000*room} riseMs={1000*step} " ++
              s!"linear={linear} quadratic={quadratic} predictedPerSpeakerSec={pred}"
          | .levels issued proposed pred margin review =>
            let (credit, signed) := reviewPayment t
            let upper := max 0 (clipped t - credit)
            let selected := if 0 < review.gain pred then clipped t else 0
            let regret := max 0 (clipped t) - selected
            let m := w.missed * rate
            let ceiling := reviewCeiling review m pred
            let receipt := match t.receipt with
              | none => "receiptGain=unresolved"
              | some (g,adjusted) =>
                let best := reviewCeiling review m g
                let residual := max 0 (clipped t - exposure * max 0 best)
                let packet := s!"receiptGain={g} receiptReview={reviewSignal review m g} " ++
                  s!"receiptCeiling={best} minReviewShortfallPerSec={residual}"
                match adjusted with
                | none => packet ++ " callbackGain=unresolved"
                | some x =>
                  let top := reviewCeiling review m x.gain
                  let gap := max 0 (clipped t - exposure * max 0 top)
                  packet ++ s!" {x.report} callbackReview={reviewSignal review m x.gain} " ++
                    s!"callbackCeiling={top} minCallbackShortfallPerSec={gap}"
            s!"{alternative} issued={issued} proposed={proposed} predictedPerSpeakerSec={pred} " ++
              s!"marginPerSpeakerSec={margin} reviewFlow={review.flow} reviewSurvival={review.survive} " ++
              s!"reviewGain={review.gain pred} reviewCreditPerSec={credit} " ++
              s!"reviewShortfallPerSec={upper} reviewSelectedPerSec={selected} reviewRegretPerSec={regret} " ++
              s!"reviewSignedPerSec={signed} forecastCeiling={ceiling} {receipt}"
          | .admission ready radius margin upper interval error =>
            let d := diff t
            s!"ready={ready} radiusMs={1000*radius} marginPerSpeakerSec={margin} " ++
              s!"proxySwitchUpperPerSpeakerSec={upper} intervalMs={1000*interval} " ++
              s!"offsetErrorMs={1000*error} gainSync={w.sync*d.sync} gainLatency={w.latency*d.latency} " ++
              s!"gainTracking={w.tracking*d.tracking} gainRoughness={w.roughness*d.roughness} " ++
              s!"gainMissed={w.missed*d.missed} {alternative}"
        s!"commit=true block={v.block} time={v.atT} {choice}"
    unless (lo t).isFinite && (hi t).isFinite && lo t ≤ gain t && gain t ≤ hi t &&
        cap.isFinite && (clipped t).abs ≤ cap do
      throw (IO.userError s!"Invalid continuation prices at seed {seed+i}")
    let alt := t.continuation.getD t.result
    IO.println (s!"{tag} {label} seed={seed+i} {what} {info} changed={t.continuation.isSome} " ++
      s!"mutedSavedPerSec={t.result.muted-alt.muted} skippedSavedPerSec={t.result.skipped-alt.skipped} " ++
      s!"gainPerSec={gain t} low={lo t} high={hi t} clipped={clipped t}")
  IO.println (s!"{label} one sender decision {what}, changed " ++
    s!"{(ts.filter (·.continuation.isSome)).length}/{ts.length}. Positive favors the proposal. " ++
    s!"Paired gain /s {mean gain}, allowing for pending roughness {mean lo} to {mean hi}.")
  IO.println s!"  observed paired gain /s after clipping each cost at {cap} is {mean clipped}"
  if let .epoch _ := request then
    let samples := ts.map fun t =>
      let k := match t.visit with
        | some ⟨_, _, .levels _ _ pred _ v⟩ => Experience.cell v.flow (v.gain pred)
        | _ => (false,false)
      EpochSample.mk k t.weight (Experience.mark exposure (w.missed*rate) (clipped t))
        (gain t) t.continuation.isSome
    -- Fit once, then freeze before scoring the remaining whole worlds.
    let split := samples.length / 2
    reportEpochFit label (samples.take split) (samples.drop split)
    IO.println (s!"  review credit /s {mean fun t => (reviewPayment t).1}, " ++
      s!"signed residual /s {mean fun t => (reviewPayment t).2} before clipping the mean")
  IO.println (s!"  weighted gain /s sync {mean fun t => w.sync * (diff t).sync} " ++
    s!"latency {mean fun t => w.latency * (diff t).latency} tracking {mean fun t => w.tracking * (diff t).tracking} " ++
    s!"roughness {mean fun t => w.roughness * (diff t).roughness} missed {mean fun t => w.missed * (diff t).missed}")

/-- Keep the first-cover clock error and the commands on one history.
A remote above a clipped cutoff is paid in full. Below it the old
fraction is exact because wireFraction uses the cutoff only for that test. -/
private def reportClockBalance (label : String) (seed : Nat) (cfg : AlgConfig (Fin H) R Float)
    (p : DerivedParams Float) (t : Trial) (w : Window) (pairs : Nat) : IO Unit := do
  let deadlines := probeDeadlines p cfg.blockDur pairs
  let some top := deadlines.getLast? | return
  let quota := RequestBuffer.quota cfg.rate cfg.capBlock
  let unitCost := p.weights.missed / ((max 1 R).toFloat * (w.stop-w.warm))
  let clock := p.weights.sync * ProbeBand.receiverPart (clockSplit cfg p).1 t.result.sharedClock.1
  let price := p.weights.sync * ProbeBand.receiverPart (clockSplit cfg p).1 1
  let overrun := price * t.result.sharedClock.2
  let slow := cfg.rate / Float.exp maxClockLogRateK
  unless t.gaps.length == R do throw (IO.userError "Missing speaker in the clock balance")
  let le (x y : Float) := decide (x ≤ y) || agrees x y
  let (a,b,rms) := readingSplit cfg p
  let (allSpread,delay,track) := t.result.readout
  let spread := t.result.refinedSpread
  let oldSync := (Readout.readingCharges p.weights a b t.result.sharedSpread delay track).1
  let (sync,latency,tracking) := Readout.readingCharges p.weights a b spread delay track
  let separate := sync + latency + tracking
  let reading := t.result.jointReading
  let fixed := Readout.deviceCharge p.weights a b rms
  -- Young's inequality applies even to a single window's three moments.
  -- The device RMS allowance itself is a population bound.
  let (s,l,v) := Readout.charges p.weights (square rms) spread delay track
  unless [sync,latency,tracking,fixed,reading].all (fun x => x.isFinite && 0 ≤ x) &&
      le spread t.result.sharedSpread && le t.result.sharedSpread allSpread &&
      t.result.adjustedError.isFinite && le (s+l+v) (fixed+separate) && le reading separate do
    throw (IO.userError "Invalid split of receiver timing prices")
  IO.println (s!"ClockMidpoint {label} seed={seed} originalMs2={fmtF (1e6*t.result.pairParts.2.1) 9} " ++
    s!"adjustedMs2={fmtF (1e6*t.result.adjustedError) 9} oldSync={fmtF oldSync 9} newSync={fmtF sync 9}")
  IO.println (s!"ReadingPrice {label} seed={seed} sync={fmtF sync 9} latency={fmtF latency 9} " ++
    s!"tracking={fmtF tracking 9} total={fmtF separate 9}")
  IO.println (s!"JointReading {label} seed={seed} separate={fmtF separate 9} " ++
    s!"combined={fmtF reading 9} reduction={fmtF (separate-reading) 9}")
  let request := t.result.requestReading
  let (err,cross,total) := t.result.requestParts
  IO.println (s!"RequestReading {label} seed={seed} controlMs2={fmtF (1e6*t.result.pairParts.1) 9} " ++
    s!"estimationMs2={fmtF (1e6*err) 9} interactionMs2={fmtF (1e6*cross) 9} " ++
    s!"spreadMs2={fmtF (1e6*total) 9} previous={fmtF reading 9} combined={fmtF request 9}")
  for d in deadlines.filter (fun d => top / 2 ≤ d) do
    for i in [:pairs+1] do
      let mut full := 0
      let mut demand := 0
      let mut funds := 0.0
      let mut heard := 0
      let mut gainShort := 0.0
      let mut gainFull := 0.0
      let mut matched := 0.0
      let mut intervalGain := 0.0
      let mut spreadSlots := 0.0
      let mut remaining := 0.0
      let mut boundary := 0.0
      let mut unpaid := 0
      let mut checkDemand := 0
      let mut checkFunds := 0.0
      let mut funded := 0.0
      for g in t.gaps, j in List.finRange R do
        let a := g.checked.service
        let r := a.receipts
        let paid := r.route.any fun (cut,rtt) => decide (probeCut cut d (pairs+1) i < rtt)
        let b := r.direct
        let lost := cfg.capBlock * (b.blocks - b.original)
        let idle := a.buffer.selected - a.buffer.stale - a.selectedForced
        let wire := lost.toFloat + cfg.capBlock.toFloat * b.onTimeShare
        let cap := RequestBuffer.afterProbes paid quota b.blocks a.forced lost idle a.buffer.stale
        let owed := cap + b.blocks * (cfg.capBlock-quota)
        let source := cfg.capBlock*b.blocks
        let h := RequestBuffer.crossingSlots p.knobs.speedBound g.heardFrames
        let value (intervals : Nat) := RequestBuffer.matchedSlots p.knobs.speedBound
          g.heardFrames a.forced intervals quota b.blocks cap
        let count := value a.certified
        intervalGain := intervalGain + (count - value 0)
        let fresh := a.buffer.selected - a.buffer.stale
        let optimistic := RequestBuffer.afterProbes paid quota b.blocks a.possible lost
          (fresh - a.selectedPossible) a.buffer.stale
        spreadSlots := spreadSlots + ((a.possible + cap).toFloat - (count + optimistic.toFloat))
        remaining := remaining + ((max g.slots source).toFloat - max a.certified.toFloat h)
        let net := owed.toFloat - count - (if paid then source.toFloat else wire)
        matched := matched + net
        unless cap ≤ b.blocks * quota && owed ≤ source && le a.forced.toFloat count do
          throw (IO.userError "Invalid service demand or matched command count")
        -- A first crossing during the drain may require commands after
        -- the window. Only charge the excess that this comparison uses.
        boundary := boundary + max 0 (count - a.issued.toFloat)
        if paid then
          full := full + 1
          heard := heard + g.heardFrames
          funded := funded + ProbeGrid.pathFunding cfg p j price * g.heardFrames.toFloat / slow
          gainFull := gainFull + max 0 (-net - h)
        else
          unless !r.coveredRoute do throw (IO.userError "Clipping lost a previously paid route")
          demand := demand + owed
          funds := funds + (a.forced.toFloat + wire)
          gainShort := gainShort + (count - a.forced.toFloat)
          unpaid := unpaid + idle + b.blocks * (cfg.capBlock-quota)
        -- Independent check against the commands issued by the controller.
        checkDemand := checkDemand + RequestBuffer.afterProbes paid quota b.blocks a.issued lost
          a.buffer.freshIdle a.buffer.stale + b.blocks * (cfg.capBlock-quota)
        checkFunds := checkFunds + a.issued.toFloat +
          (if paid then (cfg.capBlock*b.blocks).toFloat else wire)
      let previous := unitCost * RequestBuffer.crossingSlots p.knobs.speedBound heard
      let gain := unitCost * (gainShort + gainFull)
      let credit := previous + gain
      let service := unitCost * (demand.toFloat - funds)
      let actual := unitCost * (checkDemand.toFloat - checkFunds)
      let edge := unitCost * boundary
      let width := unitCost * max 0 spreadSlots
      let limit := unitCost * max 0 remaining
      unless le width limit && le (service-credit) (actual+width) && le 0 intervalGain do
        throw (IO.userError "Interval credit or service error exceeded its allowance")
      let due := ProbeBand.shortfall service clock credit
      let spare := ProbeBand.shortfall credit 0 (service+clock)
      let loose := unitCost * unpaid.toFloat + max 0 (clock-previous)
      unless [clock,credit,due,spare,loose,edge,gain].all (fun x => x.isFinite && 0 ≤ x) &&
          agrees (service-credit) (unitCost*matched) &&
          due*spare == 0 && le due loose && le (actual+credit) (service+edge) &&
          agrees (due+credit) (spare+service+clock) do
        throw (IO.userError "Clipped wire and clock payments do not reconcile")
      IO.println (s!"ClockBalance {label} seed={seed} deadlineMs={fmtF (1000*d) 6} gate={i+1}/{pairs+1} " ++
        s!"full={full} heard={heard} shortNet={fmtF service 6} clock={fmtF clock 6} " ++
        s!"credit={fmtF credit 6} due={fmtF due 6} spare={fmtF spare 6} " ++
        s!"loose={fmtF loose 6} boundary={fmtF edge 6} " ++
        s!"gainShort={fmtF (unitCost*gainShort) 6} gainFull={fmtF (unitCost*gainFull) 6} " ++
        s!"intervalGain={fmtF (unitCost*intervalGain) 6} width={fmtF width 6} limit={fmtF limit 6}")
      let spent := funded / ((max 1 R).toFloat * (w.stop-w.warm))
      let unusedCredit := max 0 (previous - spent)
      let due := ProbeBand.shortfall service (overrun+spent) credit
      let spare := ProbeBand.shortfall credit 0 (service+overrun+spent)
      let loose := unitCost * unpaid.toFloat + max 0 (overrun-unusedCredit)
      unless [spent,overrun,due,spare].all (fun x => x.isFinite && 0 ≤ x) &&
          le spent previous && le overrun clock && le due loose &&
          agrees (due+credit) (spare+service+overrun+spent) do
        throw (IO.userError "Unfunded propagation or duplicate first-crossing credit")
      IO.println (s!"PathBalance {label} seed={seed} deadlineMs={fmtF (1000*d) 6} gate={i+1}/{pairs+1} " ++
        s!"spent={fmtF spent 6} overrun={fmtF overrun 6} due={fmtF due 6} " ++
        s!"spare={fmtF spare 6} loose={fmtF loose 6}")
      let due := ProbeBand.shortfall service reading credit
      let spare := ProbeBand.shortfall credit 0 (service+reading)
      let loose := unitCost * unpaid.toFloat + max 0 (reading-previous)
      unless [due,spare,loose].all (fun x => x.isFinite && 0 ≤ x) &&
          due*spare == 0 && le due loose && agrees (due+credit) (spare+service+reading) do
        throw (IO.userError "Receiver estimates and service credits do not reconcile")
      IO.println (s!"ReadingBalance {label} seed={seed} deadlineMs={fmtF (1000*d) 6} gate={i+1}/{pairs+1} " ++
        s!"due={fmtF due 6} spare={fmtF spare 6} loose={fmtF loose 6}")
      let owed := ProbeBand.shortfall service request credit
      let left := ProbeBand.shortfall credit 0 (service+request)
      unless le owed due && le spare left && owed*left == 0 &&
          agrees (owed+credit) (left+service+request) do
        throw (IO.userError "The request-time price worsened the joint balance")
      IO.println (s!"RequestBalance {label} seed={seed} deadlineMs={fmtF (1000*d) 6} gate={i+1}/{pairs+1} " ++
        s!"due={fmtF owed 6} spare={fmtF left 6}")

/-- Measure the room total on a single draw. Take the positive part
before any average across draws. A warm window counts only its own
source prefix increment, even for requests for older audio. -/
private def reportDeadlineBalance (label : String) (seed : Nat) (cfg : AlgConfig (Fin H) R Float)
    (params : DerivedParams Float) (t : Trial) (w : Window) : IO Unit := do
  let size := cfg.capBlock
  let missed := params.weights.missed
  let slots := (t.gaps.map OutputGaps.slots).sum
  let issued := (t.gaps.map fun g => g.checked.service.issued).sum
  let frames := size * (t.gaps.map fun g => g.checked.service.receipts.direct.blocks).sum
  let timely := size * (t.gaps.map fun g => g.checked.service.receipts.direct.original).sum
  let late := frames - timely
  let unseen := (t.gaps.map fun g => min g.slots g.unseenPrefix).sum
  let charged := (t.gaps.map fun g => g.checked.service.claims.remaining.charged).sum
  let previous := unseen + (t.gaps.map fun g =>
    let left := g.checked.service.claims.remaining
    left.excess + left.outside).sum
  let opened := slots - (issued + charged + previous)
  let output := deadlineDeficit slots issued opened late
  let supply := deadlineDeficit frames issued opened late
  let scale := (max 1 t.gaps.length).toFloat * (w.stop-w.warm)
  let price (n : Nat) := missed * n.toFloat / scale
  unless issued + opened + charged + previous == slots && timely ≤ frames &&
      output == previous + charged - late && supply == timely - (issued + opened) &&
      (w.warm != 0 || charged ≤ late) && (price output).isFinite && (price supply).isFinite do
    throw (IO.userError "Inconsistent command, rise and original deadline counts")
  IO.println (s!"DeadlineBalance {label} seed={seed} slots={slots} issued={issued} opened={opened} " ++
    s!"frames={frames} late={late} charged={charged} previous={previous} unseen={unseen} " ++
    s!"output={output} supply={supply} outputCostPerSec={fmtF (price output) 9} " ++
    s!"supplyCostPerSec={fmtF (price supply) 9}")
  let used := size.toFloat * (t.gaps.map fun g => g.checked.service.receipts.direct.onTimeShare).sum
  let left (n : Nat) := max 0 (n.toFloat - used)
  let cost (n : Nat) := missed * left n / scale
  unless used.isFinite && 0 ≤ used && used ≤ timely.toFloat &&
      cost supply ≤ price supply && cost output ≤ price output do
    throw (IO.userError "Fractional allowance exceeded the on-time block count")
  IO.println (s!"WireBalance {label} seed={seed} onTimeAllowance={fmtF used 6} " ++
    s!"output={fmtF (left output) 6} supply={fmtF (left supply) 6} " ++
    s!"outputCostPerSec={fmtF (cost output) 9} supplyCostPerSec={fmtF (cost supply) 9}")
  let ratio := (clockSplit cfg params).1
  let clock := params.weights.sync * ProbeBand.receiverPart ratio t.result.sharedClock.1
  let earned := price (issued + opened + late) + missed * used / scale
  let joint (n : Nat) := ProbeBand.shortfall (price n) clock earned
  let check (n deficit : Nat) :=
    let q := joint n
    let separate := clock + cost deficit
    q.isFinite && 0 ≤ q && (q ≤ separate || agrees q separate) &&
      (cost deficit ≤ q || agrees q (cost deficit)) &&
      agrees (ProbeBand.shortfall (price n) 0 earned) (cost deficit)
  unless clock.isFinite && 0 ≤ clock && check slots output && check frames supply do
    throw (IO.userError "Inconsistent joint clock and delivery charges")
  IO.println (s!"ClockBalance {label} seed={seed} clockPerSec={fmtF clock 9} " ++
    s!"creditPerSec={fmtF earned 9} outputCostPerSec={fmtF (joint slots) 9} " ++
    s!"supplyCostPerSec={fmtF (joint frames) 9}")
  let idle := (t.gaps.map fun g => g.checked.service.buffer.idle).sum
  let buffered := (t.gaps.map fun g => g.checked.service.buffer.available).sum
  let closed := (t.gaps.map fun g => g.checked.service.buffer.closed).sum
  let selected := (t.gaps.map fun g => g.checked.service.buffer.selected).sum
  let confirmed := (t.gaps.map fun g => g.checked.service.buffer.confirmed).sum
  let stale := (t.gaps.map fun g => g.checked.service.buffer.stale).sum
  let freshIdle := (t.gaps.map fun g => g.checked.service.buffer.freshIdle).sum
  let remaining := ProbeBand.shortfall (price (stale+freshIdle)) clock (price opened + missed * used / scale)
  unless confirmed + stale ≤ selected && selected ≤ buffered && stale + freshIdle ≤ idle do
    throw (IO.userError "Invalid receiver clock or quota balance")
  unless closed + buffered ≤ slots && idle ≤ buffered && buffered - idle ≤ issued &&
      remaining.isFinite && 0 ≤ remaining do
    throw (IO.userError "Invalid receiver cache balance")
  IO.println (s!"BufferBalance {label} seed={seed} available={buffered} idle={idle} " ++
    s!"closed={closed} selected={selected} confirmed={confirmed} stale={stale} freshIdle={freshIdle} " ++
    s!"removed={idle-(stale+freshIdle)} jointCostPerSec={fmtF remaining 9}")

  -- Keep timing, commands and delivery credits on this same horizon.
  let quota := RequestBuffer.quota cfg.rate size
  let mut capped := 0
  let mut split := 0
  let mut above := 0
  let mut onShort := 0
  let mut forced := 0
  let mut fromCone := 0
  let mut coneDemand := 0
  let (period,step) := serviceWindow cfg.rate params
  let mut localCount := 0
  let mut extraCandidates := 0
  let mut confirmedCount := 0
  let mut confirmedDemand := 0
  let mut pendingCandidates := 0
  let mut localDemand := 0
  let mut localLost := 0
  let mut opening := 0.0
  let mut adjustment := 0.0
  let mut possible := 0
  let mut pessimistic := 0
  let mut optimistic := 0
  let mut unconfirmed := 0
  for g in t.gaps do
    let a := g.checked.service
    let b := a.buffer
    let d := a.receipts.direct
    let full := a.receipts.coveredRoute
    let lost := size * (d.blocks - d.original)
    let target := RequestBuffer.demand quota d.blocks a.issued lost (b.freshIdle + b.stale)
    let reduced := RequestBuffer.afterProbes full quota d.blocks a.issued lost b.freshIdle b.stale
    unless reduced ≤ target && target ≤ quota*d.blocks &&
        (if full then reduced == target else target ≤ reduced + b.stale) do
      throw (IO.userError "Inconsistent per-speaker demand or stale charge")
    let fresh := b.selected - b.stale
    unless a.forced ≤ a.issued && a.issued ≤ a.possible &&
        a.selectedForced + b.freshIdle ≤ fresh && fresh ≤ a.selectedPossible + b.freshIdle &&
        a.selectedPossible ≤ fresh do
      throw (IO.userError "Issued playback lies outside the input bounds")
    let demand (n selectedPlays : Nat) :=
      RequestBuffer.afterProbes full quota d.blocks n lost (fresh - selectedPlays) b.stale
    fromCone := fromCone + a.fromCone
    coneDemand := coneDemand + demand a.fromCone a.selectedCone
    let allowance := a.windowOpening + a.windowCharge
    let correction := min a.windowCount.toFloat (allowance / step)
    unless step > 0 && allowance.isFinite && a.windowLost ≤ a.pendingCandidates &&
        a.pendingCandidates.toFloat ≤ correction && a.fromCone ≤ a.confirmedCount &&
        a.confirmedCount ≤ a.issued && a.confirmedSelected ≤ fresh &&
        a.windowCount ≤ a.confirmedCount + a.pendingCandidates &&
        a.extraCandidates ≤ a.windowCount && a.windowSelected ≤ fresh do
      throw (IO.userError "Insufficient allowance for discarded offer history")
    extraCandidates := extraCandidates + a.extraCandidates
    confirmedCount := confirmedCount + a.confirmedCount
    confirmedDemand := confirmedDemand + demand a.confirmedCount a.confirmedSelected
    pendingCandidates := pendingCandidates + a.pendingCandidates
    localCount := localCount + a.windowCount
    localDemand := localDemand + demand a.windowCount a.windowSelected
    localLost := localLost + a.windowLost
    opening := opening + a.windowOpening / step
    adjustment := adjustment + correction
    forced := forced + a.forced
    possible := possible + a.possible
    pessimistic := pessimistic + demand a.forced a.selectedForced
    optimistic := optimistic + demand a.possible a.selectedPossible
    if !full then unconfirmed := unconfirmed + (fresh - a.selectedForced)
    capped := capped + target
    split := split + reduced
    if full then above := above + 1 else onShort := onShort + b.stale
  let before := joint capped
  let after := joint split
  unless before.isFinite && after.isFinite && (before ≤ remaining || agrees before remaining) &&
      after ≤ before && capped - split ≤ onShort && onShort ≤ stale &&
      (before ≤ after + price (capped-split) || agrees before (after + price (capped-split))) do
    throw (IO.userError "Capped demand exceeded the original clock and service charge")
  IO.println (s!"QuotaBalance {label} seed={seed} coveredRoutes={above} " ++
    s!"capRemoved={issued+late+stale+freshIdle-capped} staleOnShort={onShort} " ++
    s!"toProbes={capped-split} jointCostPerSec={fmtF before 9} afterSplitPerSec={fmtF after 9}")
  -- The separate timing comparison retains exactly the same service
  -- credits. Charge the remaining clock uncertainty outside this balance.
  let service := ProbeBand.shortfall (price split) 0 earned
  let maximum := price freshIdle
  unless service.isFinite && 0 ≤ service && service ≤ after &&
      (after ≤ service + clock || agrees after (service + clock)) &&
      (service ≤ maximum || agrees service maximum) do
    throw (IO.userError "Fresh service shortfall exceeded unused slots or the joint price")
  IO.println (s!"FreshBalance {label} seed={seed} idleCostPerSec={fmtF maximum 9} " ++
    s!"serviceCostPerSec={fmtF service 9} clockAbsorbedPerSec={fmtF (max 0 (service + clock - after)) 9}")

  -- These endpoints use the same offer stream and no commands. Keep
  -- the cap inside each speaker and the positive part outside the sum.
  let bill (demand count : Nat) :=
    ProbeBand.shortfall (price demand) 0 (price (count + late) + missed * used / scale)
  let low := bill optimistic possible
  let actual := bill split issued
  let high := bill pessimistic forced
  let bound := price unconfirmed
  let le (x y : Float) := decide (x ≤ y) || agrees x y
  unless [low,actual,high,bound].all (fun x => x.isFinite && 0 ≤ x) &&
      le low actual && le actual high && le high bound && le service actual &&
      le (high-low) (price (possible-forced)) do
    throw (IO.userError "Fresh service cost lies outside the offer bounds")
  IO.println (s!"OfferBalance {label} seed={seed} forced={forced} possible={possible} " ++
    s!"unconfirmedCostPerSec={fmtF bound 9} lowerCostPerSec={fmtF low 9} " ++
    s!"actualCostPerSec={fmtF actual 9} upperCostPerSec={fmtF high 9} widthPerSec={fmtF (max 0 (high-low)) 9}")

  -- Pay the gap between the whole source prefix and the quota inside
  -- the same positive part. Any spare value is a lower credit, taken
  -- only after pooling the room. Neither side reads issued commands.
  let padding := (t.gaps.map fun g =>
    g.checked.service.receipts.direct.blocks * (size - quota)).sum
  let credit (demand count : Nat) :=
    ProbeBand.shortfall (price (count + late) + missed * used / scale) 0 (price (demand + padding))
  let due (demand count : Nat) := bill (demand + padding) count
  let (lower,upper) := (due optimistic possible,due pessimistic forced)
  let (spare,ceiling) := (credit pessimistic forced,credit optimistic possible)
  let observed := due split issued
  let observedSpare := credit split issued
  let extra := price padding
  unless [lower,upper,spare,ceiling,observed,observedSpare,extra].all (fun v => v.isFinite && 0 ≤ v) &&
      le lower observed && le observed upper && le spare observedSpare && le observedSpare ceiling &&
      le high upper && le upper (high + extra) && upper*spare == 0 && lower*ceiling == 0 &&
      agrees (upper + price (forced + late) + missed * used / scale) (spare + price (pessimistic + padding)) &&
      le (upper - lower + (ceiling - spare)) (price (possible - forced)) do
    throw (IO.userError "Source rounding, delivery credit or signed service bound failed")
  IO.println (s!"SourceBalance {label} seed={seed} roundingPerSec={fmtF extra 9} " ++
    s!"upperCostPerSec={fmtF upper 9} actualCostPerSec={fmtF observed 9} " ++
    s!"recoveredPerSec={fmtF (max 0 (high + extra - upper)) 9} " ++
    s!"sparePerSec={fmtF spare 9} actualSparePerSec={fmtF observedSpare 9} " ++
    s!"widthPerSec={fmtF (max 0 (upper - lower + (ceiling - spare))) 9}")
  let coneCost := due coneDemand fromCone
  let coneSpare := credit coneDemand fromCone
  let difference := coneCost - upper + (spare - coneSpare)
  unless fromCone ≤ forced && le upper coneCost && le coneSpare spare &&
      le difference (price (forced - fromCone)) do
    throw (IO.userError "Offer cone exceeded the price of uncertified commands")
  IO.println (s!"ConeBalance {label} seed={seed} guaranteed={fromCone} fewerCertified={forced-fromCone} " ++
    s!"upperCostPerSec={fmtF coneCost 9} sparePerSec={fmtF coneSpare 9} " ++
    s!"differencePerSec={fmtF difference 9} limitPerSec={fmtF (price (forced-fromCone)) 9}")
  let mut counts := 0
  let mut outside := 0
  let mut directSlots := 0.0
  let mut debit := 0.0
  let mut missedFresh := 0
  let mut exposure := 0.0
  let mut recoverable := 0
  let mut lost := 0
  let mut recoveryCost := 0.0
  let mut recovered := 0.0
  let mut idleLimit := 0.0
  let mut jointIssued := 0.0
  let mut jointIdle := 0.0
  let mut extraClaims := 0
  for g in t.gaps do
    let a := g.checked.service
    let fresh := a.buffer.selected - a.buffer.stale
    let allowance := min a.motionCount.toFloat ((a.motionOpen + a.motionFee)/step)
    let direct := min a.motionCount.toFloat ((a.motionOpen + a.directFee)/step)
    unless allowance.isFinite && le a.motionFee a.directFee && le allowance direct &&
      le a.motionLost.toFloat allowance &&
      a.motionCount ≤ a.fromCone + a.motionLost && a.motionSelected ≤ fresh &&
      a.motionSelected ≤ a.selectedForced + a.motionLost do
      throw (IO.userError "Movement allowance missed an unsupported service claim")
    directSlots := directSlots + direct
    counts := counts + a.motionCount
    outside := outside + a.motionLost
    if !a.receipts.coveredRoute then
      missedFresh := missedFresh + (fresh - a.motionSelected)
      exposure := exposure + (fresh - a.motionSelected).toFloat + min a.motionSelected.toFloat allowance
    debit := debit + allowance
    let expense := min a.recoveryCount.toFloat a.recoverySlots
    let certified := a.recoveryCount.toFloat - expense
    let idle := (fresh-a.recoverySelected).toFloat + min a.recoverySelected.toFloat expense
    unless a.recoverySlots.isFinite && le a.recoveryLost.toFloat expense &&
        le certified a.issued.toFloat && a.recoverySelected ≤ fresh &&
        a.recoveryIdle ≤ a.recoveryLost && le a.buffer.freshIdle.toFloat idle do
      throw (IO.userError "Recovery estimate overstated receiver service")
    recoverable := recoverable + a.recoveryCount
    lost := lost + a.recoveryLost
    recoveryCost := recoveryCost + expense
    recovered := recovered + max certified (a.motionCount.toFloat - allowance)
    let joint := max a.certified.toFloat (OfferCone.credited a.forced a.extraRecovery expense)
    let selected := OfferCone.credited a.selectedForced a.selectedExtra expense
    let unpriced := fresh.toFloat - selected
    unless le a.forced.toFloat joint && le certified joint && le joint a.issued.toFloat &&
        le a.buffer.freshIdle.toFloat unpriced && le unpriced idle &&
        le unpriced (fresh - a.selectedForced).toFloat do
      throw (IO.userError "Joint service bound dropped a guarantee or double-counted a command")
    jointIssued := jointIssued + joint
    extraClaims := extraClaims + a.extraRecovery
    if !a.receipts.coveredRoute then
      idleLimit := idleLimit + idle
      jointIdle := jointIdle + unpriced
  unless le unconfirmed.toFloat exposure do
    throw (IO.userError "Fresh opportunities exceeded the motion allowance")
  IO.println (s!"MotionBalance {label} seed={seed} claims={counts} unsupported={outside} " ++
    s!"directSlots={fmtF directSlots 5} motionSlots={fmtF debit 5} freshOutside={missedFresh} " ++
    s!"freshLimitPerSec={fmtF (missed * exposure / scale) 6} " ++
    s!"issuedLowerPerSec={fmtF ((counts.toFloat - debit) / scale) 6}")
  IO.println (s!"RecoveryBalance {label} seed={seed} claims={recoverable} withheld={lost} " ++
    s!"allowance={fmtF recoveryCost 5} freshLimitPerSec={fmtF (missed * idleLimit / scale) 6} " ++
    s!"issuedLowerPerSec={fmtF ((recoverable.toFloat - recoveryCost) / scale) 6} " ++
    s!"combinedLowerPerSec={fmtF (recovered / scale) 6}")
  let freshLimit := missed * jointIdle / scale
  let serviceLimit := min high freshLimit
  unless freshLimit.isFinite && le actual serviceLimit && le freshLimit bound do
    throw (IO.userError "Joint service price lies outside the fresh-slot bounds")
  IO.println (s!"JointService {label} seed={seed} extraClaims={extraClaims} " ++
    s!"issuedLowerPerSec={fmtF (jointIssued / scale) 6} " ++
    s!"freshLimitPerSec={fmtF freshLimit 6} serviceLimitPerSec={fmtF serviceLimit 9}")
  let fee := missed * adjustment / scale
  let localDue := due localDemand localCount
  let localCredit := credit localDemand localCount
  let netDue := max 0 (localDue + fee - localCredit)
  let netCredit := max 0 (localCredit - (localDue + fee))
  let confirmedCost := due confirmedDemand confirmedCount
  let confirmedSpare := credit confirmedDemand confirmedCount
  let confirmedWidth := confirmedCost - lower + (ceiling - confirmedSpare)
  let confirmedLimit := price (possible - confirmedCount)
  unless le observed confirmedCost && le confirmedCost (min netDue coneCost) &&
      le (max netCredit coneSpare) confirmedSpare && le confirmedSpare observedSpare &&
      le confirmedWidth confirmedLimit do
    throw (IO.userError "Window correction contradicts a guaranteed command")
  let width := netDue - lower + (ceiling - netCredit)
  let limit := price (possible - localCount) + fee
  unless netDue.isFinite && netCredit.isFinite && le observed netDue && le netCredit observedSpare &&
      localCount ≤ possible && le width limit do
    throw (IO.userError "Finite service charge or its approximation error exceeded the offer bounds")
  IO.println (s!"WindowBalance {label} seed={seed} period={period} recovery={fmtF step 10} " ++
    s!"candidates={localCount} additional={extraCandidates} outside={localLost} " ++
    s!"openingSlots={fmtF opening 6} " ++
    s!"debitSlots={fmtF adjustment 6} debitPerSec={fmtF fee 9} " ++
    s!"upperCostPerSec={fmtF netDue 9} sparePerSec={fmtF netCredit 9} " ++
    s!"widthPerSec={fmtF (max 0 width) 9} limitPerSec={fmtF limit 9} " ++
    s!"confirmed={confirmedCount} pending={pendingCandidates} " ++
    s!"confirmedCostPerSec={fmtF confirmedCost 9} confirmedSparePerSec={fmtF confirmedSpare 9} " ++
    s!"confirmedWidthPerSec={fmtF (max 0 confirmedWidth) 9} confirmedLimitPerSec={fmtF confirmedLimit 9}")

private def collectTrials (cfg : AlgConfig (Fin H) R Float) (params : DerivedParams Float)
    (w : Window) (o : Options) (label : String) (pending : Trial → Float) : IO (List Trial) := do
  let weights := params.weights
  if let some (.admission _ speaker) := o.priceRequest then
    unless (List.finRange R).any (fun r => r.val == speaker && cfg.host r != cfg.sender) do
      throw (IO.userError "Choose a remote speaker for admission pricing")
  let objective := o.scoreAs.getD label
  let prices ← match o.scoreAs with
    | none => pure weights
    | some name => IO.ofExcept (selectedPrices name o)
  let diagnose := if o.scoreAs.isSome && (o.profile.isSome || o.weights.isSome || label == objective) then
      some prices else none
  let tasks ← (List.range o.runs).mapM fun i => IO.asTask (runTrial cfg params w o i diagnose)
  let mut trials := []
  for (i,task) in tasks.zipIdx.map Prod.swap do
    let t ← IO.ofExcept task.get
    let cost := t.result.costs.weightedSum weights
    if !cost.isFinite then throw (IO.userError s!"Non-finite cost, seed {o.seed+i}")
    trials := t :: trials
    for msg in t.decisions do IO.println s!"Levels {label} seed={o.seed+i} {msg}"
    IO.println (s!"{label} seed={o.seed+i} maxNet={fmtF t.maxNet} weight={fmtF t.weight 6} cost={fmtF cost} " ++
      s!"switches={t.switches} reportsWithOutliers={t.outliers} roundsThroughDrain={t.rounds} " ++
      s!"loss={t.lost}/{t.sent} pendingRough={t.result.pending} pendingFrames={t.result.pendingFrames} " ++
      s!"late={fmtF t.late} unauthorized={fmtF t.unavailable} " ++
      s!"noSync={fmtF t.stale} ofWhichRiskBlocked={fmtF t.wait.budget} otherMute={fmtF t.policy} duringRise={fmtF t.duringRise}")
    if o.windows then
      let a := t.offers
      IO.println (s!"SenderProbes {label} seed={o.seed+i} rmsMs={fmtF (1000*Float.sqrt t.senderMoment) 6} " ++
        s!"ceilingSecondsPerSecond={fmtF t.atCeiling 8} sync={fmtF (weights.sync *
          ProbeBand.sync (ProbeGrid.base cfg params) t.senderMoment) 6}")
      unless 0 ≤ t.excessMoment && t.excessMoment ≤ t.receiverMoment && t.receiverMoment ≤ t.probeMoment do
        throw (IO.userError "Clock interval costs out of order")
      IO.println (s!"ReceiverProbes {label} seed={o.seed+i} rawMs2={fmtF (1e6*t.probeMoment) 9} " ++
        s!"directedMs2={fmtF (1e6*t.receiverMoment) 9} excessMs2={fmtF (1e6*t.excessMoment) 9} " ++
        s!"sync={fmtF (weights.sync * ProbeBand.sync (ProbeBand.base cfg params) t.receiverMoment) 6}")
      let (joint,unpaid) := t.result.sharedClock
      unless joint.isFinite && 0 ≤ unpaid && unpaid ≤ joint && joint ≤ t.receiverMoment + 1e-12 &&
          unpaid ≤ t.excessMoment + 1e-12 && (t.result.pairSeconds > 0 || joint == 0) do
        throw (IO.userError "Invalid clock allowance on jointly covered frames")
      IO.println (s!"JointProbes {label} seed={o.seed+i} directedMs2={fmtF (1e6*joint) 9} " ++
        s!"excessMs2={fmtF (1e6*unpaid) 9} " ++
        s!"reductionMs2={fmtF (1e6*(t.excessMoment-unpaid)) 9}")
      let (paired,guarded) := t.result.guardedClock
      unless guarded.isFinite && 0 ≤ guarded && guarded ≤ paired &&
          paired ≤ t.excessMoment + 1e-12 && (t.result.pairSeconds > 0 || paired == 0) do
        throw (IO.userError "Invalid pooled path allowance in the guarded clock estimate")
      IO.println (s!"GuardProbes {label} seed={o.seed+i} pairedMs2={fmtF (1e6*paired) 9} " ++
        s!"guardedMs2={fmtF (1e6*guarded) 9} reductionMs2={fmtF (1e6*(paired-guarded)) 9}")
      let peak := max 0 (admissionSwitchUpper R true cfg.rate params.knobs.syncRisk
        params.syncBudget params.syncBudget weights)
      let scale := (max 1 a.total).toFloat
      let tol := 1e-8 * (1 + peak)
      let gate := baseRttCeiling params.syncBudget params.knobs.maxReplyLag
      unless a.longPath ≤ a.declined && a.declined ≤ a.eligible &&
          a.positive ≤ a.eligible && a.eligible ≤ a.total &&
          a.largestDeclinedBase.isFinite && a.largestDeclinedRadius.isFinite &&
          (decide (a.longPath > 0) == decide (a.largestDeclinedBase > gate)) &&
          a.regret.isFinite && a.largest.isFinite && a.excess.isFinite && peak.isFinite &&
          a.dependent.isFinite && a.decisionGap.isFinite && a.crossTerm.isFinite &&
          a.moment.isFinite && a.inflation.isFinite && a.inflation ≤ a.moment + scale * tol &&
          (weights.missed == 0 || (a.largest ≤ peak + tol && a.excess ≤ tol &&
            a.violation ≤ tol && a.regret ≤ a.moment + scale * tol &&
            a.decisionGap ≤ a.dependent - a.regret + scale * tol &&
            a.dependent ≤ a.regret + a.crossTerm + scale * tol &&
            a.regret ≤ a.positive.toFloat * (peak + tol))) do
        throw (IO.userError "Clock admission exceeded the proxy regret bound")
      IO.println (s!"AdmissionOffers {label} seed={o.seed+i} total={a.total} eligible={a.eligible} " ++
        s!"declined={a.declined} positive={a.positive} meanRegret={fmtF (a.regret/scale) 9} " ++
        s!"largest={fmtF a.largest 9} peak={fmtF peak 9} " ++
        s!"moment={fmtF (a.moment/scale) 9} inflation={fmtF (a.inflation/scale) 9} " ++
        s!"dependentRegret={fmtF (a.dependent/scale) 9} decisionGap={fmtF (a.decisionGap/scale) 9} " ++
        s!"crossTerm={fmtF (a.crossTerm/scale) 9} declinedLongPath={a.longPath} " ++
        s!"baseRttCeilingMs={fmtF (1000*gate) 6} maxDeclinedBaseRttMs={fmtF (1000*a.largestDeclinedBase) 6} " ++
        s!"maxDeclinedRadiusMs={fmtF (1000*a.largestDeclinedRadius) 6}")
    for (g,r) in t.gaps.zipIdx do
      let pct := if g.slots == 0 then "n/a" else fmtF (100*g.muted.toFloat/g.slots.toFloat) 8
      IO.println (s!"OutputGaps {label} seed={o.seed+i} speaker={r} slots={g.slots} " ++
        s!"muted={g.muted} mutedPct={pct} skipped={g.skipped} " ++
        s!"runs={g.runs} longestSlots={g.longest} late={g.late} noSync={g.noSync} " ++
        s!"undelivered={g.causes.delivery} fence={g.causes.fence} startup={g.causes.startup} " ++
        s!"cache={g.causes.cache} timing={g.causes.timing} catchup={g.causes.catchup} " ++
        s!"barriers={g.barriers} shortage={g.shortage} callbackBill={fmtF g.callbackBill 9} serviceReserve={fmtF g.serviceReserve 9} " ++
        s!"uninterrupted={g.uninterrupted}")
      if o.windows then
        let old := g.late + max g.barriers g.shortage
        IO.println (s!"PaceReserve {label} seed={o.seed+i} speaker={r} " ++
          s!"arrival={g.pace.paid} inventory={old} forward={g.pace.forward} " ++
          s!"added={max g.pace.paid g.pace.forward - old} " ++
          s!"forwardGain={g.pace.forward - max old g.pace.paid} " ++
          s!"peakDeficitFrames={fmtF g.pace.peak 6} nominalMs={fmtF (1000*g.pace.peak/cfg.rate) 6}")
        for row in g.pace.cuts do
          let saving := row.actual - (row.forced + row.shortage)
          IO.println (s!"BufferCut {label} seed={o.seed+i} speaker={r} cut={row.label} slot={row.slot} " ++
            s!"past={row.past} future={row.actual} forced={row.forced} " ++
            s!"shortage={row.shortage} maxSavedMisses={saving} " ++
            s!"advancePrice={row.advancePrice} reliefFrames={fmtF row.reliefFrames 9} " ++
            s!"advanceSavedCap={min saving (row.actual - row.advancePrice)}")
      let a := g.checked
      let extra := erasedSkipPrice params.knobs.speedBound 1 * g.erasedPlays.toFloat
      IO.println (s!"PrefixSkips {label} seed={o.seed+i} speaker={r} " ++
        s!"actual={g.prefixSkipped} issued={fmtF g.issuedAdvance 9} erased={g.erasedPlays} " ++
        s!"allowance={fmtF extra 9} peakDraw={fmtF g.peakDraw 6} unseen={g.unseenPrefix} cutoff={fmtF w.stop 6}")
      IO.println (s!"CallbackCredit {label} seed={o.seed+i} speaker={r} blocks={g.callbacks} " ++
        s!"ready={a.ready} late={g.callbacks-a.timely} inactive={a.inactive} entry={a.entry} " ++
        s!"gap={a.gap} switch={a.switch} timing={a.timing} slots={a.credit} " ++
        s!"extra={g.slots-g.muted-a.credit} empty={a.empty}")
      if o.windows then
        IO.println (s!"ServiceIntervals {label} seed={o.seed+i} speaker={r} " ++
          s!"credited={a.service.credited} issued={a.service.issued} through={a.service.scan.start}")
        let prior := max a.service.forced a.service.credited
        let certified := a.service.certified
        unless a.service.forced ≤ a.service.series.count && certified ≤ a.service.issued do
          throw (IO.userError "Invalid total for disjoint restart intervals")
        IO.println (s!"RestartService {label} seed={o.seed+i} speaker={r} prior={prior} " ++
          s!"added={certified-prior} certified={certified} issued={a.service.issued} " ++
          s!"unresolved={a.service.issued-certified}")
        let buf := a.service.buffer
        unless buf.freshIdle + buf.stale + a.service.selectedForced ≤ buf.selected do
          throw (IO.userError "Guarded plays and unused slots exceed the selected quota")
        IO.println (s!"PaceEnvelope {label} seed={o.seed+i} speaker={r} " ++
          s!"forced={a.service.forced} additional={a.service.additional} " ++
          s!"credited={max a.service.forced a.service.credited} " ++
          s!"selected={a.service.selectedForced} freshUnpriced={buf.selected-buf.stale-a.service.selectedForced}")
        unless buf.byProbes ≤ buf.confirmed do throw (IO.userError "Probe coverage exceeds clock confirmations")
        IO.println (s!"RequestBuffer {label} seed={o.seed+i} speaker={r} " ++
          s!"available={buf.available} idle={buf.idle} closed={buf.closed} selected={buf.selected} " ++
          s!"confirmed={buf.confirmed} stale={buf.stale} freshIdle={buf.freshIdle} byProbes={buf.byProbes}")
        let m := a.service.claims
        IO.println (s!"BlockClaims {label} seed={o.seed+i} speaker={r} " ++
          s!"offered={m.offered} gross={m.gross} visible={m.visible}")
        let wc := m.windows
        IO.println (s!"WindowClaims {label} seed={o.seed+i} speaker={r} ready={wc.ready} " ++
          s!"charged={wc.charged} excess={wc.excess} outside={wc.outside} " ++
          s!"unseen={min g.slots g.unseenPrefix} total={wc.ready+wc.charged} pending={m.pendingClaims}")
        let left := m.remaining
        IO.println (s!"RiseClaims {label} seed={o.seed+i} speaker={r} charged={left.charged} " ++
          s!"excess={left.excess} outside={left.outside} overlap={wc.charged-left.charged} " ++
          s!"removed={wc.excess+wc.outside-(left.excess+left.outside)}")
        let u := a.service.receipts
        let x := u.direct
        IO.println (s!"DirectDeadline {label} seed={o.seed+i} speaker={r} blocks={x.blocks} " ++
          s!"overwritten={x.overwritten} fixed={x.fixed} original={x.original} " ++
          s!"fixedOnly={x.fixedOnly} originalOnly={x.originalOnly}")
        IO.println (s!"ReceiptDeadline {label} seed={o.seed+i} speaker={r} " ++
          s!"sourceBlocks={u.blocks} timely={u.timely} kernelLate={u.kernelLate} " ++
          s!"shortLate={u.shortLate} usedSlack={u.usedSlack} matureSlots={m.mature}")
        IO.println (s!"ForwardDeadline {label} seed={o.seed+i} speaker={r} " ++
          s!"baseExceeds={u.kernelLate-u.forwardFitsLate} residualLate={u.forwardFitsLate} " ++
          s!"residualOnLongRTT={u.forwardFitsLate-u.shortLate}")
        IO.println (s!"QueueDeadline {label} seed={o.seed+i} speaker={r} " ++
          s!"queueExposed={u.forwardFitsLate-u.quietLate} quietLate={u.quietLate} " ++
          s!"stallExposed={u.stalledLate} noStall={u.quietLate-u.stalledLate}")
        IO.println (s!"RequestClaims {label} seed={o.seed+i} speaker={r} " ++
          s!"atRequest={u.atRequest} shortfall={u.shortfall} early={u.early}")
      let q := a.positions
      let v := a.price
      IO.println (s!"RunCoverage {label} seed={o.seed+i} speaker={r} slots={a.coveredSlots} " ++
        s!"extra={g.slots-g.muted-a.coveredSlots}")
      IO.println (s!"Position {label} seed={o.seed+i} speaker={r} open={q.offered} " ++
        s!"deliveryOpen={q.delivery} locked={q.locked} firstChoice={q.first} " ++
        s!"firstLocked={q.firstLocked} firstClosed={q.firstClosed} " ++
        s!"minimum={fmtF v.minimum 9} missedOpportunity={fmtF v.missedOpportunity 9}")
      if o.windows then
        unless q.limited + q.skipOnly + q.saveMute == q.offered &&
            q.skipFloor + q.saveSkip == g.skipped do
          throw (IO.userError "Feasible slot costs disagree with the scored misses")
        let saving := prices.missed * (q.saveMute + q.saveSkip).toFloat / (w.stop-w.warm)
        IO.println (s!"SlotChoice {label} seed={o.seed+i} speaker={r} limited={q.limited} " ++
          s!"skipOnly={q.skipOnly} saveMute={q.saveMute} saveSkip={q.saveSkip} " ++
          s!"skipFloor={q.skipFloor} information={q.information} weightedPerSec={fmtF saving 9}")
    if o.windows && freshCapacity cfg params then
      reportDeadlineBalance label (o.seed+i) cfg params t w
      reportClockBalance label (o.seed+i) cfg params t w o.cdfPairs
    reportQuality label (o.seed+i) R (w.stop-w.warm) t.result
    reportPlayback label objective (o.seed+i) prices t (pending t)
    if o.scoreAs.isSome then reportSpeakers label objective (o.seed+i) R prices t (pending t)
    reportFullTiming objective (o.seed+i) prices (w.stop-w.warm) t.fullTiming
  if let some request := o.priceRequest then
    reportDecision label request o.seed cfg.rate params.knobs.ermRoundDur w weights pending trials.reverse
    if let .epoch first := request then
      if o.priceThrough.isSome then
        for (t,i) in trials.reverse.zipIdx do
          reportWaiting label (o.seed+i) first (playbackRateCap weights.missed cfg.rate)
            (params.knobs.ermRoundDur / (w.stop-w.warm)) (weights.missed*cfg.rate) weights pending t
  let avg := summarizeShifted trials 0
  if trials.all fun t => t.silenceRate > 0 then
    let clean (t : Trial) := if t.gaps.all OutputGaps.uninterrupted then (1 : Float) else 0
    let runs (t : Trial) := (t.gaps.map OutputGaps.runs).sum.toFloat / (R.toFloat*(w.stop-w.warm))
    IO.println (s!"Output continuity {label} uninterrupted across all speakers {avg clean} " ++
      s!"muted percent {avg (fun t => 100*t.result.muted/t.silenceRate)} " ++
      s!"mute runs/s per speaker {avg runs} extra skips/s per speaker {avg (·.result.skipped)}")
  let price (t : Trial) := t.result.costs.weightedSum prices
  let silence (t : Trial) := prices.missed * t.silenceRate
  IO.println (s!"Repriced {label} as {objective}, loss /s {avg price} silence /s {avg silence} " ++
    s!"saving /s {avg fun t => silence t - price t}")
  let sumW := (trials.map (·.weight)).sum
  let sumW2 := (trials.map fun t => square t.weight).sum
  if sumW2 == 0 then throw (IO.userError "All likelihood ratios underflowed")
  IO.println (s!"{label} meanWeight={fmtF (sumW/o.runs.toFloat)} " ++
    s!"effectiveSeeds={fmtF (square sumW / sumW2)}")
  return trials

private def reportCosts (c : (CostVec Float → Float) → String) : IO Unit := do
  IO.println s!"  sync ms² {c (fun v => v.sync*1e6)} latency ms {c (fun v => v.latency*1e3)}"
  IO.println s!"  tracking ms² {c (fun v => v.tracking*1e6)} roughness /s² {c (·.roughness)}"
  IO.println s!"  missed /s {c (·.missed)}"

private def printTimestampBounds (cfg : AlgConfig (Fin H) R Float) (kn : TightKnobs Float)
    (label : String) : IO Unit := do
  let h := kn.devWinHalf
  let (_, logRisk, order) : Float × Float × Nat := outlierScan h (h + 1)
  let risk : Float := outlierMajority h
  unless logRisk.isFinite && risk.isFinite && risk > 0 && risk ≤ 1 do
    throw (IO.userError "Outlier majority bound is outside the positive Float range")
  let eta := if order == 0 then 0 else (outlierTilt order : Float)
  let capture : Float := captureOutlierRisk h (captureSearchRadius cfg kn)
  IO.println (s!"{label} outlier majority {h+1}/{2*h+1} order {order} tilt {fmtF eta 8} " ++
    s!"log10 probability caps playback {fmtF (logRisk / Float.log 10) 9} " ++
    s!"capture search {fmtF (Float.log capture / Float.log 10) 9}")
  let (device,peak,avg,weighted) : Float × Float × Float × Float := pauseMoments
  let emit (name : String) (spans : Float × Float × Float) : IO Unit := do
    let bound := pauseWindow spans
    unless bound.isFinite && bound > 0 do
      throw (IO.userError s!"{name} pause envelope is outside the positive Float range")
    let (b,regimes,work) := spans
    IO.println (s!"{label} {name} pause windows (s) cap {fmtF b 7} regimes {fmtF regimes 7} " ++
      s!"work {fmtF work 7} squared envelope (ms²) {fmtF (1e6*bound) 8} RMS cap (ms) {fmtF (1e3*bound.sqrt) 7}")
  IO.println (s!"{label} pause sign second moment cap {fmtF (pauseSignSq : Float) 9} " ++
    s!"device factor {fmtF device 11} weighted peak {fmtF peak 9} " ++
    s!"weighted work {fmtF avg 9} weighted duration (s) {fmtF weighted 9}")
  let slope : Float := wanderPairSq
  unless slope > 0 && slope.isFinite do
    throw (IO.userError "Wander bound is outside the positive Float range")
  IO.println (s!"{label} wander slope RMS caps (ppm/s) short {fmtF (1e6 * wanderBandRms WorldPrior.shortBand) 9} " ++
    s!"long {fmtF (1e6 * wanderBandRms WorldPrior.longBand) 9} pair {fmtF (1e6 * slope.sqrt) 9}")
  let window (name : String) (t : TimestampTerms Float) (full : Float) : IO Unit := do
    unless full.isFinite && full > 0 do
      throw (IO.userError s!"{name} full-window moment is outside the positive Float range")
    unless t.rms.isFinite && t.quantization > 0 && t.noise > 0 && t.bias > 0 && t.pause > 0 &&
        (t.clock > 0 || (h == 0 && t.clock == 0)) do
      throw (IO.userError s!"{name} timestamp envelope is outside the Float range")
    let ms (x : Float) := fmtF (1e3*x) 7
    IO.println (s!"{label} {name} clean RMS caps (ms) quantization {ms t.quantization} " ++
      s!"noise {ms t.noise} pause {ms t.pause} bias {ms t.bias} clock {ms t.clock} sum {ms t.rms}")
    IO.println s!"{label} {name} full-window read RMS cap (ms) including outliers {ms full.sqrt}"
  let frames (name : String) (sq : Float) : IO Unit := do
    unless sq > 0 && sq.isFinite do
      throw (IO.userError s!"{name} accrued-frame timestamp moment is outside the positive Float range")
    IO.println s!"{label} {name} accrued-frame timestamp RMS cap (ms) {fmtF (1e3*sq.sqrt) 7}"
  IO.println s!"{label} playback startup standard deviation (s) {fmtF WorldPrior.startupStd 8}"
  IO.println s!"{label} expected early start (s) {fmtF (meanEarlyStart (Float.acos (-1))) 8}"
  frames "capture" (captureFrameSq cfg kn)
  window "capture" (captureTimestampTerms cfg kn) (captureReadSq cfg kn)
  emit "capture" (capturePauseSpans cfg kn)
  for r in List.finRange R do
    window s!"playback {r.val}" (playbackTimestampTerms cfg kn r) (playbackReadSq cfg kn r)
    IO.println s!"{label} playback {r.val} block coverage factor {fmtF (playbackCoverage cfg kn r) 10}"
    frames s!"playback {r.val}" (playbackFrameSq cfg kn r)
    frames s!"capture + playback {r.val}" (timestampFrameSq cfg kn r)
    emit s!"playback {r.val}" (playbackPauseSpans cfg kn r)

private def reportForcedMiss (rate ceiling price : Float) (pairs : Nat) (label : String) :
    IO Float := do
  let pi := Float.acos (-1)
  let q := endpointRttTail pi ceiling pairs
  let prob := forcedMuteProbUpper pi ceiling pairs
  let lower := longRttMass pi ceiling pairs
  let guaranteed := rate * Float.exp (-maxClockLogRateK) * lower
  let upper := rate * Float.exp maxClockLogRateK * prob
  unless ceiling.isFinite && 0 < ceiling && (rttLogVariance : Float).isFinite && 0 < (rttLogVariance : Float) &&
      q.isFinite && 0 ≤ q && q ≤ 1 && upper.isFinite && guaranteed.isFinite && 0 ≤ lower &&
      (lower ≤ prob || agrees lower prob) && 0 ≤ prob && prob ≤ 1 do
    throw (IO.userError "Invalid propagation tail bound")
  let cost := if price == 0 then "0" else fmtTail (price*upper) 9
  IO.println (s!"{label} propagation RTT ceiling {fmtF (1000*ceiling) 6} ms, " ++
    s!"log variance {fmtF rttLogVariance 8} endpoint tail cap {fmtTail q 12} " ++
    s!"forced mute probability cap {fmtTail prob 12}, per remote misses/s cap {fmtTail upper 9} " ++
    s!"weighted {cost}")
  IO.println (s!"{label} gate rejection per remote, permanent silence probability " ++
    s!"[{fmtTail lower 12}, {fmtTail prob 12}], missed slots/s " ++
    s!"[{fmtTail guaranteed 9}, {fmtTail upper 9}] (gate only, full prior)")
  return upper

private def printClockBounds (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float)
    (label : String) : IO Unit := do
  let ms (x : Float) := fmtF (1e3*x) 7
  IO.println (s!"{label} sync probe RTT ceiling {ms (probeRttLimit p.knobs)} ms " ++
    s!"pair rate RMS cap {fmtF (1e6 * pairRateRms) 6} ppm")
  for r in List.finRange R do
    let t := clockTerms cfg p r
    let drift := t.driftArm * pairRateRms
    let read := t.readFactor * (playbackFrameSq cfg p.knobs r).sqrt
    let cutoff := startupCutoff cfg p r
    unless cutoff.isFinite && cutoff > 0 do
      throw (IO.userError "Invalid startup cutoff")
    IO.println s!"{label} playback {r.val} startup cutoff {ms cutoff} ms from capture zero"
    let clk := (timingFrameSq cfg p r 0).sqrt
    let total := (timingFrameSq cfg p r 1).sqrt
    unless [t.network, t.slope, drift, read, clk, total].all (fun x => x.isFinite && x ≥ 0)
        && total > 0 do
      throw (IO.userError "Clock bound is outside the Float range")
    IO.println (s!"{label} playback {r.val} clock RMS caps (ms) network {ms t.network} " ++
      s!"slope {ms t.slope} drift {ms drift} read {ms read} sum {ms clk} " ++
      s!"with timestamps {ms total} (coarse finiteness bound)")

/-- The analytic charge and the independent propagation samples use
the same supplied law in both replay and limits-only mode. -/
private def reportStatic (cfg : AlgConfig (Fin H) R Float) (o : Options)
    (label : String) (b room : Float) (kn : TightKnobs Float) (weights : EvalWeights Float) :
    IO (Float × Float × RunningMoment) := do
  let pi := Float.acos (-1)
  let elapsed := Float.exp maxClockLogRateK * kn.maxReplyLag
  let beacon := beaconWindowMoment pi b elapsed 1
  let beaconSq := beaconWindowMoment pi b elapsed 2
  let j := jitterVolatility (1 : Float)
  let j2 := jitterVolatility (2 : Float)
  unless [beacon,beaconSq,j,j2].all (fun x => x.isFinite && 0 ≤ x) do
    throw (IO.userError "Invalid beacon or jitter moments")
  IO.println (s!"{label} gated beacon peak over {fmtF (1e3*elapsed) 6} ms, " ++
    s!"mean cap µs {fmtF (1e6*beacon) 8} second moment cap ms² {fmtF (1e6*beaconSq) 9} " ++
    s!"exponents {fmtF (beaconTilt 1) 7} {fmtF (beaconTilt 2) 7}")
  IO.println (s!"{label} jitter modulation mean multiplier cap {fmtF j 8} second moment cap {fmtF j2 8}")
  let inv := inverseRttSqUpper pi o.cdfPairs
  let risk := driftRttRisk pi pairRateRms elapsed o.cdfPairs
  unless inv.isFinite && 0 < inv && risk.isFinite && 0 ≤ risk && risk ≤ 1 do
    throw (IO.userError "Invalid inverse propagation moment or clock-drift probability")
  let coarse := if risk == 1 then " (coarse finiteness bound)" else ""
  IO.println (s!"{label} inverse RTT² cap ms⁻² {fmtF (inv / 1e6) 7} " ++
    s!"drift envelope over {fmtF (1000*elapsed) 6} ms exceeds RTT probability cap {fmtTail risk 10}{coarse}")
  let (nicMean,nicSq) := admittedNicMoments pi b
  unless [nicMean,nicSq].all (fun x => 0 ≤ x && x.isFinite) do
    throw (IO.userError "Invalid NIC moments at the propagation gate")
  IO.println (s!"{label} gated NIC half round trip per remote, mean cap µs {fmtF (1e6*nicMean) 7} " ++
    s!"second moment cap ms² {fmtF (1e6*nicSq) 9}")
  let info := splitShiftInfoK population.splitCap
  let infoText := if info.isFinite then fmtTail info 9 else "outside Float range"
  IO.println (s!"{label} split shift coefficient at log-odds spread endpoint " ++
    s!"{fmtF population.splitCap 7}: {infoText} (point evaluation)")
  let staticSq := staticOffsetSqUpper pi b o.cdfPairs
  let factor : Float := staticSyncFactor cfg.sender cfg.host
  let staticCap := factor * staticSq
  let previousSq := productRttSqUpper pi b o.cdfPairs
  let usedSq := truncatedRttSqUpper pi b o.cdfPairs
  let oldCredit := meanSplitCredit pi b o.cdfPairs
  let previousCap := factor * max 0 (splitMomentCap population.splitCap * usedSq - oldCredit)
  let refund := shortRttRefund pi b o.cdfPairs
  let adjusted := adjustedSplitBudget pi b o.cdfPairs
  unless 0 ≤ refund && refund < 1 && adjusted > 0 && adjusted.isFinite do
    throw (IO.userError "Invalid short-path split budget")
  unless [staticCap, previousCap, usedSq, previousSq, oldCredit, midpointRttSqUpper pi b o.cdfPairs].all
      (fun x => x.isFinite && 0 ≤ x) && staticCap ≤ previousCap do
    throw (IO.userError "Invalid propagation moment bound")
  IO.println (s!"{label} static pair cap ms² {fmtF (1e6*staticCap) 7} " ++
    s!"previous {fmtF (1e6*previousCap) 7} weighted saving/s {fmtF (weights.sync*(previousCap-staticCap)) 7}")
  let propagationError := factor * staticChargeError pi b o.cdfPairs
  unless propagationError.isFinite && propagationError ≥ 0 do throw (IO.userError "Invalid split integration error")
  IO.println (s!"  split integration error at most ms² {fmtF (1e6*propagationError) 8} " ++
    s!"weighted/s {fmtF (weights.sync*propagationError) 7}, excluding sampling and rounding")
  let splitMean ← if 0 < o.staticRuns then
      reportPropagation cfg o label b staticCap elapsed kn.speedBound room weights
    else pure {}
  let (left, right) := if (rttPrivateLoad : Float) < 0 then ("cutoff", "selection")
    else ("product", "midpoint")
  IO.println (s!"  RTT second moment ms² {left} {fmtF (1e6*previousSq) 8} " ++
    s!"{right} {fmtF (1e6*midpointRttSqUpper pi b o.cdfPairs) 8} used {fmtF (1e6*usedSq) 8}")
  if 0 ≤ (rttPrivateLoad : Float) then
    IO.println s!"  midpoint mass lower {fmtF (midpointMassLower pi b o.cdfPairs) 9}"
  IO.println (s!"  admitted RTT first moment lower ms {fmtF (1000*admittedRttMeanLower pi b o.cdfPairs) 7} " ++
    s!"odds budget {fmtF (splitOddsBudget pi o.cdfPairs) 7} slope {fmtF (splitCreditSlope population.splitCap) 9} " ++
    s!"per remote credit ms² {fmtF (1e6*splitCredit pi b o.cdfPairs) 7}")
  IO.println (s!"  short paths, budget reduction {fmtF refund 9} remaining {fmtF adjusted 9} " ++
    s!"previous credit ms² {fmtF (1e6*oldCredit) 7} " ++
    s!"extra credit ms² {fmtF (1e6*(splitCredit pi b o.cdfPairs-oldCredit)) 7}")
  IO.println s!"{label} upper probability of the larger host score under squared RTT tilt {fmtF (rttOrderCap pi o.cdfPairs) 9} (CDF pairs {o.cdfPairs})"
  IO.println (s!"{label} propagation per remote static ms² {fmtF (1e6*staticSq) 5} " ++
    s!"static tracking {fmtF (weights.tracking*staticSq) 5}, " ++
    s!"pair factor {fmtF factor 5} weighted static sync {fmtF (weights.sync*factor*staticSq) 5}")
  return (staticCap, propagationError, splitMean)

/-- Keep the raw trace separate from the importance-weighted averages.
The pending allowance is in roughness units, before repricing. -/
private structure PlaybackSample where
  costs : CostVec Float
  weight : Float
  slots : Float
  silent : Bool
  pending : Float

private def samples (ts : List Trial) (pending : Trial → Float) : List PlaybackSample :=
  ts.reverse.map fun t =>
    ⟨t.result.costs, t.weight, t.silenceRate, t.result.muted == t.silenceRate, pending t⟩

private def sampleCosts (ts : List PlaybackSample) : List (CostVec Float) :=
  ts.map fun t => t.costs.scale t.weight

/-- Compare one realized path under one price vector. A cheaper replay
must still beat the observed cost after paying its own pending allowance.
The winner selected after observing the path is only a witness. -/
private def comparePlaybacks (w : EvalWeights Float) (own : PlaybackSample)
    (others : List (String × PlaybackSample)) : Except String String := do
  let lower (t : PlaybackSample) := t.costs.weightedSum w
  let upper (t : PlaybackSample) := lower t + w.roughness*t.pending
  let silence := w.missed * own.slots
  let mut best := ("silence", silence)
  let mut least := silence
  let mut played := false
  for (label,t) in others do
    unless t.slots == own.slots && t.weight == own.weight do
      throw "Playback comparison requires matching output slots and sampling weights"
    if !t.silent then
      played := true
      least := min least (lower t)
      if upper t < best.2 then best := (label, upper t)
  if best.2 < lower own then
    return s!"{best.1} costs less by at least {fmtCharge (lower own - best.2) 9} /s"
  if own.silent && !played then return "all tested settings muted every output slot"
  if least < upper own then return "pending roughness could change the ranking"
  if own.silent then return "silence ties or beats all tested playbacks"
  return "no cheaper tested alternative, including silence"

private def testPlaybackComparison : IO Unit := do
  let w ← IO.ofExcept (selectedPrices "Unit")
  -- The first scored source interval lasts one second and the next
  -- lasts two. With one frame of interpolation allowance their earliest
  -- delays are one and two seconds. Only the latter costs a miss.
  let line : Timeline := ⟨1,floats [0,1,2,4,5]⟩
  let requests := floats [100,3,5,7]
  let c := {w with latency := 1, tracking := 0, missed := 4}
  let pay (la : Nat) (prices : EvalWeights Float) :=
    IO.ofExcept (fullTiming line (.constant 1) line requests la 1 ⟨1,4,4⟩ prices)
  let t ← pay 1 c
  let later ← pay 2 c
  let target ← pay 1 {c with latency := 0, tracking := 1}
  let shortLine : Timeline := ⟨1,floats [0,1,2,4]⟩
  unless (fullTiming shortLine (.constant 1) line requests 1 1 ⟨1,4,4⟩ c).toOption.isNone &&
      (fullTiming line (.constant 1) line (floats [1]) 1 1 ⟨1,4,4⟩ c).toOption.isNone &&
      t.unconstrained == 0 && t.requested == 5 && t.slots == 2 &&
      t.duration == 3 && t.expensive == 2 && target.requested == 2 &&
      t.requested < 2*c.missed && later.requested > 2*c.missed do
    throw (IO.userError "Warm-up, lookahead, frame duration or timing price changed the full-coverage test")
  let rate := exampleDeployment.rate
  let u := exampleSpeedBound
  let cap := captureCap u c
  let unit := c.latency * (Float.exp (-maxClockLogRateK) / rate)
  let room := transitRoom rate u c (cap/2) true
  unless room > 0 && (unit*room - cap/2).abs ≤ 1e-12 && unit*room + cap > cap &&
      transitRoom rate u c cap true == 0 && transitRoom rate u c 0 false == 0 &&
      transitRoom rate u {c with latency := 0} 0 true == 0 do
    throw (IO.userError "Handover and transit must share the miss budget on remote speakers")
  let pi := Float.acos (-1)
  let b := {c with latency := 0, tracking := rate}
  let d := lateTrackingDelay rate u b
  let excess := d - Float.exp maxClockLogRateK / rate - population.target.median
  let charge (e : Float) := (Float.exp (-maxClockLogRateK) / rate) * b.tracking * e * e
  let tail := lateTrackingRate rate u b pi 1 true
  let half := trackingLayer rate u b 1 0
  let halfPrice := charge (half - Float.exp maxClockLogRateK / rate - population.target.median)
  let endpoint := longRttMass pi (d+d) 1 / 2
  let extra := longRttMass pi (half+half) 1 / 2
  unless 0 < half && half < d && trackingLayer rate u b 1 1 == d &&
      (halfPrice - cap/2).abs < 1e-12 &&
      trackingMass rate u b pi 0 == longRttMass pi (d+d) 0 / 2 &&
      (trackingMass rate u b pi 1 - (endpoint + max endpoint extra)/2).abs < 1e-12 &&
      trackingMass rate u c pi 1 == 0 do
    throw (IO.userError "Tracking layers must share one cap and retain the full threshold")
  unless centralCdfUpper pi 10 1 == 1 && endpointTailLower pi 10 1 > 0 &&
      endpointTailLower pi 0 1 == 1/2 do
    throw (IO.userError "The Gaussian lower tail must survive rounding of the complementary CDF")
  unless (charge excess - cap).abs < 1e-12 && charge (excess/2) < cap &&
      lateTrackingRate rate u c pi 1 true == 0 && lateTrackingRate rate u b pi 1 false == 0 &&
      lateTrackingRate rate u {b with missed := 0} pi 1 true == 0 && tail > 0 &&
      forwardMeanLower pi 0 1 == 0 && forwardMeanLower pi room 1 ≤ room &&
      forwardMeanLower pi room 1 ≥ propagationMeanLower pi room 1 do
    throw (IO.userError "Tracking threshold must exhaust the cap only after interpolation and propagation")
  let partialPlay := { CostVec.zero (K := Float) with missed := 3, latency := 8 }
  let changed := { w with missed := 5, roughness := 2 }
  let beats (x : Float) := partialPlay.weightedSum {changed with missed := x} < 7*x
  unless missedTie partialPlay changed 7 0 == some 2 &&
      missedTie partialPlay changed 7 2 == some 3 && !beats 2 && beats 3 &&
      (missedTie partialPlay changed 3 0).isNone && (missedTie partialPlay changed 2 0).isNone do
    throw (IO.userError "Miss crossover must charge both playbacks, skips and pending roughness")
  let mute : PlaybackSample := ⟨{CostVec.zero with missed := 2}, 1, 2, true, 0⟩
  let play := {mute with costs := {CostVec.zero with latency := 1}, silent := false}
  let expensive := {play with costs := {CostVec.zero with latency := 3}}
  let compare (x y : PlaybackSample) := comparePlaybacks w x [("other",y)]
  unless (← IO.ofExcept (compare mute play)).startsWith "other costs less" &&
      (← IO.ofExcept (compare mute expensive)).startsWith "silence ties" &&
      (← IO.ofExcept (compare expensive play)).startsWith "other costs less" &&
      (← IO.ofExcept (compare expensive mute)).startsWith "silence costs less" &&
      (← IO.ofExcept (compare mute mute)).startsWith "all tested" &&
      (← IO.ofExcept (compare play expensive)).startsWith "no cheaper" &&
      (← IO.ofExcept (compare mute {play with pending := 2})).startsWith "pending" &&
      (compare mute {play with slots := 3}).toOption.isNone do
    throw (IO.userError "Repricing must distinguish a cheaper schedule, silence and unresolved tails")

private def pairedCosts (xs ys : List (CostVec Float)) : Except String (List (CostVec Float)) := do
  unless xs.length == ys.length do throw "Paired profiles need the same seeds"
  return xs.zipWith (fun x y => x.add (y.scale (-1))) ys

/-- Audit the two adjacent frames around the break-even root. Rounding
the root and recomputing its price in Float can put an exact tie on either
side. Allow relative rounding error only in this diagnostic. -/
private def restartFits (gate budget rate : Float) (price : Float → Float) (frames : Nat) : Bool :=
  let d := frames.toFloat / rate
  let next := (frames+1).toFloat / rate
  -- Allow eight binary64 epsilons for accumulated roundoff in this comparison.
  let le (a b : Float) := a ≤ b || a - b ≤ (8 / 2^52) * max a b
  d.isFinite && gate.isFinite && budget.isFinite && (price d).isFinite && (price next).isFinite &&
    le d gate && le (price d) budget && (budget == 0 || le gate next || le budget (price next))

/-- Zero speed adjustment or zero miss price disables the restart
budget. A positive product that rounds to zero is a numerical failure. -/
private def restartBudgetValid (u missed budget : Float) : Bool :=
  budget.isFinite && (u == 0 || missed == 0 || 0 < budget)

/-- Nominal exposure only. The actual window length and report
counts at a decision depend on the messages the sender received. -/
private def reportRenewalForecast (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float)
    (label : String) : IO Unit := do
  let some r := (List.finRange R).find? (fun r => cfg.host r != cfg.sender) | return
  let n := ceilSlots (p.knobs.ermRoundDur / cfg.blockDur)
  let k := max 1 p.knobs.priorBlocks
  let mass := forecastBlocks cfg p r n
  let x := pathRenewalRate * p.knobs.ermRoundDur
  let denom := (n+mass).toFloat
  let share := mass.toFloat / denom
  let w := forecastWeight p n
  let d := (n + lowerModelCount k n w).toFloat
  let rounding := n.toFloat / (2 * d * (d+1))
  let discrepancy := (n.toFloat / denom - w).abs
  let priced := reportRounding cfg p r n
  let cap := timerRoundingCap cfg p
  unless x.isFinite && 0 ≤ x && (renewalOdds x).isFinite && 0 < denom && denom.isFinite &&
      0 < w && w ≤ 1 && (discrepancy ≤ rounding || agrees discrepancy rounding) &&
      k ≤ mass && share ≤ 1 && rounding.isFinite && priced.isFinite && priced ≤ cap && cap.isFinite do
    throw (IO.userError "Invalid forecast exposure, block count or rounding bound")
  let d := population.osPause
  let hostPrice := forecastMissPrice cfg p * pauseRiskLimit
  let short := pausePhaseMean d.first
  let long := pausePhaseMean d.second
  let odds := Float.exp pauseLogOdds
  unless short.isFinite && long.isFinite && 0 < short && 0 < long &&
      0 < odds && odds.isFinite && hostPrice.isFinite &&
      0 ≤ hostPrice && hostPrice ≤ forecastMissPrice cfg p do
    throw (IO.userError "Invalid host pause forecast")
  IO.println (s!"{label} host pause prior odds {fmtF odds 9} " ++
    s!"weighted means ms {fmtF (1000*short) 6} and {fmtF (1000*long) 6} " ++
    s!"both hosts risk cap {fmtF pauseRiskLimit 9} per speaker cost/s {fmtF hostPrice 6} " ++
    s!"after {n} reports {fmtF (hostPrice*share) 6} (forecast contribution only)")
  let ch := reference (linkForecast (0 : Float))
  let peak := peakLoad p.knobs
  let limit := replacementLimit p.knobs
  let price := forecastMissPrice cfg p * limit
  unless [ch.chStormRho,ch.chStormM1,ch.chStormM2,ch.chStormW,peak,limit,price].all
      (fun x => x.isFinite && 0 ≤ x) && ch.chStormRho ≤ 1 && ch.chStormW ≤ 1 &&
      peak ≤ population.channelLoadCap && limit ≤ 2 do
    throw (IO.userError "Invalid channel comparison")
  IO.println (s!"{label} channel prior load {fmtF ch.chStormRho 9} " ++
    s!"weighted means ms {fmtF (1000*ch.chStormM1) 6} and {fmtF (1000*ch.chStormM2) 6} " ++
    s!"mixture {fmtF ch.chStormW 9} sender peak {fmtF peak 9} " ++
    s!"two-deadline change ≤ {fmtF limit 9} cost/s ≤ {fmtF price 6} " ++
    s!"after {n} reports ≤ {fmtF (price*share) 6} (forecast replacement only)")
  let risk := rttScoreRisk (rttScoreGain : Float)
  let pi := Float.acos (-1)
  let a := rttAffineGain pi
  let b := rttIntercept pi a
  let affine := rttAffineRisk pi a b
  let lower := rttExcessFloor pi
  let remaining := rttAffineGap pi
  let noSignal := rttScoreRisk (0 : Float)
  unless risk.isFinite && 0 ≤ risk && (risk ≤ noSignal || agrees risk noSignal) do
    throw (IO.userError "Invalid log RTT projection risk")
  IO.println (s!"{label} log RTT gain {fmtF rttScoreGain 9} " ++
    s!"pair score MSE at base RTT {fmtF risk 9} zero predictor {fmtF noSignal 9} " ++
    "(measured RTT error and delivery forecast error separate)")
  let paths := ((List.finRange R).filter fun j => cfg.host j != cfg.sender).length.toFloat
  let radius := Float.sqrt (2*risk * Float.log (max 1 (2 * paths * cfg.rate * p.knobs.ermRoundDur)))
  let outside := min 1 (paths * rttScoreTail (Float.acos (-1)) radius)
  unless radius.isFinite && outside.isFinite && 0 ≤ outside && outside ≤ 1 do
    throw (IO.userError "Invalid bound on static RTT errors")
  IO.println (s!"{label} log RTT radius {fmtF radius 9} outside probability ≤ {fmtF outside 12} " ++
    s!"timer margin / unit exposure ≤ {fmtF (outside * forecastMissPrice cfg p) 9} " ++
    "(outside only, remaining margins open)")
  let floor : Float := rttInformedRisk
  let gap : Float := rttPosteriorGap
  let width := Float.sqrt (2*gap * Float.log (max 1 (2 * paths * cfg.rate * p.knobs.ermRoundDur)))
  let tilt := if gap > 0 then width/gap else 0
  let tail := if gap > 0 then min 1 (paths * rttPosteriorTail width tilt) else 0
  unless [floor,gap,width,tilt,tail].all (fun t => t.isFinite && 0 ≤ t) &&
      agrees (floor+gap) risk && tail ≤ 1 do
    throw (IO.userError "Invalid RTT posterior error bound")
  IO.println (s!"{label} log RTT posterior MSE floor {fmtF floor 9} excess cap {fmtF gap 9} " ++
    s!"RMS correction ≤ {fmtF (Float.sqrt gap) 9} radius {fmtF width 9} " ++
    s!"outside probability ≤ {fmtF tail 12} timer margin / unit exposure ≤ " ++
    s!"{fmtF (tail * forecastMissPrice cfg p) 9} " ++
    "(base RTT information only, logged measurement and remaining margins open)")
  unless [affine,lower,remaining].all (fun z => z.isFinite && 0 ≤ z) &&
      agrees (affine+lower) risk && agrees (floor+remaining) affine &&
      agrees (lower+remaining) gap do
    throw (IO.userError "Invalid decomposition of the sender's RTT posterior error")
  IO.println (s!"{label} log RTT affine benchmark gain {fmtF a 9} intercept {fmtF b 9} " ++
    s!"MSE {fmtF affine 9} sender excess over posterior [{fmtF lower 9}, {fmtF gap 9}] " ++
    s!"remaining width {fmtF remaining 9} (exact propagation only)")
  if width > 0 then
    let affineTail := rttAffineTail pi paths width
    unless affineTail.isFinite && 0 ≤ affineTail && affineTail ≤ 1 do
      throw (IO.userError "Invalid affine RTT tail bound")
    IO.println (s!"{label} log RTT affine posterior radius {fmtF width 9} " ++
      s!"outside probability ≤ {fmtF affineTail 12} timer margin / unit exposure ≤ " ++
      s!"{fmtF (affineTail * forecastMissPrice cfg p) 9} " ++
      "(second moment only, readout discrepancy and remaining margins open)")
  IO.println (s!"{label} remote forecast at {n} reports, integrated hazard {fmtF x 9} " ++
    s!"base {k} effective {mass} prior share {fmtF share 9} " ++
    s!"fractional report weight {fmtF w 9} actual deviation {fmtF discrepancy 9}, " ++
    s!"rounding effect on risk ≤ {fmtF rounding 9}, on one deadline /s ≤ {fmtF priced 6}, " ++
    s!"on a pair of deadlines /s ≤ {fmtF priced 6}, all report counts /s ≤ {fmtF cap 6}")

/-- Evaluate a propagation cutoff before charging any queue. The
uniform grid illustrates the trade between a larger excluded set and
more room for variable delays. The receiver never tests this cutoff. -/
private def reportBeaconBudget (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float)
    (label : String) (pi d : Float) (cut transit gate reserve z tilt : Fin R → Float)
    (pairs m k : Nat) (fast outageCost available : Float) (row : Option Nat := none) : IO Unit := do
  let width := ProbeGrid.releaseWindow cfg p d
  let n := ProbeGrid.attempts p d
  let avg (f : Fin R → Float) := speakerMean fun r =>
    if cfg.host r == cfg.sender then 0 else f r
  -- Equal steps between zero and the physical cap. Only the cap
  -- itself removes the charge for high failure logits.
  let test : ProbeGrid.RetryScreen Float := match row with
    | none => .exhaustion
    | some j => .clear (if j == pairs+1 then none else
        some (Float.log (j.toFloat / (pairs+1-j).toFloat)))
  let slots (r : Fin R) := ProbeGrid.headerSlots cfg p d (transit r)
  let lines := Vector.ofFn fun r =>
    ProbeGrid.exposureLine p d (z r) (slots r) m k test.floor
  -- For k = 0 the tail scales as q^(-b) when discarding b positions.
  -- The ratio q^(-b)/(b+1) stops decreasing at floor(q/(1-q)).
  let trim (r : Fin R) :=
    let q := ProbeGrid.trialRisk (.screen (z r) test.floor)
    if q < 1 then min n (q/(1-q)).toUInt64.toNat else 0
  let grouped := Vector.ofFn fun r =>
    if row.isSome then ProbeGrid.exposureLine p d (z r) (slots r) m k test.floor (some (trim r))
    else lines.get r
  for i in [:pairs+1] do
    let g (r : Fin R) := gate r * ((i+1).toFloat / (pairs+1).toFloat)
    let pass (r : Fin R) := min (cut r) (g r)
    let band := avg fun r => ProbeGrid.pathBand pi (g r) (cut r) pairs
    let drop := avg fun r => ProbeGrid.dropShare cfg p r pi d (pass r) (z r) (tilt r)
    let exposure (r : Fin R) := ProbeGrid.releasedExposure cfg p pi d (pass r) pairs +
      ProbeGrid.survivingExposure cfg p pi d (pass r) pairs
    let queues := avg fun r => ProbeGrid.combinedShare (slots r) (exposure r) (lines.get r)
    let nic := avg fun r => ProbeGrid.interfaceRisk pi (pass r) (reserve r) pairs
    -- Half the spare time is split between the two beacon waits.
    let cap (r : Fin R) := ProbeGrid.interfaceRoom d (g r) (reserve r) / 4
    let beacon := avg fun r => ProbeGrid.beaconRisk pi (pass r) width (cap r)
    let failure := avg fun r => ProbeGrid.failureRisk pi (pass r) width test.ceiling
    let spare := avg fun r => ProbeGrid.afterBeacons d (g r) (reserve r) (cap r)
    let before := available - outageCost*(band+drop+queues+nic)
    let after := before - outageCost*(beacon+failure)
    unless [band,drop,queues,nic,beacon,failure].all (fun v => v.isFinite && 0 ≤ v && v ≤ 1) &&
        (List.finRange R).all (fun r => 0 < cap r && g r ≤ d) &&
        agrees spare (2 * avg cap) && after.isFinite && after ≤ before do
      throw (IO.userError "Invalid beacon or propagation charge")
    if let some j := row then
      let u : Float := ProbeGrid.noRetryFloor test.ceiling
      unless test.floor == some u && (List.finRange R).all (fun r =>
          macRetryBackoffK u (ProbeGrid.macCut (.screen (z r) test.floor)) == 0) do
        throw (IO.userError "Retry-free probe test admitted a backoff")
      IO.println (s!"{label} request retries at {fmtF (1000*d) 6} ms, attempts {n} " ++
        s!"gate {i+1}/{pairs+1} floor {j}/{pairs+1} MAC {fmtF u 9} " ++
        s!"band slots/s {fmtF (fast*band) 6} drop slots/s {fmtF (fast*drop) 6} " ++
        s!"queues slots/s {fmtF (fast*queues) 6} NIC slots/s {fmtF (fast*nic) 6} " ++
        s!"beacon slots/s {fmtF (fast*beacon) 6} failure slots/s {fmtF (fast*failure) 6} " ++
        s!"spare ms {fmtF (1000*spare) 6} full source {fmtF after 6} " ++
        "(service, jitter, dynamic propagation and individual clock excess open)")
      let joint := avg fun r => ProbeGrid.combinedShare (slots r) (exposure r) (grouped.get r)
      let room := after + outageCost*(queues-joint)
      unless joint.isFinite && 0 ≤ joint && (joint ≤ queues || agrees joint queues) && room.isFinite do
        throw (IO.userError "Invalid overlapping probe charge")
      let groups := avg fun r => (ProbeGrid.startGroups (slots r) n (trim r)).toFloat
      let kept := avg fun r => (n - trim r).toFloat
      IO.println (s!"{label} request overlap at {fmtF (1000*d) 6} ms, attempts {n} " ++
        s!"gate {i+1}/{pairs+1} floor {j}/{pairs+1} MAC {fmtF u 9} " ++
        s!"groups {fmtF groups 3} common slots {fmtF kept 3} " ++
        s!"sliding starts {fmtF (avg fun r => (slots r - n + 1).toFloat) 3} " ++
        s!"queues slots/s {fmtF (fast*joint) 6} " ++
        s!"saved slots/s {fmtF (fast*(queues-joint)) 6} spare ms {fmtF (1000*spare) 6} " ++
        s!"full source {fmtF room 6} " ++
        "(service, jitter, dynamic propagation and individual clock excess open)")
      continue
    IO.println (s!"{label} request beacons at {fmtF (1000*d) 6} ms, selected {m}/{n} other minimum {k+1} " ++
      s!"gate {i+1}/{pairs+1} ms {fmtF (1000*avg g) 6} band slots/s {fmtF (fast*band) 6} " ++
      s!"drop slots/s {fmtF (fast*drop) 6} queues slots/s {fmtF (fast*queues) 6} " ++
      s!"NIC slots/s {fmtF (fast*nic) 6} before beacons {fmtF before 6} " ++
      s!"per leg us {fmtF (1e6*avg cap) 6} beacon slots/s {fmtF (fast*beacon) 6} " ++
      s!"spare ms {fmtF (1000*spare) 6} full source {fmtF after 6} " ++
      "(service, jitter, dynamic propagation, retries and individual clock excess open)")


/-- Check the residual round-trip delay after the two queues, interfaces
and beacon waits. The grid only selects proof budgets. -/
private def reportProbeDelay (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float)
    (label : String) (pi d : Float) (gates : Vector (Transit.Gates Float) R)
    (transit : Fin R → Float) (pairs : Nat) (fast available beforeProbes beforeJoint beforeReading : Float) : IO Unit := do
  let (z,slope) := ordinaryCutoffs cfg p d
  let tilt (r : Fin R) := slope (z r)
  let width := ProbeGrid.releaseWindow cfg p d
  let n := ProbeGrid.attempts p d
  let steps := (pairs+1).toFloat
  let avg (f : Fin R → Float) := speakerMean fun r =>
    if cfg.host r == cfg.sender then 0 else f r
  let slots (r : Fin R) := ProbeGrid.headerSlots cfg p d (transit r)
  let slow := cfg.rate / Float.exp maxClockLogRateK
  let price := p.weights.sync * ProbeBand.receiverPart (clockSplit cfg p).1 1
  let gross := price * avg fun r => ProbeGrid.pathMoment cfg p r pi pairs
  let old := avg fun r => Transit.directedLate pi (transit r) (gates.get r) pairs
  let gated := Vector.ofFn fun i : Fin (pairs+1) =>
    let g (r : Fin R) := probeCut (gates.get r).longest d (pairs+1) i.val
    let wire := avg fun r => Transit.directedLate pi (transit r) ((gates.get r).clip (g r)) pairs
    let band := avg fun r => ProbeGrid.pathBand pi (g r) (gates.get r).longest pairs
    let delta := slow * (wire-old)
    let bill := avg fun r => ProbeGrid.pathBill cfg p r pi price ((gates.get r).clip (g r)).longest pairs
    (g,delta,band,bill)
  for j in [:population.retryLimit+1] do
    let test : ProbeGrid.RetryScreen Float := .limited j none
    let lines := Vector.ofFn fun r =>
      let q := ProbeGrid.trialRisk (.screen (z r) test.floor)
      let b := if q < 1 then min n (q/(1-q)).toUInt64.toNat else 0
      -- The interval already accounts for overlap between possible starts.
      ProbeGrid.exposureLine p d (z r) (slots r) (n+1) 0 test.floor (some b)
    for i in List.finRange (pairs+1) do
      let (g,delta,band,bill) := gated.get i
      let v (r : Fin R) := (d-g r)/(steps+1)^2
      let room (r : Fin R) := ProbeGrid.afterBeacons d (g r) (v r) (v r)
      let drop := avg fun r => ProbeGrid.dropShare cfg p r pi d (g r) (z r) (tilt r)
      let exposure := Vector.ofFn fun r => ProbeGrid.releasedExposure cfg p pi d (g r) pairs +
        ProbeGrid.survivingExposure cfg p pi d (g r) pairs
      let queues := avg fun r => ProbeGrid.combinedShare (slots r) (exposure.get r) (lines.get r)
      let nic := avg fun r => ProbeGrid.interfaceRisk pi (g r) (v r) pairs
      let beacon := avg fun r => ProbeGrid.beaconRisk pi (g r) width (v r)
      let a := Vector.ofFn fun r => ProbeGrid.delayWindow pi (g r) width pairs
      let retry (r : Fin R) := test.backoff (z r)
      let x (r : Fin R) := markLimit (a.get r) (room r) (z r) (retry r) pairs
      let delay := avg fun r => (a.get r).risk (room r) (x r) (z r) (retry r)
      let mean (r : Fin R) := (a.get r).first.total (x r) (z r) (retry r)
      let rms (r : Fin R) := (a.get r).rms.total (x r) (z r) (retry r)
      let linear := avg fun r => min 1 ((a.get r).markRisk (x r) + mean r / room r)
      let quadratic := avg fun r => min 1 ((a.get r).markRisk (x r) + (rms r / room r)^2)
      let share := drop + queues + nic + beacon + delay
      let fresh := available - delta - fast*share
      let left := beforeProbes - p.weights.missed*(delta + fast*share)
      let budget := beforeJoint - p.weights.missed*(delta + fast*share)
      let readBudget := beforeReading - p.weights.missed*(delta + fast*share)
      unless bill.isFinite && 0 ≤ bill && (bill ≤ gross || agrees bill gross) &&
          readBudget.isFinite && budget.isFinite && [band,drop,queues,nic,beacon,delay,linear,quadratic].all
          (fun v => v.isFinite && 0 ≤ v && v ≤ 1) &&
          (delay ≤ linear || agrees delay linear) && (delay ≤ quadratic || agrees delay quadratic) &&
          fresh.isFinite && left.isFinite && (List.finRange R).all (fun r =>
            0 < g r && ((gates.get r).clip (g r)).longest ≤ g r && 0 < room r) do
        throw (IO.userError "Invalid probe delay allowance")
      IO.println (s!"{label} request delay at {fmtF (1000*d) 6} ms, retries {j} gate {i.val+1}/{pairs+1} " ++
        s!"ms {fmtF (1000*avg g) 6} separate slots/s {fmtF (fast*band) 6} joint extra slots/s {fmtF delta 6} " ++
        s!"drop {fmtF drop 6} queues {fmtF queues 6} NIC {fmtF nic 6} beacon {fmtF beacon 6} " ++
        s!"room ms {fmtF (1000*avg room) 5} marks {fmtF (avg fun r => (a.get r).markRisk (x r)) 6} " ++
        s!"jitter ms {fmtF (1000*avg fun r => x r * (a.get r).first.level) 6} " ++
        s!"path ms {fmtF (1000*avg fun r => (a.get r).first.route) 6} " ++
        s!"packet ms {fmtF (1000*avg fun r => z r * (a.get r).first.packet) 6} " ++
        s!"MAC ms {fmtF (1000*avg fun r => z r * test.backoff (z r) * (a.get r).first.backoff) 6} " ++
        s!"delay {fmtF delay 6} fresh slots/s {fmtF fresh 6} margin {fmtF left 6} " ++
        s!"mean ms {fmtF (1000*avg mean) 6} RMS ms {fmtF (1000*avg rms) 6} " ++
        s!"linear {fmtF linear 6} quadratic {fmtF quadratic 6} " ++
        s!"attempts {n} slots {fmtF (avg fun r => (slots r).toFloat) 3} " ++
        s!"joint budget {fmtF budget 6} reading budget {fmtF readBudget 6} " ++
        s!"path gross {fmtF gross 6} path bill {fmtF bill 6} path budget {fmtF (budget-bill) 6} " ++
        "(full source, service and timing balance open)")

/-- Illustrative tail parameters for the symbolic ordinary loss bound.
Balance the three remaining private tails against the MAC allowance,
then minimize the ungated Gaussian moment. No controller uses these. -/
private def reportOrdinaryDrops (cfg : AlgConfig (Fin H) R Float) (p : DerivedParams Float)
    (label : String) (pi d : Float) (cut transit : Fin R → Float) (pairs : Nat)
    (fast band available margin outageCost withoutSync knownClock syncCap rounding guardSaving
      beforeProbes : Float) : IO Unit := do
  let (z,slope) := ordinaryCutoffs cfg p d
  let tilt (r : Fin R) := slope (z r)
  let privateRate := speakerMean fun r => if cfg.host r == cfg.sender then 0
    else ProbeGrid.noiseRisk cfg p r d (.retry (z r))
  let explicit := speakerMean fun r =>
    ProbeGrid.admissionShare cfg p r pi d (cut r) (.retry (z r)) pairs
  let window := ProbeGrid.releaseWindow cfg p d
  let pad := Float.exp maxClockLogRateK * ProbeGrid.probeWindow p
  let windows := ProbeGrid.riseWindows p pad
  let length := ProbeGrid.riseDuration cfg p pad
  let work (r : Fin R) := ProbeGrid.routeOutageLoad pi (min d (cut r)) pairs
  let meanWork := speakerMean fun r => if cfg.host r == cfg.sender then 0 else work r
  let price (risk : Fin R → Float → Float → Float) := speakerMean fun r =>
    if cfg.host r == cfg.sender then 0
    else risk r (min d (cut r)) window
  let moment := price fun r gate width => ProbeGrid.dropWindowRisk pi gate width (z r) (tilt r)
  let projected := price fun r gate width => ProbeGrid.dropNormalRisk pi gate width (z r)
  let drops := speakerMean fun r => ProbeGrid.dropShare cfg p r pi d (cut r) (z r) (tilt r)
  let residual := margin - outageCost * (explicit + drops)
  let remaining := available - fast * (explicit + drops)
  unless [window,privateRate,explicit,drops,moment,projected].all (fun x => x.isFinite && 0 ≤ x) &&
      drops ≤ min moment projected && drops ≤ 1 && agrees explicit (band + privateRate) && residual.isFinite && remaining.isFinite do
    throw (IO.userError "Invalid ordinary loss allowance")
  IO.println (s!"{label} request ordinary drops at {fmtF (1000*d) 6} ms, " ++
    s!"base RTT band slots/s {fmtF (fast*band) 6} private extremes slots/s {fmtCharge (fast*privateRate) 9} " ++
    s!"release window s {fmtF window 6} moment slots/s {fmtF (fast*moment) 6} projected slots/s {fmtF (fast*projected) 6} " ++
    s!"drop logits slots/s {fmtF (fast*drops) 6} fresh before other outages slots/s {fmtF remaining 6} " ++
    s!"joint shortfall + {fmtF outageCost 6} * remaining outage share < {fmtF residual 6} " ++
    "(joint shortfall, outages, storms and late probes open)")
  -- Sweep the proof threshold, keeping the path, deadline and packet
  -- cutoffs fixed. Include thresholds whose margin is already negative.
  let n := ProbeGrid.attempts p d
  let starts (r : Fin R) := ProbeGrid.routeOutageStarts pi (min d (cut r)) pairs
  let oldStarts (r : Fin R) := ProbeGrid.separateOutageStarts pi (min d (cut r)) pairs
  let count := ProbeGrid.admissionSlots p d
  let meanStarts := speakerMean fun r => if cfg.host r == cfg.sender then 0 else starts r
  let stall (r : Fin R) := if cfg.host r == cfg.sender then (0,0) else
    ProbeGrid.routeStallMoments pi (min d (cut r)) pairs
  let meanStallWork := speakerMean fun r => (stall r).1
  let meanStallStarts := speakerMean fun r => (stall r).2
  let leg := ProbeGrid.slotExposure cfg p d meanWork meanStarts
  let baseRoom := withoutSync - min syncCap (p.weights.sync * ProbeBand.sync (ProbeGrid.base cfg p) knownClock)
    - outageCost * (band + drops)
  -- Keep the wire gate where possible. Otherwise leave a positive
  -- fraction of the deadline. Split the spare time equally between
  -- fixed interface delays and time-varying delays in the two legs.
  let gate (r : Fin R) := if 0 < cut r && cut r < d then cut r
    else d * (pairs+1).toFloat / (pairs+2).toFloat
  let reserve (r : Fin R) := (d - gate r) / 4
  -- Independent check against the older charge after restoring the
  -- full source credit and applying the scheduled clock allowance.
  unless agrees beforeProbes
      (baseRoom + outageCost*(band+drops) + switchRate cfg p 0 + rounding + guardSaving) do
    throw (IO.userError "Inconsistent full-source budget before clock probes")
  -- Requiring a retry-free exchange changes the private tail. Use
  -- all attempts at zero exposure and require one obstruction.
  for j in [1:pairs+2] do
    reportBeaconBudget cfg p label pi d cut transit gate reserve z tilt pairs
      (ProbeGrid.attempts p d) 0 fast outageCost beforeProbes (some j)
  let remoteMean (f : Fin R → Float) := speakerMean fun r =>
    if cfg.host r == cfg.sender then 0 else f r
  let extraBand := remoteMean fun r => ProbeGrid.pathBand pi (gate r) (min d (cut r)) pairs
  let fixed (k : Nat) := remoteMean fun r =>
    ProbeGrid.interfaceRisk pi (min (gate r) (min d (cut r))) (reserve r) k
  let dynamic := remoteMean fun r => ProbeGrid.interfaceRoom d (gate r) (reserve r)
  let packet := remoteMean fun r => ProbeGrid.packetExtra (z r) population.failureCap
    population.packetJitter.median population.retrySlot.median
  let nic := fixed pairs
  let second := fixed 2
  unless [extraBand,dynamic,packet,nic,second].all (fun x => x.isFinite && 0 ≤ x) &&
      nic ≤ 1 && second ≤ 1 && agrees dynamic (2 * remoteMean reserve) do
    throw (IO.userError "Invalid round-trip interface allowance")
  -- m and k are analysis parameters. For each requested number of
  -- remaining obstacles, report the best allowance across m.
  let blocked (m : Nat) := speakerMean fun r => if cfg.host r == cfg.sender then 0 else
    ProbeGrid.blockedShare cfg p d (work r) (starts r) count m
  for k in [:n] do
    let mut choice : Option (Nat × Float × Float × Float) := none
    for m in [k+1:n+1] do
      let privateShare := speakerMean fun r => if cfg.host r == cfg.sender then 0 else
        ProbeGrid.selectedRisk count (z r) m k
      let affected := blocked m
      let after := baseRoom - outageCost * (affected + privateShare)
      unless 0 < count && 0 ≤ meanStarts && 0 ≤ leg && 0 ≤ affected && affected ≤ 1 &&
          0 ≤ privateShare && privateShare ≤ 1 && after.isFinite && after ≤ baseRoom do
        throw (IO.userError "Invalid outage and private-draw allowance")
      if choice.all (fun v => v.2.2.2 < after) then choice := some (m,affected,privateShare,after)
    if let some (m,a,b,v) := choice then
      let before := speakerMean fun r => if cfg.host r == cfg.sender then 0 else
        ProbeGrid.blockedShare cfg p d (work r) (oldStarts r) count m
      unless before.isFinite && a ≤ before do
        throw (IO.userError "Mixture increased the outage allowance")
      IO.println (s!"{label} request exposure at {fmtF (1000*d) 6} ms, history slots {count} " ++
        s!"inputs/s per leg {fmtF meanStarts 9} exposure/slot {fmtF leg 9} " ++
        s!"selected {m}/{n} other failures {k+1} link slots/s {fmtF (fast*a) 6} " ++
        s!"private slots/s {fmtF (fast*b) 6} remaining cost/s {fmtF v 6} " ++
        s!"mixture saved slots/s {fmtF (fast*(before-a)) 6} " ++
        "(fresh service, other obstacles and clock overlap open)")
      -- Check the bound at every integer exposure count, before
      -- averaging. A path whose price reaches one needs no further test.
      let mut joint := 0.0
      let mut withStalls := 0.0
      let mut withoutGate := 0.0
      let mut headerPrice := 0.0
      let mut headerStalls := 0.0
      let mut headerFifo := 0.0
      let (hostWork,hostStarts) : Float × Float := hostPauseMoments
      let raw := queueMoments population.hostLoadCap 1 1 population.osLoad population.osPause
      let separateHost := ProbeGrid.hostPairExposure cfg p d (queueModulationRatio*raw.1) (queueModulationRatio*raw.2)
      let mut headerHosts := 0.0
      let mut headerRaw := 0.0
      let mut headerStorms := 0.0
      let mut selectedHosts := 0.0
      let mut surviving := 0.0
      let mut repeatedChannel := 0.0
      let mut releasedHosts := 0.0
      let mut headerMedium := 0.0
      let (rfWork,rfStarts) : Float × Float := ProbeGrid.channelMoments
      let shared := ProbeGrid.slotExposure cfg p d rfWork rfStarts
      let mut fullWidth := 0.0
      let mut headerInfo := #[]
      let mut profiles := #[]
      for r in List.finRange R do
        if cfg.host r == cfg.sender then continue
        let line := ProbeGrid.exposureLine p d (z r) count m k
        let gate := min d (cut r)
        let perSlot := ProbeGrid.legExposure cfg p pi d gate pairs false
        let including := ProbeGrid.legExposure cfg p pi d gate pairs true
        let (marginalWork,marginalStarts) : Float × Float := stallMoments
        let outside := perSlot + ProbeGrid.slotExposure cfg p d marginalWork marginalStarts
        withStalls := withStalls + ProbeGrid.combinedShare count including line
        withoutGate := withoutGate + ProbeGrid.combinedShare count outside line
        let slots := ProbeGrid.headerSlots cfg p d (transit r)
        let row := ProbeGrid.exposureLine p d (z r) slots m k
        let amount := ProbeGrid.combinedShare slots perSlot row
        let extended := ProbeGrid.combinedShare slots including row
        let separate := ProbeGrid.blockedShare cfg p d (work r) (starts r) slots m +
          ProbeGrid.selectedRisk slots (z r) m k
        unless 0 < slots && slots ≤ count && [amount,extended,separate].all (fun x => x.isFinite && 0 ≤ x) &&
            amount ≤ extended && extended ≤ 1 && (amount ≤ separate || agrees amount separate) do
          throw (IO.userError "Invalid header exposure price")
        headerPrice := headerPrice + amount
        headerStalls := headerStalls + extended
        let (fifoLoad,fifoStarts) := ProbeGrid.routeFifoMoments pi gate pairs
        let fifo := ProbeGrid.fifoExposure cfg p pi d gate pairs
        let both := ProbeGrid.combinedShare slots fifo row
        let hosts := ProbeGrid.combinedShare slots (fifo + ProbeGrid.hostExposure cfg p d) row
        let beforeHosts := ProbeGrid.combinedShare slots (fifo + separateHost) row
        unless hosts.isFinite && beforeHosts.isFinite && both ≤ hosts &&
            (hosts ≤ beforeHosts || agrees hosts beforeHosts) && beforeHosts ≤ 1 do
          throw (IO.userError "Invalid host pause exposure")
        headerHosts := headerHosts + hosts
        headerRaw := headerRaw + beforeHosts
        let extra := ProbeGrid.stormExposure cfg p pi d gate pairs
        let (work,starts) := ProbeGrid.mediumMoments pi gate pairs
        let medium := ProbeGrid.sendPairExposure cfg p d work starts
        let released := ProbeGrid.releasedExposure cfg p pi d gate pairs
        let charge (x : Float) := ProbeGrid.combinedShare slots (released + ProbeGrid.hostExposure cfg p d + x) row
        let atSend := charge 0
        let withMedium := charge medium
        let storms := charge extra
        let twice := charge (medium+shared)
        let pass := ProbeGrid.routePass pi gate pairs
        let keep := ProbeGrid.survivingExposure cfg p pi d gate pairs
        let restricted := ProbeGrid.combinedShare slots (released + keep) row
        let hostOnly := ProbeGrid.combinedShare slots (released + ProbeGrid.hostExposure cfg p d * pass + extra) row
        unless 0 ≤ pass && pass ≤ 1 && 0 ≤ restricted && restricted.isFinite &&
            agrees keep (medium + pass * (ProbeGrid.hostExposure cfg p d + shared/2)) &&
            (restricted ≤ hostOnly || agrees restricted hostOnly) &&
            (hostOnly ≤ storms || agrees hostOnly storms) do
          throw (IO.userError "Invalid route probability for host and channel exposure")
        selectedHosts := selectedHosts + hostOnly
        surviving := surviving + restricted
        unless [withMedium,storms,twice].all (fun x => x.isFinite && 0 ≤ x && x ≤ 1) &&
            agrees extra (medium+shared/2) && (released ≤ fifo || agrees released fifo) &&
            (atSend ≤ hosts || agrees atSend hosts) && atSend ≤ withMedium && withMedium ≤ storms && storms ≤ twice do
          throw (IO.userError "Invalid shared storm exposure")
        releasedHosts := releasedHosts + atSend
        headerMedium := headerMedium + withMedium
        headerStorms := headerStorms + storms
        repeatedChannel := repeatedChannel + twice
        let wide := ProbeGrid.combinedShare slots (including + ProbeGrid.slotExposure cfg p d fifoLoad fifoStarts) row
        unless [fifoLoad,fifoStarts,both,wide].all (fun x => x.isFinite && 0 ≤ x) &&
            extended ≤ both && (both ≤ wide || agrees both wide) && wide ≤ 1 do
          throw (IO.userError "Invalid FIFO pause exposure")
        headerFifo := headerFifo + both
        fullWidth := fullWidth + wide
        let mut clearTest := 0
        let mut coveredAt := n+1
        for t in [:n+1] do
          let q := ProbeGrid.exposureTest p d (z r) row slots k t
          let risk := ProbeGrid.selectedRisk slots (z r) (n-t) q
          let payment := row.cost t
          unless k ≤ q && risk.isFinite && payment.isFinite && (risk ≤ payment || agrees risk payment) do
            throw (IO.userError "Header test exceeds its exposure allowance")
          if payment ≥ 1 || agrees payment 1 then coveredAt := min coveredAt t
          else if t == 0 then clearTest := q+1
        if n > 0 && coveredAt > n then throw (IO.userError "Missing fully covered header row")
        let ahead := ProbeGrid.headerAhead cfg p (transit r)
        headerInfo := headerInfo.push (s!"r{r.val} handover ms {fmtF (1000*ahead) 6} slots {slots} " ++
          s!"fully paid at {coveredAt} other on clear history {clearTest}")
        let part := ProbeGrid.combinedShare count perSlot line
        unless [line.base,line.slope,part].all (fun x => x.isFinite && 0 ≤ x && x ≤ 1) do
          throw (IO.userError "Invalid affine probe allowance")
        joint := joint + part
        let mut full := n+1
        let mut clean := 0
        for t in [:n+1] do
          let price := line.cost t
          let required := ProbeGrid.exposureTest p d (z r) line count k t
          let risk := ProbeGrid.selectedRisk count (z r) (n-t) required
          unless k ≤ required && risk.isFinite && price.isFinite &&
              (risk ≤ price || agrees risk price) do
            throw (IO.userError "Probe test exceeds its exposure allowance")
          if price ≥ 1 || agrees price 1 then full := min full t
          else if t == 0 then clean := required+1
        unless full ≤ n do throw (IO.userError "All probe slots can be affected")
        profiles := profiles.push s!"r{r.val} slope {fmtF line.slope 9} fully paid at {full} other on clear history {clean}"
      joint := joint / R.toFloat
      let room := baseRoom - outageCost * joint
      unless room.isFinite && (v ≤ room || agrees v room) do
        throw (IO.userError "Joint pricing increased the probe allowance")
      IO.println (s!"{label} request combined at {fmtF (1000*d) 6} ms, " ++
        s!"selected {m}/{n} other minimum {k+1} joint slots/s {fmtF (fast*joint) 6} " ++
        s!"saved slots/s {fmtF (fast*(a+b-joint)) 6} remaining cost/s {fmtF room 6} " ++
        String.intercalate ", " profiles.toList ++
        " (fresh service, other obstacles and clock overlap open)")
      withStalls := withStalls / R.toFloat
      withoutGate := withoutGate / R.toFloat
      let stallBudget := baseRoom - outageCost * withStalls
      unless withStalls.isFinite && withoutGate.isFinite && stallBudget.isFinite &&
          joint ≤ withStalls && (withStalls ≤ withoutGate || agrees withStalls withoutGate) do
        throw (IO.userError "Invalid stall exposure allowance")
      IO.println (s!"{label} request stalls at {fmtF (1000*d) 6} ms, selected {m}/{n} other minimum {k+1} " ++
        s!"work per leg {fmtCharge meanStallWork 9} starts/s {fmtCharge meanStallStarts 9} " ++
        s!"extra slots/s {fmtF (fast*(withStalls-joint)) 6} total slots/s {fmtF (fast*withStalls) 6} " ++
        s!"RTT saved slots/s {fmtF (fast*(withoutGate-withStalls)) 6} remaining cost/s {fmtF stallBudget 6} " ++
        "(fresh service, obstacles without MAC stalls and clock overlap open)")
      headerPrice := headerPrice / R.toFloat
      headerStalls := headerStalls / R.toFloat
      IO.println (s!"{label} request header at {fmtF (1000*d) 6} ms, selected {m}/{n} other minimum {k+1} " ++
        s!"lookback s {fmtF (ProbeGrid.headerLookback p) 6} joint slots/s {fmtF (fast*headerPrice) 6} " ++
        s!"with stalls slots/s {fmtF (fast*headerStalls) 6} saved slots/s {fmtF (fast*(withStalls-headerStalls)) 6} " ++
        s!"remaining cost/s {fmtF (baseRoom-outageCost*headerStalls) 6} " ++
        s!"before rise credits {fmtF (baseRoom+switchRate cfg p 0-outageCost*headerStalls) 6} " ++
        s!"full source {fmtF (baseRoom+switchRate cfg p 0+rounding-outageCost*headerStalls) 6} " ++
        String.intercalate ", " headerInfo.toList ++
        " (fresh service, other obstacles and clock overlap open)")
      headerFifo := headerFifo / R.toFloat
      fullWidth := fullWidth / R.toFloat
      let balance := baseRoom + switchRate cfg p 0 + rounding - outageCost * headerFifo
      IO.println (s!"{label} request fifo at {fmtF (1000*d) 6} ms, selected {m}/{n} other minimum {k+1} " ++
        s!"extra slots/s {fmtF (fast*(headerFifo-headerStalls)) 6} total slots/s {fmtF (fast*headerFifo) 6} " ++
        s!"saved slots/s {fmtF (fast*(fullWidth-headerFifo)) 6} full source {fmtF balance 6} " ++
        "(service, obstacles without link pauses or MAC stalls and clock overlap open)")
      headerHosts := headerHosts / R.toFloat
      headerRaw := headerRaw / R.toFloat
      IO.println (s!"{label} request hosts at {fmtF (1000*d) 6} ms, selected {m}/{n} other minimum {k+1} " ++
        s!"work per host {fmtF (queueModulationRatio*hostWork) 9} starts/s {fmtF (queueModulationRatio*hostStarts) 9} " ++
        s!"extra slots/s {fmtF (fast*(headerHosts-headerFifo)) 6} total slots/s {fmtF (fast*headerHosts) 6} " ++
        s!"mixture saved slots/s {fmtF (fast*(headerRaw-headerHosts)) 6} " ++
        s!"full source {fmtF (baseRoom+switchRate cfg p 0+rounding-outageCost*headerHosts) 6} " ++
        "(service, storms, delays after release and clock overlap open)")
      headerStorms := headerStorms / R.toFloat
      selectedHosts := selectedHosts / R.toFloat
      surviving := surviving / R.toFloat
      releasedHosts := releasedHosts / R.toFloat
      headerMedium := headerMedium / R.toFloat
      repeatedChannel := repeatedChannel / R.toFloat
      IO.println (s!"{label} request storms at {fmtF (1000*d) 6} ms, selected {m}/{n} other minimum {k+1} " ++
        s!"channel load {fmtF rfWork 9} starts/s {fmtF rfStarts 9} " ++
        s!"release saved slots/s {fmtF (fast*(headerHosts-releasedHosts)) 6} " ++
        s!"medium slots/s {fmtF (fast*(headerMedium-releasedHosts)) 6} " ++
        s!"channel slots/s {fmtF (fast*(headerStorms-headerMedium)) 6} " ++
        s!"total slots/s {fmtF (fast*headerStorms) 6} saved slots/s {fmtF (fast*(repeatedChannel-headerStorms)) 6} " ++
        s!"full source {fmtF (baseRoom+switchRate cfg p 0+rounding-outageCost*headerStorms) 6} " ++
        "(service, clear-path kernel delays and clock overlap open)")
      let priorRoom := baseRoom + switchRate cfg p 0 + rounding - outageCost*headerStorms
      IO.println (s!"{label} request guarded at {fmtF (1000*d) 6} ms, selected {m}/{n} other minimum {k+1} " ++
        s!"full source {fmtF (priorRoom+guardSaving) 6} sync saving /s {fmtF guardSaving 6} " ++
        "(service, clear-path kernel delays and individual clock excess open)")
      IO.println (s!"{label} request interface at {fmtF (1000*d) 6} ms, selected {m}/{n} other minimum {k+1} " ++
        s!"half reserve us {fmtF (1e6 * remoteMean reserve) 6} varying ms {fmtF (1000*dynamic) 6} " ++
        s!"packet at cap and median scales us {fmtF (1e6*packet) 6} " ++
        s!"extra band slots/s {fmtF (fast*extraBand) 6} second moment slots/s {fmtF (fast*second) 6} " ++
        s!"order {pairs} NIC slots/s {fmtF (fast*nic) 6} " ++
        s!"full source {fmtF (priorRoom+guardSaving-outageCost*(extraBand+nic)) 6} " ++
        "(service, varying clear-path delays and individual clock excess open)")
      let pass := remoteMean fun r => ProbeGrid.routePass pi (min d (cut r)) pairs
      let room := priorRoom + guardSaving + outageCost*(headerStorms-surviving-extraBand-nic)
      IO.println (s!"{label} request surviving at {fmtF (1000*d) 6} ms, selected {m}/{n} other minimum {k+1} " ++
        s!"route mass bound {fmtF pass 9} host saved slots/s {fmtF (fast*(headerStorms-selectedHosts)) 6} " ++
        s!"channel saved slots/s {fmtF (fast*(selectedHosts-surviving)) 6} " ++
        s!"total slots/s {fmtF (fast*surviving) 6} full source {fmtF room 6} " ++
        "(service, varying clear-path delays and individual clock excess open)")
      reportBeaconBudget cfg p label pi d cut transit gate reserve z tilt pairs m k fast outageCost beforeProbes
      if a + b ≥ 1 then break

  let mut last := privateRate
  for k in [:n+1] do
    let rate := speakerMean fun r =>
      if cfg.host r == cfg.sender then 0
      else ProbeGrid.noiseRisk cfg p r d (.repeated (z r) k)
    let room := margin - outageCost * (band + rate + drops)
    unless rate.isFinite && (last ≤ rate || agrees last rate) && rate ≤ 1 && room.isFinite &&
        (k != 0 || (agrees rate privateRate && agrees room residual)) do
      throw (IO.userError "Invalid repeated failure allowance")
    let span := ProbeGrid.obstructionSpan p d k
    unless span.isFinite && 0 ≤ span do
      throw (IO.userError "Invalid separation between probe obstructions")
    IO.println (s!"{label} request repeated failures at {fmtF (1000*d) 6} ms, attempts {n} " ++
      s!"required {k+1} span ms {fmtF (span*1000) 6} private slots/s {fmtCharge (fast*rate) 6} " ++
      s!"remaining cost/s {fmtF room 6} (joint shortfall and repeated failures open)")
    let beforeSync := withoutSync - outageCost * (band + rate + drops)
    let base := ProbeGrid.base cfg p
    let scheduled := p.weights.sync * ProbeBand.sync base knownClock
    let separate := beforeSync - min syncCap scheduled
    unless [scheduled,beforeSync,separate].all (·.isFinite) && 0 ≤ scheduled do
      throw (IO.userError "Invalid separate service and synchronization price")
    -- Invert the same RMS price for the axis intercept. The other two
    -- open costs are zero only when reading this intercept.
    let overlap := if separate ≤ 0 then "none"
      else if p.weights.sync == 0 || syncCap < beforeSync then "any"
      else fmtCharge (1e6 * max 0 ((Float.sqrt (beforeSync / p.weights.sync) - Float.sqrt base)^2 -
        knownClock)) 6
    IO.println (s!"{label} request separate at {fmtF (1000*d) 6} ms, required {k+1} " ++
      s!"before sync /s {fmtF beforeSync 6} known sync /s {fmtF (min syncCap scheduled) 6} " ++
      s!"remaining cost/s {fmtF separate 6} overlap limit ms² {overlap} " ++
      "(fresh service, physical failures and clock overlap open)")
    -- The second threshold is used only to price high drop logits.
    -- Sweep fractions of the first threshold at the attempt resolution.
    let screen (width : Nat) : IO (Float × Nat) := do
      let mut best := drops
      let mut idx := n+1
      for i in [1:n+1] do
        let share := speakerMean fun r =>
          let y := z r * (i.toFloat / (n+1).toFloat)
          ProbeGrid.screenedDropShare cfg p r pi d (cut r) (z r) (tilt r) y (slope y) k width
        unless share.isFinite && 0 ≤ share && share ≤ drops do
          throw (IO.userError "Invalid screened drop allowance")
        if share < best then
          best := share
          idx := i
      return (best,idx)
    let (best,idx) ← screen 0
    let screened := separate + outageCost * (drops - best)
    unless screened.isFinite && separate ≤ screened do
      throw (IO.userError "Invalid margin after screening ordinary drops")
    IO.println (s!"{label} request screened at {fmtF (1000*d) 6} ms, required {k+1} " ++
      s!"threshold fraction {idx}/{n+1} drop slots/s {fmtF (fast*best) 6} " ++
      s!"saved slots/s {fmtF (fast*(drops-best)) 6} remaining cost/s {fmtF screened 6} " ++
      "(fresh service, physical failures and clock overlap open)")
    if rate == 1 || k == n then break
    -- Use only the count test. Spending more of the available margin
    -- on short outages reduces the residual to repeated disturbances.
    for paid in [1:k] do
      let duration := ProbeGrid.serviceSpan p d k 0 paid
      let needed := ProbeGrid.residualCount k paid
      let share := speakerMean fun r => ProbeGrid.sustainedShare cfg p r duration (work r)
      let after := screened - outageCost * share
      unless needed + paid == k && 0 < duration && duration ≤ span &&
          0 ≤ share && share ≤ 1 && after.isFinite && after ≤ screened do
        throw (IO.userError "Invalid service allowance for repeated disruptions")
      let rises := (needed+1)/2
      let other := ProbeGrid.otherCount k paid rises
      let ceiling := if after ≤ 0 then "none"
        else if outageCost == 0 then "any" else fmtF (100*after/(outageCost*windows.toFloat)) 8
      unless 0 < rises && 0 < other && other ≤ 2 && 0 < pad && 0 < windows && pad < length do
        throw (IO.userError "Invalid fixed-window outage count")
      IO.println (s!"{label} request recurrent at {fmtF (1000*d) 6} ms, required {k+1} " ++
        s!"paid steps {paid} service ms {fmtF (duration*1000) 6} " ++
        s!"other failures + twice new outage inputs ≥ {needed} " ++
        s!"service slots/s {fmtF (fast*share) 6} remaining cost/s {fmtF after 6} " ++
        s!"rises {rises} or other {other} windows {windows} length s {fmtF length 6} " ++
        s!"rise probability limit (%) {ceiling} (other open costs set to zero)")
    -- Keep the count requirement. Also exclude one short cluster
    -- anywhere in the probe interval, including one touching either end.
    let mut strongest : Option (Float × Nat × Float × Float × Nat) := none
    for width in [k+1:n+1] do
      let spread := ProbeGrid.serviceSpan p d k width width
      let joint := speakerMean fun r =>
        if cfg.host r == cfg.sender then 0
        else ProbeGrid.noiseRisk cfg p r d (.repeated (z r) k width)
      let (cover,i) ← screen width
      let left := separate + outageCost * (drops - cover - (joint - rate))
      unless [spread,joint,left].all (·.isFinite) && span ≤ spread && rate ≤ joint && joint ≤ 1 &&
          best ≤ cover && (left ≤ screened || agrees left screened) do
        throw (IO.userError "Invalid cluster allowance")
      IO.println (s!"{label} request cluster at {fmtF (1000*d) 6} ms, required {k+1} " ++
        s!"width {width} span ms {fmtF (span*1000) 6} to {fmtF (spread*1000) 6} " ++
        s!"threshold fraction {i}/{n+1} private slots/s {fmtCharge (fast*joint) 6} " ++
        s!"drop slots/s {fmtF (fast*cover) 6} remaining cost/s {fmtF left 6} " ++
        "(fresh service, dispersed failures and clock overlap open)")
      let share := speakerMean fun r => ProbeGrid.sustainedShare cfg p r spread (work r)
      let after := left - outageCost * share
      unless 0 ≤ meanWork && meanWork ≤ ProbeGrid.outageLoad &&
          0 ≤ share && share ≤ 1 && after.isFinite && after ≤ left do
        throw (IO.userError "Invalid sustained outage allowance")
      if strongest.all (fun t => t.1 < after) then
        strongest := some (after,width,spread,share,i)
      if joint == 1 then break
    if let some (after,width,spread,share,i) := strongest then
      let full := speakerMean fun r => ProbeGrid.sustainedShare cfg p r spread ProbeGrid.outageLoad
      unless share ≤ full do throw (IO.userError "Route cutoff increased the outage charge")
      IO.println (s!"{label} request sustained at {fmtF (1000*d) 6} ms, required {k+1} " ++
        s!"width {width} span ms {fmtF (spread*1000) 6} threshold fraction {i}/{n+1} " ++
        s!"history s {fmtF (ProbeGrid.historyDuration cfg p) 6} work per leg s/s " ++
        s!"{fmtF (ProbeGrid.outageLoad : Float) 9} inside cutoffs {fmtF meanWork 9} " ++
        s!"sustained slots/s {fmtF (fast*share) 6} saved slots/s {fmtF (fast*(full-share)) 6} " ++
        s!"remaining cost/s {fmtF after 6} (fresh service, failures across a clear instant and clock overlap open)")
    last := rate

/-- The grid is only for reporting. No cut enters the policy. -/
private def reportTransit (cfg : AlgConfig (Fin H) R Float) (params : DerivedParams Float)
    (label : String) (o : Options) : IO Unit := do
  let pi := Float.acos (-1)
  let pairs := o.cdfPairs
  let weights := params.weights
  let missed := weights.missed
  let (pDrop,pRetry) : Float × Float := densityLossCaps pi
  let slow := cfg.rate / Float.exp maxClockLogRateK
  let share := ((List.finRange R).filter fun r => cfg.host r != cfg.sender).length.toFloat / R.toFloat
  let queues := ((List.finRange R).foldl (fun y r =>
    y + supplyQueueRate cfg.rate cfg.capBlock (cfg.host r == cfg.sender)) 0.0) / R.toFloat
  let quiet := share * (pDrop + pRetry) * slow
  let joint := queues + quiet
  unless joint.isFinite && 0 ≤ queues && 0 ≤ quiet do throw (IO.userError "Invalid joint deadline rates")
  IO.println (s!"{label} jitter mean multiplier bound {fmtF (jitterVolatility (1 : Float)) 9} " ++
    s!"peak {fmtF (Float.exp 1) 9}")
  IO.println (s!"{label} joint deadline frames/s queues {fmtF queues 6} quiet losses {fmtF quiet 6} " ++
    s!"total {fmtF joint 6} weighted {fmtF (weights.missed * joint) 6} " ++
    s!"prefix less joint charges {fmtF (max 0 (slow-joint)) 6} before propagation and quiet lateness")
  let (stallWork,stallStarts) : Float × Float := stallMoments
  let exposed := share * stallRate cfg.rate cfg.capBlock
  unless exposed.isFinite && 0 ≤ exposed do throw (IO.userError "Invalid MAC stall allowance")
  IO.println (s!"{label} MAC stall load {fmtF stallWork 9} starts/s {fmtF stallStarts 9} " ++
    s!"quiet lateness exposed ≤ {fmtF exposed 6} frames/s weighted {fmtF (weights.missed*exposed) 6} " ++
    "(excludes other sources of lateness)")
  let mut price := joint + exposed
  let factor := fun α => fmtF (Transit.cutFactor pi α pairs) 6
  IO.println (s!"{label} transit marginal factors beacon {factor population.beaconLoad.slope} " ++
    s!"pair {factor population.pairWander.slope} direction {fmtF (Transit.orderFactor pi population.directionWander.slope pairs) 6} " ++
    s!"jump {factor population.routeJump.slope} link {factor population.linkJitter.slope} " ++
    s!"packet {factor population.packetJitter.slope} slot {factor population.retrySlot.slope} " ++
    s!"slot with odds {factor (Transit.retryExposure : Unisono.Spec.Exposure Float).slope}")
  IO.println (s!"{label} retry drivers mean factor {fmtF Transit.retryDrivers 9} " ++
    s!"peak {fmtF (Float.exp ((population.linkFailureMod.abs+population.channelFailureMod.abs)/2)) 9} " ++
    s!"backoff factor {fmtF (Transit.retryFactor population.failureCap population.retryLimit).2 9}")
  -- Reuse each speaker's wire gates throughout the threshold sweep.
  let gatesBySpeaker := Vector.ofFn fun j : Fin R => transitGates pi (o.transit cfg j) pairs
  for j in List.finRange R do
    if cfg.host j != cfg.sender then
      let τ := o.transit cfg j
      let gates := gatesBySpeaker.get j
      let b := gates.fallback
      let v := Transit.means pi b pairs
      let linkSlope := population.linkJitter.slope
      let hostSlope := population.hostJitter.slope
      let marginalLink := Transit.cutFactor pi linkSlope pairs * admittedNetExpUpper pi linkSlope b
      let marginalHost := admittedNetExpUpper pi hostSlope b
      let jointLink := Transit.gatedMoment pi linkSlope b pairs true
      let jointHost := Transit.gatedMoment pi hostSlope b pairs false
      unless [jointLink,jointHost].all (fun x => x.isFinite && 0 ≤ x) &&
          jointLink ≤ marginalLink && jointHost ≤ marginalHost do
        throw (IO.userError "Invalid ordered RTT moment")
      IO.println (s!"{label} transit jitter moments r{j.val} at fallback gate " ++
        s!"link marginal {fmtF marginalLink 8} selected {fmtF jointLink 8} " ++
        s!"host marginal {fmtF marginalHost 8} selected {fmtF jointHost 8}")
      let worst := Transit.retryWorst pi b pairs
      let adjusted := Transit.retryAdjusted pi b pairs
      unless 0 ≤ v.retry && v.retry == min worst adjusted && v.retry.isFinite do
        throw (IO.userError "Invalid retry bound at the transmission cutoff")
      IO.println (s!"{label} retry r{j.val} mean bounds µs worst {fmtF (1e6*worst) 4} " ++
        s!"with failure odds {fmtF (1e6*adjusted) 4} used {fmtF (1e6*v.retry) 4} " ++
        s!"reduction before propagation layers frames/s {fmtF (slow*(worst-v.retry)/(τ-b)) 6}")
      let previousTail := forcedMuteProbUpper pi b pairs
      let tail := Transit.routeTail pi b pairs
      let marginal := endpointRttTail pi b pairs
      let previous := if population.rtt.slope ≤ 0 then marginal else marginal * (2-marginal)
      unless 0 ≤ tail && tail ≤ previousTail && previousTail ≤ previous &&
          (population.rtt.slope ≤ 0 || agrees (previousTail + bothRttLower pi b pairs) 1) do
        throw (IO.userError "Inconsistent shared propagation probability")
      IO.println (s!"{label} shared RTT r{j.val} at fallback gate ms {fmtF (1000*b) 6} " ++
        s!"tail before {fmtF previous 12} shared {fmtF previousTail 12} after {fmtF tail 12} " ++
        s!"strip reduction frames/s at fixed gate {fmtF (slow*(previousTail-tail)) 6}")
      let q := Transit.late pi τ b pairs
      let initial := Transit.singleLeg pi τ 1 b pairs
      unless 0 < b && b < τ && q.isFinite && initial.isFinite && 0 ≤ tail &&
          0 ≤ q && q ≤ min 1 initial do
        throw (IO.userError "Invalid transit estimate")
      let directed := Transit.directedLate pi τ gates pairs
      let central := Transit.directedLate pi τ ⟨b,gates.steps.take 1⟩ pairs
      unless gates.steps.all (fun (x,g) => x.isFinite && 0 < g && Transit.forwardShare x * g < τ) &&
          directed.isFinite && 0 ≤ directed && (directed ≤ q || agrees directed q) do
        throw (IO.userError "Invalid directional transit bound")
      price := price + directed * slow / R.toFloat
      IO.println (s!"{label} transit r{j.val} RTT gate ms {fmtF (1000*b) 6} " ++
        s!"remaining ms {fmtF (1000*(τ-b)) 6} mean caps µs NIC {fmtF (1e6*v.nic) 4} " ++
        s!"beacon {fmtF (1e6*v.beacon) 4} route {fmtF (1e6*v.route) 4} host {fmtF (1e6*v.host) 4} " ++
        s!"link {fmtF (1e6*v.link) 4} retry {fmtF (1e6*v.retry) 4} total {fmtF (1e6*v.total) 4} " ++
        s!"initial RTT tail frames/s {fmtF (slow*tail) 6} delay frames/s {fmtF (slow*(initial-tail)) 6}")
      IO.println (s!"{label} propagation layers r{j.val} steps {pairs} frames/s " ++
        s!"initial {fmtF (slow*initial) 6} capped {fmtF (slow*min 1 initial) 6} " ++
        s!"layered {fmtF (slow*q) 6} reduction {fmtF (slow*(min 1 initial-q)) 6}")
      IO.println (s!"{label} full wire allowance r{j.val} above RTT ms {fmtF (1000*gates.longest) 6}")
      IO.println (s!"{label} directional r{j.val} frames/s full RTT {fmtF (slow*q) 6} " ++
        s!"central {fmtF (slow*central) 6} gates {gates.steps.length} directed {fmtF (slow*directed) 6} " ++
        s!"reduction {fmtF (slow*(q-directed)) 6}")
  IO.println (s!"{label} transit debit frames/s {fmtF price 6} weighted {fmtF (missed * price) 6} " ++
    s!"prefix less debit {fmtF (max 0 (slow-price)) 6} " ++
    "(Float bound on original delivery, receiver service still open)")
  let tail := Higher.tailRate missed cfg.rate price
  unless tail.isFinite && 0 ≤ tail && tail ≤ missed * cfg.rate &&
      agrees tail (missed * cfg.rate * min 1 (price / slow)) do
    throw (IO.userError "Invalid timer delivery price")
  IO.println (s!"{label} timer receipt tail /s {fmtF tail 6} per unit exposure " ++
    s!"from {fmtF (missed * cfg.rate) 6}, before other eligibility and continuation costs")
  let (sync,_,_) := timingCharges cfg params weights pi pairs
  let rises := switchRate cfg params 0
  let fixed := serviceFixedCost cfg params weights pairs
  let gain := params.playout.gain
  let ds := probeDeadlines params cfg.blockDur pairs
  let knownClock := ProbeGrid.scheduledMoment cfg params pi pairs (fun _ => ds)
    (probeThreshold cfg params) 0
  let original := min sync (weights.sync * ProbeBand.sync (ProbeGrid.base cfg params) knownClock)
  let floor := ProbeGrid.guardFloor cfg params pairs (fun _ => ds)
  let guard := syncRadius cfg params
  let factor := ProbeGrid.guardFactor guard floor
  let noise := speakerMean fun r => ProbeGrid.noiseEnergy cfg params r (probeThreshold cfg params r) ds
  let device := ProbeGrid.deviceBase cfg params
  let guarded := ProbeGrid.guardedMoment cfg params pi pairs (fun _ => ds) noise
  let shifted := weights.sync * ProbeBand.sync device guarded
  let timing := min original shifted
  unless [floor,guard,factor,noise,device,guarded,shifted,original].all
      (fun x => x.isFinite && 0 ≤ x) && 0 < floor && 1 ≤ factor &&
      agrees guarded (ProbeGrid.guardedMoment cfg params pi pairs (fun _ => ds) 0 + factor*noise) do
    throw (IO.userError "Invalid guard and probe accounting")
  IO.println (s!"{label} guard mixed ms {fmtF (1000*guard) 6} floor ms {fmtF (1000*floor) 6} " ++
    s!"factor {fmtF factor 9} device ms² {fmtF (1e6*device) 6} path with guard and noise ms² {fmtF (1e6*guarded) 6} " ++
    s!"sync /s original {fmtF original 6} shifted {fmtF shifted 6} minimum {fmtF timing 6} " ++
    s!"saving /s {fmtF (original-timing) 6} (zero clock excess intercept, both excess rates open)")
  let width := PaceEnvelope.radius params.knobs.speedBound gain
  unless [knownClock,timing,width].all (fun x => x.isFinite && 0 ≤ x) do
    throw (IO.userError "Invalid pace envelope or probe clock second moment")
  let need := if 0 < missed then fmtCharge ((fixed+timing)/missed) 6 else "none"
  IO.println (s!"{label} pace envelope gain {fmtF gain 9} pace radius frames {fmtF width 6} " ++
    s!"steady allowance frames {fmtF (4*width) 6} ms {fmtF (4000*width/cfg.rate) 9} " ++
    s!"cost/s {fmtF (fixed+timing) 6} required plays/s {need} " ++
    "(zero overlap intercept, both prior rates open)")
  let left := missed*slow - (fixed + missed*price + rises)
  unless [rises,fixed,sync].all (fun x => x.isFinite && 0 ≤ x) && left.isFinite do
    throw (IO.userError "Invalid charge for delivery and buffer increases")
  IO.println (s!"{label} after rises /s fixed excluding sync {fmtF fixed 6} " ++
    s!"transit {fmtF (missed*price) 6} rises {fmtF rises 6} " ++
    s!"budget for sync and remaining cost {fmtF left 6} " ++
    s!"after admission sync cap {fmtF (left-sync) 6} (prior remaining cost open)")
  let (a,b,rms) := readingSplit cfg params
  let sensor := Readout.deviceCharge weights a b rms
  let readFixed := addOutputCosts cfg params weights sensor
  let beforeReading := missed*(slow-price) - readFixed
  unless 0 < a && 0 < b && a.isFinite && b.isFinite && beforeReading.isFinite &&
      0 ≤ sensor && sensor ≤ readFixed do
    throw (IO.userError "Invalid receiver device budget")
  IO.println (s!"{label} reading price /s sync ratio {fmtF a 9} tracking ratio {fmtF b 9} " ++
    s!"device {fmtF sensor 9} including outputs {fmtF readFixed 9} " ++
    s!"before probes and clipping {fmtF beforeReading 9} (receiver balance open)")
  let (ratio,baseCost) := clockSplit cfg params
  let perMsSq := weights.sync * ProbeBand.receiverPart ratio 1e-6
  unless ratio.isFinite && 0 < ratio && baseCost.isFinite && 0 ≤ baseCost &&
      perMsSq.isFinite && 0 ≤ perMsSq && (left-baseCost).isFinite do
    throw (IO.userError "Invalid joint clock and delivery price")
  IO.println (s!"{label} joint clock and delivery /s ratio {fmtF ratio 9} " ++
    s!"fixed sync {fmtF baseCost 6} per ms² {fmtF perMsSq 6} " ++
    s!"margin {fmtF (left-baseCost) 6} (prior joint shortfall open)")
  let quota := RequestBuffer.quota cfg.rate cfg.capBlock
  for j in List.finRange R do
    if cfg.host j != cfg.sender then
      let age := RequestBuffer.syncAge cfg params j (o.transit cfg j)
      let limit := params.knobs.syncWin
      let mut count := 0
      unless (age 0).isFinite && limit.isFinite && age 0 < age 1 do
        throw (IO.userError "Invalid receiver clock age")
      while age count ≤ limit do count := count+1
      IO.println (s!"{label} request clock r{j.val} age ms {fmtF (1000*age 0) 6} " ++
        s!"window ms {fmtF (1000*limit) 6} protected intervals per ready original {count}")
  let gross := slow * RequestBuffer.fraction cfg.rate cfg.capBlock
  let erased := (serviceLimits cfg weights).1
  let fits := (List.finRange R).all fun j => RequestBuffer.fits cfg params j (o.transit cfg j)
  if fits && 0 < R then
    let available := max 0 (gross-price-erased)
    let margin := left-baseCost-missed*(slow-gross)
    -- Transit.controller_add_beacons_le uses all source slots. Only
    -- the fresh-slot count uses the rounded quota. Price clock error
    -- at C_best(0, 0) and leave the excess and service balance open.
    let beforeProbes := missed*(slow-price) - (fixed+timing)
    unless quota ≤ cfg.capBlock && available.isFinite && margin.isFinite do
      throw (IO.userError "Invalid receiver cache rate")
    IO.println (s!"{label} request buffer quota {quota}/{cfg.capBlock} slots/s gross {fmtF gross 6} " ++
      s!"closed {fmtF erased 6} available {fmtF available 6} margin {fmtF margin 6} " ++
      "(Float evaluation, unused windows and clock error still open)")
    let fast := cfg.rate * Float.exp maxClockLogRateK
    let start := (min params.knobs.maxReplyLag params.knobs.maxLat / cfg.blockDur).ceil.toUInt64.toNat
    let usable := (List.finRange R).all fun j => cfg.host j == cfg.sender ||
      (RequestBuffer.syncAge cfg params j (o.transit cfg j) 0 ≤ params.knobs.syncWin &&
        ProbeGrid.handoverDelay cfg (o.transit cfg j) ≤
        Float.exp maxClockLogRateK * ProbeGrid.remoteLag cfg params j + outputSyncAge cfg params j)
    let cut (r : Fin R) := (gatesBySpeaker.get r).longest
    -- The first grid point covering the wire cutoff avoids paying the
    -- propagation band while leaving room for more attempts.
    let covered := ds.find? fun d => (List.finRange R).all fun r =>
      cfg.host r == cfg.sender || cut r ≤ d
    -- Sample admissible proof deadlines near the top of the grid.
    -- Using the same cutoff for the two paths removes the propagation band.
    if let some top := ds.getLast? then
      for d in ds.filter (fun d => top / 2 ≤ d) do
        if usable && ProbeGrid.admits cfg params start (ProbeGrid.exchangePrice params d) then
          reportProbeDelay cfg params label pi d gatesBySpeaker (o.transit cfg) pairs
            fast (gross-price-erased) beforeProbes (missed*(slow-price) - (fixed+baseCost)) beforeReading
    for d in ([cfg.blockDur] ++ covered.toList ++ ds.getLast?.toList).eraseDups do
      let exchange := ProbeGrid.exchangePrice params d
      if usable && ds.contains d && ProbeGrid.admits cfg params start exchange then
        let room := (gross-price-erased) / fast
        let outageCost := missed * fast
        let lower := minPongRtt (ProbeGrid.replyLag params d)
        unless lower.isFinite && lower ≤ 0 && room.isFinite && outageCost.isFinite do
          throw (IO.userError "Invalid probe coverage allowance")
        IO.println (s!"{label} request probes delay ms {fmtF (1000*d) 6} price ms {fmtF (1000*exchange) 6} " ++
          s!"first block {start} signed RTT lower bound ms {fmtF (1000*lower) 6} " ++
          s!"fresh cached slots/s before outages {fmtF available 6} " ++
          s!"outage share for positive rate < {fmtF (100*room) 6}%")
        IO.println (s!"{label} request savings test at {fmtF (1000*d) 6} ms, cost/s " ++
          s!"fresh idle and clock shortfall + {fmtF outageCost 6} * outage share < {fmtF margin 6} " ++
          "(both prior terms open)")
        let band := speakerMean fun r => if cfg.host r == cfg.sender then 0
          else ProbeGrid.pathBand pi d (cut r) pairs
        for retry in [false, true] do
          let budget (r : Fin R) :=
            let z := probeThreshold cfg params r d
            if retry then ProbeGrid.MarkBudget.retry z else .ordinary z
          let privateRate := speakerMean fun r => if cfg.host r == cfg.sender then 0
            else ProbeGrid.noiseRisk cfg params r d (budget r)
          let explicit := speakerMean fun r =>
            ProbeGrid.admissionShare cfg params r pi d (cut r) (budget r) pairs
          let residual := margin - outageCost * explicit
          unless [band,privateRate,explicit].all (fun x => x.isFinite && 0 ≤ x) &&
              agrees explicit (band + privateRate) && residual.isFinite do
            throw (IO.userError "Invalid cost of outstanding probe attempts")
          let name := if retry then "attempts including retry exhaustion" else "attempts"
          IO.println (s!"{label} request {name} at {fmtF (1000*d) 6} ms, " ++
            s!"base RTT band slots/s {fmtF (fast*band) 6} " ++
            s!"private extremes slots/s {fmtCharge (fast*privateRate) 9} " ++
            s!"joint shortfall + {fmtF outageCost 6} * remaining outage share < {fmtF residual 6} " ++
            "(both prior terms open)")
        reportOrdinaryDrops cfg params label pi d cut (o.transit cfg) pairs fast band available margin outageCost
          (left - missed*(slow-gross)) knownClock sync (missed*(slow-gross)) (original-timing) beforeProbes
      else
        IO.println s!"{label} request probes unavailable at {fmtF (1000*d) 6} ms"
  else
    IO.println s!"{label} request buffer bound unavailable for this deployment or deadline"
  reportProbeExchanges label cfg params weights pairs left true

private def runWeightProfile (cfg : AlgConfig (Fin H) R Float) (la : Nat) (tkn : TightKnobs Float)
    (o : Options) (label : String) (weights : EvalWeights Float) (replayReports : Bool) : IO (List PlaybackSample) := do
  let w : Window := ⟨o.warm.toFloat,(o.warm+o.seconds).toFloat,o.drain.toFloat⟩
  unless w.drain > Float.exp maxClockLogRateK / cfg.rate do
    throw (IO.userError "Drain must exceed the maximum output period")
  let params := deriveParams cfg la weights tkn
  let scale := (max 1 R).toFloat * o.seconds.toFloat
  let intervals (t : Trial) := (t.gaps.map (fun g : OutputGaps =>
    g.checked.service.certified)).sum.toFloat / scale
  let advances (t : Trial) := weights.missed * (t.gaps.map OutputGaps.issuedAdvance).sum / scale
  reportRenewalForecast cfg params label
  let frames := params.playout.lagFrames
  let gate := tkn.lqrGateFrac * params.syncErrGate
  let budget := tkn.speedBound * (weights.missed * cfg.rate)
  let d := frames.toFloat / cfg.rate
  let next := (frames+1).toFloat / cfg.rate
  let price (x : Float) := x * (weights.latency + staticPrice R weights * x)
  unless 0 < params.syncBudget && (forecastMissPrice cfg params).isFinite &&
      restartBudgetValid tkn.speedBound weights.missed budget do
    throw (IO.userError "These weights overflow or underflow the controller's Float arithmetic")
  unless restartFits gate budget cfg.rate price frames do
    throw (IO.userError "Restart lag violates the gate, price or frame rounding rule")
  IO.println (s!"{label} restart lag {frames} frames {fmtF (1e3*d) 6} ms " ++
    s!"gate {fmtF (1e3*gate) 6} ms marginal price {fmtF (price d) 9} " ++
    s!"budget {fmtF budget 9} next frame {fmtF (price next) 9}")
  let mass := cfg.capBlock * tkn.priorBlocks
  let reserve := commandReserve weights.missed mass
  IO.println (s!"{label} command transfer with callback refunds, prefix overcharge ≤ " ++
    s!"{fmtF reserve 6} per speaker, ≤ {fmtF (reserve/o.seconds.toFloat) 6} /s at " ++
    s!"{o.seconds} s, long-run transfer error 0, excludes prediction cost and skips.")
  IO.println (s!"{label} command prediction mass {mass} slots, prefix undercharge ≤ " ++
    s!"{fmtF reserve 6} per speaker, ≤ {fmtF (reserve/o.seconds.toFloat) 6} /s at " ++
    s!"{o.seconds} s, vanishes in the long run. Separate callback and skip charges.")
  let factor : Float := commandScoreFactor mass
  IO.println (s!"{label} command prediction squared error per switch ≤ {fmtF factor 9}, " ++
    s!"long-run per-slot ceiling {fmtF (square (factor/2)) 9}, " ++
    s!"prefix allowance ≤ {mass+1}, before late callback erasures")
  let rx ← reportReceiver cfg label weights
  let (capture,room) ← reportCapture cfg tkn.speedBound la label weights o.cdfPairs
  let age := frameDrain cfg params
  unless age.isFinite && age ≥ 0 do throw (IO.userError "Invalid frame observation limit")
  IO.println s!"{label} frame replay limit {fmtF age 6} s after score end"
  if o.warm == 0 || o.limitsOnly then
    reportComparison label cfg params o.seconds.toFloat (max rx capture) weights o.cdfPairs (o.transit cfg)
  if o.warm == 0 then
    let drain := max age w.drain
    let endTime := w.stop + drain
    let count := handoversThrough cfg endTime
    let allowance := weights.roughness * roughnessDrainCap cfg.rate tkn.speedBound drain / w.stop
    let frames := cfg.rate * Float.exp maxClockLogRateK * endTime
    unless allowance.isFinite && 0 ≤ allowance &&
        (count-1).toFloat * cfg.capBlock.toFloat < frames &&
        frames ≤ count.toFloat * cfg.capBlock.toFloat do
      throw (IO.userError "Invalid Bellman handover cutoff or terminal charge")
    IO.println (s!"{label} Bellman prefix {handoversThrough cfg w.stop} handovers through score, " ++
      s!"{count} through {fmtF drain 6} s drain, terminal loss at most {fmtF allowance 14} /s")
  let tailCap := roughnessDrainCap cfg.rate tkn.speedBound w.drain
  let pending (t : Trial) := tailCap * t.result.pending.toFloat /
    ((max 1 R).toFloat * o.seconds.toFloat)
  let chargedCosts (t : Trial) := {t.result.costs with
    roughness := t.result.costs.roughness + pending t}
  let averageCosts (trials : List Trial) (v : Trial → CostVec Float) :=
    ((trials.map fun t => (v t).scale t.weight).foldl CostVec.add CostVec.zero).scale
      (1/o.runs.toFloat)
  let runPlayback : IO (List Trial) := do
    let trials ← collectTrials cfg params w o label pending
    let mean := summarizeShifted trials 0
    IO.println s!"{label} weighted total {mean (fun t => t.result.costs.weightedSum weights)}"
    -- Mirror Bellman.cost_add_credit_le at the controller's own prices.
    -- Keep each draw signed. A loss on one path offsets gains on others.
    let earned (t : Trial) := weights.missed * (t.silenceRate - t.result.muted)
    let debit (t : Trial) :=
      ({chargedCosts t with missed := t.result.resumeLimit}).weightedSum weights
    let billed (t : Trial) :=
      ({chargedCosts t with missed := t.result.muted + t.result.resumeLimit}).weightedSum weights
    for t in trials do
      let allowance := billed t
      unless allowance.isFinite && (earned t).isFinite && (debit t).isFinite &&
          t.result.skipped ≤ t.result.resumeLimit && t.result.muted ≤ t.silenceRate &&
          (chargedCosts t).weightedSum weights ≤ allowance do
        throw (IO.userError "Invalid accepted-output credit or skipped-frame allowance")
    IO.println (s!"{label} joint playback estimate /s credit {mean earned} debit {mean debit} " ++
      s!"signed saving {mean (fun t => earned t - debit t)} charged {mean billed} " ++
      s!"silence {mean (fun t => weights.missed * t.silenceRate)}")
    let credit (t : Trial) := weights.missed *
      (t.gaps.map (fun g : OutputGaps => g.checked.credit)).sum.toFloat / scale
    IO.println (s!"{label} callback coverage /s credit {mean credit} " ++
      s!"uncredited plays {mean (fun t => earned t - credit t)} " ++
      s!"signed saving {mean (fun t => credit t - debit t)}")
    let secured (t : Trial) := weights.missed *
      (t.gaps.map (fun g : OutputGaps => g.checked.coveredSlots)).sum.toFloat / scale
    IO.println (s!"{label} run coverage /s credit {mean secured} " ++
      s!"uncredited plays {mean (fun t => earned t - secured t)} " ++
      s!"signed saving {mean (fun t => secured t - debit t)}")
    let fixedMask (t : Trial) := weights.missed * t.result.muted
    IO.println (s!"{label} play/mute estimate /s callbacks {mean (·.gapRates.callback)} " ++
      s!"availability {mean fun t => t.gapRates.restricted - t.gapRates.callback} " ++
      s!"skips {mean fun t => weights.missed*t.result.skipped}")
    IO.println (s!"{label} delivery part of availability /s " ++
      s!"value {mean fun t => t.gapRates.restricted-t.gapRates.other} " ++
      s!"other rejections {mean fun t => t.gapRates.other-t.gapRates.callback}")
    if o.windows then
      IO.println (s!"{label} physical buffer rises /s full value {mean (·.gapRates.riseValue)} " ++
        s!"full charge {mean (·.gapRates.riseBill)} inner value {mean (·.gapRates.coreValue)} " ++
        s!"inner charge {mean (·.gapRates.coreBill)} (charges include warm-up)")
      IO.println (s!"{label} delivery and switch gap /s extra forced slots {mean (·.extraBlocked)} " ++
        s!"value {mean fun t => t.blockedRates.restricted-t.blockedRates.other} " ++
        s!"other rejections {mean fun t => t.blockedRates.other-t.blockedRates.callback}")
      IO.println (s!"{label} ordered delivery /s grid {mean fun t =>
        t.gapRates.gridValue-t.gapRates.other} early cap {mean (·.gapRates.earlyCost)} " ++
        s!"slack cap {mean (·.gapRates.slackCost)} actual {mean fun t =>
          t.gapRates.restricted-t.gapRates.other} " ++
        s!"unused {mean fun t => t.gapRates.gridValue+t.gapRates.earlyCost-t.gapRates.restricted}")
      IO.println (s!"{label} scheduled delivery /s earliest {mean fun t =>
        t.gapRates.scheduledValue-t.gapRates.other} " ++
        s!"combined {mean fun t => t.gapRates.restricted-t.gapRates.other+t.gapRates.priceSlack} " ++
        s!"unused {mean (·.gapRates.priceSlack)} error cap {mean (·.gapRates.errorCap)}")
      IO.println (s!"{label} play/mute forecast at request /s " ++
        s!"muted {mean (·.forecast)} actual {mean (·.result.muted)} " ++
        s!"price {mean fun t => weights.missed*t.forecast} " ++
        s!"coverage error {mean fun t => weights.missed*(t.result.muted-t.forecast)}")
      IO.println (s!"{label} service intervals /s {mean intervals} " ++
        s!"issued credit lower estimate {mean fun t => weights.missed * intervals t} " ++
        "(finite window only, prior rate open)")
      let claims (f : BlockClaims → Nat) (t : Trial) := (t.gaps.map (fun g : OutputGaps =>
        f g.checked.service.claims)).sum.toFloat / scale
      IO.println (s!"{label} single-block opportunities /s offered {mean (claims (·.offered))} " ++
        s!"gross {mean (claims (·.gross))} visible {mean (claims (·.visible))} " ++
        "(finite window only, gross still includes overwritten and lost originals)")
      let issued (t : Trial) := t.commands.issuedCredit weights.missed t.silenceRate
      let rendered (t : Trial) := weights.missed*t.silenceRate - t.gapRates.restricted
      let charged (t : Trial) := (chargedCosts t).weightedSum weights - t.gapRates.restricted
      let loss (t : Trial) := t.gapRates.restricted - t.commands.commandCeiling
      IO.println (s!"{label} clean playback credit /s rendered {mean rendered} " ++
        s!"remaining charges {mean charged} net {mean fun t => rendered t - charged t} " ++
        s!"issued net low {mean fun t => rendered t - charged t + loss t} high {mean fun t =>
          weights.missed*t.silenceRate - t.commands.commandFloor - charged t}")
      IO.println (s!"{label} command windows /s cost low {mean (·.commands.commandFloor)} " ++
        s!"high {mean (·.commands.commandCeiling)} erased low {mean loss} high {mean fun t =>
          t.gapRates.restricted-t.commands.commandFloor} callback ceiling {mean (·.gapRates.callback)}")
      for t in trials do
        let (lo,hi) := issued t
        let tol := 1e-8 * (1+hi)
        unless hi.isFinite && -tol ≤ lo && earned t ≤ lo+tol && lo ≤ hi do
          throw (IO.userError "Rendered playback exceeds observed command credit")
      IO.println (s!"{label} issued playback estimate /s credit low {mean fun t => (issued t).1} " ++
        s!"high {mean fun t => (issued t).2} realized {mean earned} " ++
        s!"lost low {mean fun t => (issued t).1 - earned t} high {mean fun t => (issued t).2 - earned t} " ++
        s!"net low {mean fun t => (issued t).1 - debit t} high {mean fun t => (issued t).2 - debit t}")
      let extra := forecastExtra cfg.rate tkn.speedBound weights
      let moment := (trials.map (fun t => t.weight*t.probeMoment)).sum / o.runs.toFloat
      let base := ProbeBand.base cfg params
      let probe := weights.sync * ProbeBand.sync base moment
      let variablePrice (t : Trial) := t.commands.price + extra * t.commands.predictedMuted
      let command := (trials.map (fun t => t.weight * variablePrice t)).sum / o.runs.toFloat
      let other := probeOther cfg params weights o.cdfPairs
      let estimate := other + probe + command
      let silence := weights.missed * cfg.rate * Float.exp (-maxClockLogRateK)
      unless 0 ≤ moment && 0 ≤ command && estimate.isFinite do
        throw (IO.userError "Invalid probe and service price")
      IO.println (s!"{label} covered clock ms² {mean fun t => 1e6*t.probeMoment} " ++
        s!"RMS {fmtF (1000*Float.sqrt moment) 6} ms, sync charge /s {fmtF probe 6} " ++
        "(finite-window estimate only)")
      let sender := (trials.map (fun t => t.weight*t.senderMoment)).sum / o.runs.toFloat
      let fixedSync := weights.sync * ProbeBand.sync (ProbeGrid.base cfg params) sender
      unless 0 ≤ sender && fixedSync.isFinite do throw (IO.userError "Invalid sender probe price")
      IO.println (s!"{label} sender probes ms² {mean fun t => 1e6*t.senderMoment} " ++
        s!"RMS {fmtF (1000*Float.sqrt sender) 6} ms, sync charge /s {fmtF fixedSync 6} " ++
        "(finite-window estimate only)")
      IO.println (s!"{label} probe cost /s fixed excluding sync {fmtF other 6} " ++
        s!"sync {fmtF probe 6} commands {fmtF command 6} total {fmtF estimate 6} " ++
        s!"silence lower {fmtF silence 6} margin {fmtF (silence-estimate) 6} " ++
        "(finite-window estimates of open terms, no certificate)")
      IO.println (s!"{label} variable command charge /s " ++
        s!"{mean variablePrice} " ++
        "(window estimate only, excludes the fixed charge)")
      IO.println (s!"{label} receiver command prediction /s " ++
        s!"mutes {mean (·.commands.predictedMuted)} observed {mean (·.commands.muted)} " ++
        s!"price {mean (·.commands.price)} observed {mean fun t => weights.missed*t.commands.muted}")
      IO.println (s!"{label} command transfer /s " ++
        s!"late {mean (·.commands.callbackPrice)} overlap {mean (·.commands.refund)} " ++
        s!"net {mean fun t => t.commands.price + t.commands.callbackPrice - t.commands.refund} " ++
        s!"paid {mean fixedMask} unseen {mean (·.commands.unseen)} " ++
        s!"squared error {mean (·.commands.squared)} persistence {mean (·.commands.persistence)}")
      IO.println (s!"{label} command squared deviation /s " ++
        s!"from persistence {mean (·.commands.disagreement)} " ++
        s!"adaptation cost {mean fun t => t.commands.squared/(mass+1).toFloat}")
    if o.windows && o.warm == 0 then
      -- Full prefix, including outputs before capture zero. Keep the
      -- drain allowance separate from the observed playback.
      let cap := playbackRateCap weights.missed cfg.rate
      let paid (t : Trial) := (chargedCosts t).weightedSum weights
      let gap (t : Trial) := clippedDifference cap (paid t) t.arrival.floor
      let excess (t : Trial) := max 0 (paid t - cap)
      for t in trials do
        let tol := 1e-8 * (1 + paid t)
        unless (paid t).isFinite && -tol ≤ gap t && t.arrival.floor ≤ cap &&
            (paid t - t.arrival.floor - gap t - excess t).abs ≤ tol do
          throw (IO.userError "Capped prefix and excess do not recover the full playback charge")
      IO.println (s!"  full prefix estimate/s cap {fmtF cap 5} playback with drain {mean paid} " ++
        s!"clipped {mean (fun t => min cap (paid t))} excess {mean excess} " ++
        s!"physical floor {mean (·.arrival.floor)} clipped minus floor {mean gap}")
      -- Keep the physical timing and roughness costs on the rendered trace.
      -- An unseen suffix cannot affect those rendered skips, but it can
      -- contain commands whose advances the simulation cannot yet price.
      if trials.all (fun t => t.gaps.all (·.unseenPrefix == 0)) then
        let b := erasedSkipPrice tkn.speedBound weights.missed
        let erased (t : Trial) := (t.gaps.map OutputGaps.erasedPlays).sum.toFloat / scale
        let net (t : Trial) := weights.missed * (t.silenceRate - t.commands.muted) -
          (({chargedCosts t with missed := 0}).weightedSum weights + advances t)
        let realized (t : Trial) := weights.missed * t.silenceRate - paid t
        let transfer (t : Trial) := (weights.missed + b) * erased t
        for t in trials do
          let tol := 1e-8 * (1 + paid t + (net t).abs)
          unless (net t).isFinite && t.commands.unseen == 0 &&
              (t.result.muted - t.commands.muted - erased t).abs ≤ 1e-8 * (1 + t.result.muted) &&
              net t ≤ realized t + transfer t + tol do
            throw (IO.userError "Issued positions do not cover the observed missed samples")
        let (limit,closure) := serviceLimits cfg weights
        IO.println (s!"{label} position estimate /s issued advances {mean advances} " ++
          s!"merged allowance {mean (fun t => b * erased t)} " ++
          s!"actual skips {mean (fun t => weights.missed * t.result.skipped)} " ++
          s!"net {mean net} realized {mean realized} transfer {mean transfer} " ++
          s!"long-run transfer limit {fmtF (closure + b * limit) 6} (prior net open)")
      else
        IO.println s!"{label} position estimate unavailable, some callbacks outlast the drain"
      -- Remove pre-capture misses before clipping the physical floor.
      -- Keep the playback drain charge separate from the observation.
      let avg (f : Trial → Float) := (trials.map fun t => t.weight * f t).sum / o.runs.toFloat
      let before := avg (·.arrival.beforeZero)
      let after (v : CostVec Float) := {v with missed := v.missed - before}
      let billed := after (averageCosts trials chargedCosts)
      let floor := avg (·.arrival.floorFromZero)
      let silence := avg (·.arrival.silence) - weights.missed * before
      let fromZero (t : Trial) := paid t - weights.missed * t.arrival.beforeZero
      for t in trials do
        unless t.arrival.floorFromZero ≤ fromZero t + 1e-8 * (1 + paid t) do
          throw (IO.userError "The arrival floor exceeds playback after removing pre-capture misses")
      IO.println (s!"  playback from zero, prefix estimates only, charge {mean fromZero} " ++
        s!"arrival floor {mean (·.arrival.floorFromZero)} " ++
        s!"gap {mean (fun t => fromZero t - t.arrival.floorFromZero)} silence {fmtF silence 6}")
      if billed.weightedSum weights ≥ silence then
        IO.println "  coarse finiteness bound from zero, playback charge reaches silence"
      reportPrefix "playback from zero" weights (after (averageCosts trials (·.result.costs))) billed floor silence
    let openRuns := trials.filter (·.result.pendingFrames != 0)
    let replayCount := if age > w.drain then openRuns.length else 0
    IO.println (s!"  drain check {openRuns.length}/{o.runs} runs with frames beyond the last position, " ++
      s!"replayed {replayCount}, weighted cost added {mean (·.addedFrameCost)}")
    if trials.any (fun t => t.result.pending != 0) then
      IO.println (s!"  observed total omits pending roughness. Charges include a weighted allowance " ++
        s!"in trillionths of a cost unit/s {mean (fun t => 1e12 * weights.roughness * pending t)}")
    if o.windows then
      IO.println (s!"  common deadline proxy, block share changed {mean (·.audit.common.changed)} " ++
        s!"below nominal silence with timing on delivery {mean (·.audit.common.belowSilence)}")
      IO.println (s!"  common deadline proxy gain /s on forecast {mean (·.audit.common.gain)} " ++
        s!"on later arrivals {mean (·.audit.common.futureGain)}")
      IO.println (s!"  extra timing /s at sender common deadline {mean (·.audit.common.extraTiming)} " ++
        s!"at delivery-weighted alternative {mean (·.audit.common.alternativeTiming)}")
      IO.println s!"  packets across links /s {mean (fun t => t.sent.toFloat/o.seconds.toFloat)}"
      IO.println (s!"  spare copies across links /s immediate {mean (fun t => t.copies.toFloat/o.seconds.toFloat)} " ++
        s!"scheduled {mean (fun t => t.scheduledCopies.toFloat/o.seconds.toFloat)}")
      if spareWindowFits cfg params then
        IO.println s!"  spare denials above handover span across links /s {mean (fun t =>
          t.skippedCopies.toFloat/o.seconds.toFloat)}"
      IO.println (s!"  retries across links /s {mean (fun t => t.retries.toFloat/o.seconds.toFloat)} " ++
        s!"largest batch {trials.foldl (fun n t => max n t.largestBatch) 0}")
    reportCosts (fun f => mean fun t => f t.result.costs)
    return trials
  -- The remaining historical comparisons are separate from the supplied-law report.
  if !replayReports then
    if o.windows && 1 < cfg.capBuffer && freshCapacity cfg params then
      reportTransit cfg params label o
    if 0 < o.staticRuns then
      let b := baseRttCeiling params.syncBudget tkn.maxReplyLag
      let _ ← reportStatic cfg o label b room tkn weights
    let trials ← runPlayback
    IO.println s!"  pending roughness /run {summarizeShifted trials 0 (fun t => t.result.pending.toFloat)}"
    return samples trials pending
  let b := baseRttCeiling params.syncBudget tkn.maxReplyLag
  let pi := Float.acos (-1)
  if 0 < R then
    let (lo,hi) := preCaptureBounds pi cfg.rate
    let price := weights.missed / o.seconds.toFloat
    IO.println (s!"{label} expected pre-capture frames per speaker [{fmtF lo 6}, {fmtF hi 6}] " ++
      s!"common cost/s over prefix [{fmtF (price*lo) 6}, {fmtF (price*hi) 6}]")
  let forced ← reportForcedMiss cfg.rate b weights.missed o.cdfPairs label
  let (staticCap, propagationError, splitMean) ← reportStatic cfg o label b room tkn weights
  if 2 < params.pingMsgs then
    let delay := initialTick cfg params
    for r in List.finRange R do
      if cfg.host r != cfg.sender then
        let cap := probeCommittedFrames cfg r delay
        let full := probeCommittedFrames cfg r params.tick
        unless 0 < cap && cap ≤ full && full.isFinite do throw (IO.userError "Invalid first probe bound")
        IO.println (s!"{label} first probe r{r.val} by {fmtF (1e6 * probeWaitSeconds delay)} us " ++
          s!"after first handover, committed frames ≤ {fmtF cap}, full tick {fmtF full}, " ++
          s!"missed cost ≤ {fmtF (weights.missed * cap)} once")
  let (q2,g2,g6,b2) : Float × Float × Float × Float := reportMoments
  let (biasWork,biasRate,biasVariance,biasSq) : Float × Float × Float × Float := biasMoments
  IO.println (s!"{label} device half-step envelope (ms²) {fmtF (1e6*q2) 8} " ++
    s!"Gaussian report second (ms²) {fmtF (1e6*g2) 8} sixth (ms⁶) {fmtF (1e18*g6) 10} " ++
    s!"volatility factor {fmtF (reportVolatilitySixth : Float) 8} pause coefficient squared {fmtF b2 10}")
  IO.println (s!"{label} timestamp bias work/s {fmtF biasWork 10} episodes/s {fmtF biasRate 10} " ++
    s!"load times duration (s) {fmtF biasVariance 10} amplitude second moment (ms²) {fmtF (1e6*biasSq) 7}")
  printClockBounds cfg params label
  printTimestampBounds cfg tkn label
  let (active,biasBound) := biasWindow cfg.blockDur
  IO.println (s!"{label} timestamp bias over {fmtF (1e3*cfg.blockDur) 4} ms, " ++
    s!"activity factor {fmtF active 10}, squared envelope (ms²) {fmtF (1e6*biasBound) 8}")
  let (pDrop,pRetry) : Float × Float := densityLossCaps pi
  let sourceRate := cfg.rate * Float.exp maxClockLogRateK
  let remotes := ((List.finRange R).filter fun r => cfg.host r != cfg.sender).length
  let remoteRate := sourceRate * remotes.toFloat / R.toFloat
  let background := remoteRate * (pDrop + pRetry)
  let (work,jump,fifo) := disruptionRates cfg.rate cfg.capBlock
  let share := remotes.toFloat / R.toFloat
  let (_,_,moment) : Float × Float × Float := disruptionMoments
  let spacing := Float.exp (-maxClockLogRateK) * (cfg.capBlock.toFloat / cfg.rate)
  let former := callbackMomentRate cfg.rate spacing moment
  let analytic := min sourceRate (background + share * (work + jump + fifo))
  let coarse := min sourceRate (background + share * (work + jump + former))
  let (peakWork,peakJump,_) := disruptionRatesAt 1 cfg.rate cfg.capBlock
  let peak := min sourceRate (background + share * (peakWork + peakJump + fifo))
  unless analytic.isFinite && 0 ≤ analytic && analytic ≤ peak && peak ≤ sourceRate do
    throw (IO.userError "Invalid network queue exposure")
  if o.windows then
    IO.println (s!"  callback FIFO /s fourth moment {fmtF (share * former) 6} " ++
      s!"counting delayed blocks {fmtF (share * fifo) 6} fraction {fmtF callbackMomentRatio 9} " ++
      s!"minimum spacing ms {fmtF (1000 * spacing) 6}")
    IO.println (s!"  queue modulation factor {fmtF queueModulationRatio 9} " ++
      s!"peak work/s {fmtF (share * peakWork) 6} jumps/s {fmtF (share * peakJump) 6} " ++
      s!"peak coefficient/s {fmtF peak 6} reduction/s {fmtF (peak-analytic) 6}")
    IO.println (s!"  disruption caps /s queue work {fmtF (share * work) 6} " ++
      s!"jumps {fmtF (share * jump) 6} callback FIFO {fmtF (share * fifo) 6} " ++
      s!"including background and capture cap {fmtF analytic 6}")
    let (overflowJitter,overflowBusy) := overwriteRates cfg.rate cfg.capBlock cfg.capBuffer
    let slow := cfg.rate / Float.exp maxClockLogRateK
    let debit := overflowJitter + overflowBusy + analytic
    unless debit.isFinite && 0 ≤ overflowJitter && 0 ≤ overflowBusy do
      throw (IO.userError "Invalid capture overwrite rates")
    IO.println (s!"{label} single-block service debit /s overwrite jitter {fmtF overflowJitter 8} " ++
      s!"host work {fmtF overflowBusy 8} original loss {fmtF analytic 6} " ++
      s!"total {fmtF debit 6} weighted {fmtF (weights.missed * debit) 6}, " ++
      s!"source prefix {fmtF slow 6} frames/s, gross service rate open")
    if freshCapacity cfg params then
      IO.println (s!"{label} eventual transport supply ≥ {fmtF (max 0 (slow-debit)) 6} frames/s " ++
        "per speaker by source time, before arrival deadlines and playout checks")
      let (spill,sender,receiver) := supplyHostRates cfg.rate cfg.capBlock
      let total := debit + spill + sender + receiver
      unless total.isFinite && 0 ≤ receiver && receiver ≤ sender && 0 ≤ spill do
        throw (IO.userError "Invalid host deadline rates")
      IO.println (s!"{label} deadline rates frames/s FIFO {fmtF spill 6} sender {fmtF sender 6} " ++
        s!"receiver {fmtF receiver 6} saved {fmtF (sender-receiver) 6} " ++
        s!"total incl overwrite and loss {fmtF total 6} weighted {fmtF (weights.missed * total) 6} " ++
        s!"prefix less known charges {fmtF (max 0 (slow-total)) 6} before kernel delay and service tests")
      if 1 < cfg.capBuffer then
        reportTransit cfg params label o
      for r in List.finRange R do
        let τ := o.transit cfg r
        let ddl := supplyDeadline cfg.rate cfg.capBlock 0 τ
        let rate := if cfg.host r == cfg.sender then 0 else slow
        let tail := rate * forcedMuteProbUpper pi τ o.cdfPairs
        IO.println (s!"{label} receipt deadline r{r.val} ms from last capture {fmtF (1000*ddl) 6} " ++
          s!"minimum clear-path budget ms {fmtF (1000*τ) 6} RTT tail frames/s {fmtF tail 6} " ++
          "plus late kernel arrivals on shorter links (open)")
        -- Use the mean absolute standard Gaussian innovation as a reference cut.
        let z := Float.sqrt (2/pi)
        let forward := rate * forwardTailUpper pi τ z o.cdfPairs
        let signOnly := rate * forwardTailUpper pi τ 0 o.cdfPairs
        unless forward.isFinite && 0 ≤ forward do throw (IO.userError "Invalid propagation allowance")
        IO.println (s!"{label} forward propagation r{r.val} z {fmtF z 8} " ++
          s!"split cutoff ms {fmtF (1000 * splitRttLimit τ z) 6} sign only frames/s {fmtF signOnly 6} " ++
          s!"layered frames/s {fmtF forward 6} weighted {fmtF (weights.missed*forward) 6} " ++
          "plus late arrivals where forward propagation fits (open)")
    IO.println (s!"  long-run background caps /s drop {fmtF (remoteRate*pDrop) 6} " ++
      s!"MAC {fmtF (remoteRate*pRetry) 6} total {fmtF background 6}")
    for i in [0:params.fecParities+1] do
      let e := protectionBudget i
      IO.println (s!"  analytic cutoff {fmtF e 8} weighted width/s {fmtF (weights.missed * e * analytic) 5} " ++
        s!"callback reduction/s {fmtF (weights.missed * e * (coarse - analytic)) 5} " ++
        s!"queue reduction/s {fmtF (weights.missed * e * (peak - analytic)) 5}")
    let wait := min tkn.maxReplyLag tkn.maxLat
    let cutoff := natFloor (Float.ceil (wait / cfg.blockDur))
    IO.println (s!"{label} sender schedule due by handover index {cutoff} " ++
      s!"({cutoff*cfg.capBlock} prior frames, {fmtF (1000*cutoff.toFloat*cfg.blockDur)} nominal ms)")
    let top := fun _ : Fin R => tkn.maxLat
    IO.println (s!"{label} carry reference {fmtF (1000*carryReference tkn.maxLat) 6} ms, " ++
      s!"price per second of delay over one round {fmtF (roundCarry params) 6}, " ++
      s!"replacement {fmtF (replacePrice cfg params) 6}, abrupt descent {allowDownwardJump cfg params}")
    IO.println (s!"{label} initial fill share lower limit {fmtF (startupShare cfg params) 7}, " ++
      s!"maximum with renewal {fmtF (openingShare cfg params (renewalShare tkn.ermRoundDur)) 7}, " ++
      s!"maximum nominal cost/s across speakers {fmtF (capPrice cfg params (renewalShare tkn.ermRoundDur) [] top) 5} " ++
      s!"for {fmtF (1000*tkn.maxLat)} ms each")
    let once := openingBudget cfg params 0 tkn.maxLat
    let full := forecastMissPrice cfg params*tkn.maxLat
    unless once.isFinite && 0 ≤ once && once ≤ full &&
        agrees (once + startupShare cfg params*full) full do
      throw (IO.userError "Invalid initial fill exposure")
    IO.println (s!"{label} opening fill comparison per speaker, one-time cost cap " ++
      s!"{fmtF once 6}, full buffer cost {fmtF full 6} " ++
      "(future delivery and continuation errors separate)")
    let share := retentionShare params
    let survive := Float.exp (-(decisionRenewalRate : Float) * tkn.ermRoundDur)
    let balance := Float.pow survive (max 1 tkn.ermWindow).toFloat
    unless share.isFinite && 0 ≤ share && share ≤ 1 &&
        (share + survive - 1).abs ≤ 1e-10 do
      throw (IO.userError "Invalid renewal share")
    IO.println (s!"{label} midpoint retention reserve, mean intensity/s {fmtF decisionRenewalRate 9}, " ++
      s!"round fraction {fmtF share 9}, remaining after window {fmtF balance 9}")
    IO.println (s!"{label} smooth range {fmtF (1000*smoothRoom params)} ms, " ++
      s!"eligible for later discount {fmtF (1000*discountRoom params)} ms per speaker")
    if o.limitsOnly then
      let move := pacedFill cfg params (drainStep params)
      let m := weights.missed * cfg.rate / tkn.ermRoundDur
      let x := move.step
      let pay := move.quadratic * x * x
      IO.println (s!"{label} planned rise per speaker {fmtF (1000*x) 9} ms, " ++
        s!"pace price /s {fmtF pay 12}, nominal fill /s {fmtF (m*x) 9}, " ++
        s!"maximum credit /s {fmtF (refillCredit cfg params (drainStep params)) 9} per decision round")
      let i := max 1 tkn.ermWindow + 1
      let z := retainedRise params (tkn.maxLat - discountRoom params) i
      let cap := max 0 (weights.missed * cfg.rate)
      let enabled := !allowDownwardJump cfg params && 0 < cap
      let radius := if allowDownwardJump cfg params then 0
        else share * retentionCenter (drainBill cfg params tkn.maxLat)
      unless radius.isFinite && 0 ≤ radius do
        throw (IO.userError "Invalid retention error bound")
      IO.println (s!"{label} retention price error /s at most {fmtF radius 6}, " ++
        s!"capped increment /s at most {fmtF (min cap radius) 6} per unit exposure")
      let reserve := if enabled then beyondWindow cfg params tkn.maxLat else 0
      let first := if enabled then z * (max 0 weights.latency + max 0 weights.tracking * z) else 0
      unless reserve.isFinite && first.isFinite && 0 ≤ reserve && reserve ≤ cap && 0 ≤ first do
        throw (IO.userError "Invalid residual price at the maximum deadline rise")
      IO.println (s!"{label} rise to horizon, reserve enabled {enabled}, " ++
        s!"step ms {fmtF (1000 * drainStep params) 6} first omitted {i} " ++
        s!"residual ms {fmtF (1000 * z) 6} cap {fmtF cap 6} reserve {fmtF reserve 6} " ++
        s!"one revision {fmtF first 6} capped error at horizon at most {fmtF (min first (cap-reserve)) 6}")
    let more := holdRounds params
    let beta := more/(1+more)
    IO.println (s!"{label} buffer review survival {fmtF beta 9} additional rounds {fmtF more 9}, " ++
      s!"discount after history window {fmtF (Float.pow beta (max 1 tkn.ermWindow).toFloat) 9} " ++
      s!"credit cap /s {fmtF (weights.missed*cfg.rate) 6} (forecast only)")
    for width in [0,gateSpan params] do
      let (slope,fee) := switchPrices cfg params width
      let recurring := switchRate cfg params width
      let cost := weights.missed * (Float.exp maxClockLogRateK * cfg.rate)
      let d := descentBudget cfg params
      let checkPrice := fun step =>
        riseCharge cost weights.missed width step ≤
          slope*step + fee + 1e-8 * (1+fee)
      unless 0 ≤ slope && 0 ≤ fee && recurring.isFinite && 0 ≤ recurring &&
          checkPrice (-d) && checkPrice width && checkPrice tkn.maxLat do
        throw (IO.userError "Invalid switch interval charge")
      IO.println (s!"{label} physical switch intervals, excluded width ms {fmtF (1000*width) 7}, " ++
        s!"stored price {fmtF slope 8}, per revision {fmtF fee 8}, recurring /s {fmtF recurring 8}")
    IO.println (s!"{label} adjacent play limit {fmtF (1000*bridgeLimit cfg params) 7} ms, " ++
      s!"timer allowance per exposure {fmtF (timerGapAllowance cfg params) 7}")
    let drop := descentBudget cfg params
    let recurring := residualStep cfg params
    IO.println (s!"{label} refill bound per speaker, descent {fmtF (1000*drop) 5} ms, " ++
      s!"unpaid per cooldown {fmtF (1000*recurring) 5} ms, " ++
      s!"recurring weighted cost/s {fmtF (residualRate cfg params) 5}, " ++
      s!"initial reserve {fmtF (1000*initialReserve cfg params) 5} ms")
    let limit := triggeredResidualRate cfg params
    unless limit.isFinite && 0 ≤ limit && limit ≤ residualRate cfg params do
      throw (IO.userError "Invalid recurring refill allowance")
    IO.println (s!"{label} revision limits /s rounds {fmtF (1/tkn.ermRoundDur) 8} " ++
      s!"targets {fmtF targetRevisionRate 8} combined {fmtF (triggerRate params) 8} " ++
      s!"cooldown {fmtF (cfg.rate / (levelSwitchCooldown cfg tkn).toFloat) 8} " ++
      s!"recurring weighted cost/s {fmtF limit 5}")
    let lastFrame := natFloor (w.stop * cfg.rate)
    let unit := weights.missed * cfg.rate / w.stop
    IO.println (s!"{label} through source frame {lastFrame}, per speaker per nominal second, " ++
      s!"weighted fill limit {fmtF (unit * fillCap cfg params lastFrame) 5}, " ++
      s!"unpriced limit {fmtF (unit * residualCap cfg params lastFrame) 5}")
    let totalFill := prefixFillLimit cfg params w.stop / w.stop
    let recurringFill := triggeredFillRate cfg params
    let byCooldown := weights.missed * cfg.rate * descentBudget cfg params *
      (cfg.rate / (levelSwitchCooldown cfg tkn).toFloat)
    unless totalFill.isFinite && recurringFill.isFinite && 0 ≤ totalFill &&
        totalFill ≤ unit * fillCap cfg params lastFrame + 1e-8 &&
        0 ≤ recurringFill && recurringFill ≤ byCooldown + 1e-8 do
      throw (IO.userError "Invalid total fill allowance")
    IO.println (s!"{label} total nominal fill per speaker, per revision {fmtF (1000*fillStep cfg params) 7} ms, " ++
      s!"weighted prefix/s {fmtF totalFill 6}, recurring/s {fmtF recurringFill 6}, " ++
      s!"cooldown alone/s {fmtF byCooldown 6}")
    IO.println (s!"{label} outstanding nominal fill after one payment per commitment, " ++
      s!"per revision {fmtF (1000*outstandingFillStep cfg params) 7} ms, " ++
      s!"recurring weighted cost/s per speaker {fmtF (outstandingFillRate cfg params) 6}")
    let prefixCost := prefixResidualLimit cfg params w.stop
    unless prefixCost.isFinite && 0 ≤ prefixCost &&
        prefixCost ≤ weights.missed * cfg.rate * residualCap cfg params lastFrame do
      throw (IO.userError "Invalid prefix refill allowance")
    IO.println (s!"{label} full-prior prefix over {fmtF w.stop} nominal seconds, " ++
      s!"cooldown count {lastFrame / levelSwitchCooldown cfg tkn}, " ++
      s!"expected trigger limit {fmtF (prefixRevisionLimit cfg params w.stop) 6}, " ++
      s!"unpaid fill limit/s per speaker {fmtF (prefixCost / w.stop) 5}")
    let n := freshSlots cfg params
    IO.println (s!"{label} fresh audio capacity per link, need/available messages {n}/{params.freshMsgs}, " ++
      s!"frames {n*cfg.capBlock}/{params.freshFrames}, sufficient {freshCapacity cfg params}, " ++
      s!"parity limit {params.fecParities}/{params.fecK}, retry slots {repairSlots cfg params 0 []}, " ++
      s!"paced {params.arqPaced}, reserve {params.arqReserve}, " ++
      s!"spare window fits {spareWindowFits cfg params}, handover span {freshSpan cfg}, " ++
      s!"empty-window limit {repairQuota params (repairSlots cfg params 0 [])}")
  if o.limitsOnly then return []
  let trials ← runPlayback
  let mean := summarizeShifted trials 0
  let average := averageCosts trials
  let observed := average (·.result.costs)
  IO.println s!"  muted /s {mean (·.result.muted)} extra misses /s {mean (·.result.skipped)}"
  IO.println (s!"  resume drift /s {mean (·.result.resumeClock)} latency drop /s {mean (·.result.resumeLatency)} " ++
    s!"whole-frame cap /s {mean (·.result.resumeLimit)}")
  IO.println (s!"  missed cap /s {mean (fun t => t.result.muted + t.result.resumeLimit)} " ++
    s!"aggregate cap /s {mean (fun t => t.result.muted + 2 * clockExcess * (t.result.muted + t.result.carry) +
      t.result.resumeLatency)} warm carry /s {mean (·.result.carry)}")
  IO.println s!"  late /s {mean (·.late)} unauthorized /s {mean (·.unavailable)}"
  IO.println s!"  no sync /s {mean (·.stale)} other policy /s {mean (·.policy)}"
  IO.println s!"  no sync /s before first fresh request {mean (·.beforeSync)} after {mean (fun t => t.stale - t.beforeSync)}"
  if o.windows && 2 < params.pingMsgs then
    IO.println s!"  remote no-sync /s requested before first probe, due since handover {mean (·.preProbe)}"
  IO.println (s!"  fresh mutes /s by cause, fence or no reference {mean (·.causes.fence)} " ++
    s!"startup {mean (·.causes.startup)} undelivered {mean (·.causes.delivery)} " ++
    s!"cache {mean (·.causes.cache)} timing {mean (·.causes.timing)} " ++
    s!"timing with later target {mean (·.causes.catchup)}")
  let lower (t : Trial) := t.late + t.stale + t.causes.fence + t.causes.startup +
    t.causes.delivery + t.causes.cache + t.causes.timing + t.causes.catchup
  IO.println (s!"  missed from input checks /s lower {mean lower} " ++
    s!"upper {mean (fun t => lower t + t.result.resumeLimit)}")
  IO.println (s!"  forced mute /s {mean (·.forcedMute)} in-gate no sync /s {mean (·.inGateStale)} " ++
    s!"played static ms² {mean (fun t => 1e6*t.staticSq)}")
  IO.println (s!"  sync ms² static {mean (fun t => 1e6*t.result.staticSync)} " ++
    s!"residual {mean (fun t => 1e6*t.result.residualSync)} " ++
    s!"cross {mean (fun t => 1e6*(t.result.costs.sync-t.result.staticSync-t.result.residualSync))}")
  let syncDiff (t : Trial) := t.result.costs.sync - t.staticEnvelope
  IO.println (s!"  all pairs ms² {mean (fun t => 1e6*t.staticEnvelope)} " ++
    s!"signed sync remainder {mean (fun t => 1e6*syncDiff t)} " ++
    s!"with prior cap {summarizeShifted trials (1e6*staticCap) (fun t => 1e6*syncDiff t)} (estimate only)")
  -- Forced silence has no resumptions. Keep the deterministic prior term
  -- outside the likelihood-weighted mean of the remaining trace charges.
  let residual (t : Trial) := t.result.muted - t.forcedMute + t.result.resumeLimit
  let estimate := forced + (trials.map fun t => t.weight * residual t).sum / o.runs.toFloat
  IO.println (s!"  in-gate missed cap /s {mean residual} " ++
    s!"plus analytic forced term /s {fmtF estimate 5} (estimate only)")
  IO.println s!"  of other policy /s, during an upward delay transition {mean (·.duringRise)}"
  IO.println (s!"  of no sync /s, sender without estimate {mean (·.wait.noEdge)} expired {mean (·.wait.expired)} " ++
    s!"recent but awaiting capture {mean (·.wait.capture)} awaiting schedule {mean (·.wait.schedule)} " ++
    s!"ready at sender {mean (·.wait.ready)}")
  IO.println (s!"  of no sync /s, recent sender estimate above uncertainty budget {mean (·.wait.budget)} " ++
    s!"(limit {fmtF (1000*params.syncBudget)} ms)")
  if o.windows then
    IO.println (s!"  unavoidable misses (prefix including warm-up) price {mean (·.arrival.forced)} " ++
      s!"including additional source shortage {mean (·.arrival.shortage)} " ++
      s!"before first usable frame {mean (·.arrival.beforeSource)} adjacent pairs/s {mean (·.arrival.adjacent)}")
    let step := 1 - params.knobs.speedBound
    IO.println (s!"  omitted crossings per missed sample {fmtF (crossingLoss step) 7} " ++
      s!"allowance at compulsory supply /s {mean (·.arrival.holeAllowance)}")
    IO.println (s!"  arrival floor " ++
      s!"capped price {mean (·.arrival.capped)} " ++
      s!"uncovered allowance {mean (·.arrival.allowance)}")
    IO.println (s!"  joint arrival price {mean (·.arrival.paired)} allowance {mean (·.arrival.jointAllowance)} " ++
      s!"floor gain {mean (·.arrival.syncGain)}")
    IO.println (s!"  advance gain {mean (·.arrival.advanceGain)} interval gain {mean (·.arrival.intervalGain)} " ++
      s!"peak price per missed output {mean (·.arrival.peakShare)}")
    IO.println (s!"  recovery gain {mean (·.arrival.recoveryGain)} " ++
      s!"recovery shares and change in rank debit {mean (·.arrival.recoveryDebit)} " ++
      s!"joint future gain {mean (·.arrival.jointAdvanceGain)} peak {mean (·.arrival.jointPeak)} " ++
      s!"speaker deadline gain {mean (·.arrival.restartGain)} " ++
      s!"estimate {mean (·.arrival.floor)}")
    let gridFloor := fun t : Trial => t.arrival.floor - t.arrival.localBudgetGain -
      t.arrival.distinctGain - t.arrival.capGain - t.arrival.thresholdGain
    IO.println (s!"  joint recovery gain {mean (·.arrival.jointRecoveryGain)} " ++
      s!"shares and change in rank debit {mean (·.arrival.jointRecoveryDebit)} " ++
      s!"previous floor {mean (fun t => gridFloor t - t.arrival.budgetGain - t.arrival.jointRecoveryGain)}")
    IO.println (s!"  reallocated miss budget gain/s {mean (·.arrival.budgetGain)} " ++
      s!"grid width/s for this allocation {mean (·.arrival.budgetWidth)} " ++
      s!"prior floor {mean (fun t => gridFloor t - t.arrival.budgetGain)}")
    IO.println (s!"  deadline threshold gain/s {mean (·.arrival.thresholdGain)} " ++
      s!"reranked cap gain/s {mean (·.arrival.capGain)} grid floor {mean gridFloor}")
    IO.println (s!"  distinct deadline gain/s {mean (·.arrival.distinctGain)} " ++
      s!"separate miss budget gain/s {mean (·.arrival.localBudgetGain)}")
    IO.println (s!"  demanded windows /s grid misses {mean (·.supply.grid)} " ++
      s!"plus early requests {mean (·.supply.early)} minus slack {mean (·.supply.slack)}")
    IO.println (s!"  receipt bound /s lower {mean (·.supply.lower)} upper {mean (·.supply.upper)} " ++
      s!"missed cap before slack {mean (fun t => lower t - t.causes.delivery + t.supply.grid +
        t.supply.early + t.result.resumeLimit)}")
    IO.println (s!"  missed requests /s physically blocked at callback, within block {mean (·.supply.waits.blockedBlock)} " ++
      s!"later {mean (·.supply.waits.blockedLater)} beyond horizon {mean (·.supply.waits.blockedBeyond)}")
    IO.println (s!"  missed requests /s remaining, within block {mean (·.supply.waits.openBlock)} " ++
      s!"later {mean (·.supply.waits.openLater)} beyond horizon {mean (·.supply.waits.openBeyond)}")
    IO.println (s!"  missed requests /s within block {mean (fun t => t.supply.waits.blockedBlock + t.supply.waits.openBlock)} " ++
      s!"later {mean (fun t => t.supply.waits.blockedLater + t.supply.waits.openLater)} " ++
      s!"beyond horizon {mean (fun t => t.supply.waits.blockedBeyond + t.supply.waits.openBeyond)} " ++
      s!"blocked {mean (fun t => t.supply.waits.blockedBlock + t.supply.waits.blockedLater + t.supply.waits.blockedBeyond)}")
    let schedule (t : Trial) := lower t - t.causes.delivery + t.supply.scheduled +
      t.result.resumeLimit
    IO.println (s!"  schedule bound /s early {mean (·.supply.floorEarly)} slack {mean (·.supply.floorSlack)} " ++
      s!"delivery {mean (·.supply.scheduled)} extra {mean (fun t => t.supply.scheduled-t.supply.upper)} " ++
      s!"missed cap {mean schedule}")
    IO.println (s!"  sender blocks /s nominal {mean (·.demand.nominal)} unused {mean (·.demand.unused)} " ++
      s!"excess {mean (·.demand.excess)} credit {mean (·.demand.credit)}")
    IO.println (s!"  endpoint corrections /s boundary {mean (·.demand.boundary)} " ++
      s!"unpositioned {mean (·.demand.unpositioned)} reprice {mean (·.demand.reprice)} " ++
      s!"fringe {mean (·.demand.fringe)} other late blocks {mean (·.demand.overlap)}")
    IO.println (s!"  endpoint bound /s grid {mean (·.demand.upper)} " ++
      s!"extra {mean (fun t => t.demand.upper - t.supply.grid)} " ++
      s!"delivery {mean (fun t => t.demand.upper + t.supply.floorEarly - t.supply.floorSlack)} " ++
      s!"missed cap {mean (fun t => lower t - t.causes.delivery + t.demand.upper +
        t.supply.floorEarly - t.supply.floorSlack + t.result.resumeLimit)}")
    let demandAdjustment (t : Trial) := t.demand.excess - t.demand.unused - t.demand.unfilled +
      t.demand.boundary + t.demand.unpositioned + t.demand.reprice + t.demand.fringe - t.demand.credit
    let windowCharge (priced : Float) (t : Trial) := priced + t.audit.outsideFrames + demandAdjustment t +
      t.supply.floorEarly - t.supply.floorSlack + (lower t - t.causes.delivery) +
      t.result.resumeLimit
    let fromWindows (t : Trial) := windowCharge t.audit.pricedFrames t
    let fromWaiting (t : Trial) := windowCharge t.audit.waitingFrames t
    let fromJoint (t : Trial) := windowCharge t.audit.jointFrames t
    -- The floor counts from the first output. Compare it only with costs
    -- accrued on exactly that prefix, preserving each seed's likelihood.
    let sum (f : Trial → Float) := (trials.map fun t => t.weight * f t).sum
    let ratio (x y : Float) := if y > 0 then fmtF (x/y) 5 else "undefined"
    let net (t : Trial) := t.physical.initialMiss - t.physical.laterCopy - t.physical.laterParity -
      t.physical.laterRank + t.physical.outside
    let correction (t : Trial) := demandAdjustment t + t.supply.floorEarly - t.supply.floorSlack +
      (lower t - t.causes.delivery) + t.result.resumeLimit
    -- Pair the other four costs with the same playback correction.
    -- Clipping a negative sample would bias the expected repair credit.
    let debit (t : Trial) := ({chargedCosts t with
      missed := t.physical.initialMiss + t.physical.outside + correction t}).weightedSum weights
    let copy (t : Trial) := weights.missed * t.physical.laterCopy
    let parity (t : Trial) := weights.missed * t.physical.laterParity
    let decode (t : Trial) := weights.missed * t.physical.laterRank
    let service (t : Trial) := debit t - weights.missed * t.physical.handoverCopy -
      weights.missed * (t.physical.scheduledCopy + t.physical.requestedCopy) - parity t - decode t
    let silence := sum (·.arrival.silence)
    let charge (miss : Trial → Float) (t : Trial) :=
      ({chargedCosts t with missed := miss t}).weightedSum weights
    let reportCharge (kind : String) (miss : Trial → Float) (detail : Bool) : IO Unit := do
      if o.warm != 0 then return
      let total := charge miss
      let u := sum total
      if u ≥ silence then
        IO.println s!"  coarse finiteness bound for this prefix, {kind} charge at least silence"
      else if 2*u ≥ silence then
        IO.println s!"  twice the estimated {kind} charge reaches silence on this prefix"
      IO.println (s!"  prefix estimates only, {kind} charge {mean total} silence {mean (·.arrival.silence)} " ++
        s!"charge/floor {ratio u (sum (·.arrival.floor))} twice charge/silence {ratio (2*u) silence} " ++
        s!"charge minus floor {mean (fun t => total t - t.arrival.floor)}")
      if detail then
        let billed := average fun t => {chargedCosts t with missed := miss t}
        reportPrefix kind weights observed billed (sum (·.arrival.floor) / o.runs.toFloat)
          (silence / o.runs.toFloat)
    if o.warm == 0 then
      for t in trials do
        let value := t.result.costs.weightedSum weights
        let tol := 1e-8 * (1 + value)
        unless (charge schedule t).isFinite && (charge fromWindows t).isFinite &&
            (charge fromWaiting t).isFinite && (charge fromJoint t).isFinite &&
            charge fromWindows t ≤ charge fromJoint t + tol && charge fromJoint t ≤ charge fromWaiting t + tol &&
            t.arrival.floor ≤ value + tol && value ≤ charge schedule t + tol &&
            schedule t ≤ fromWindows t + 1e-8 * (1 + schedule t) do
          throw (IO.userError "Inconsistent prefix floor, playback, schedule or commitment charge")
      reportCharge "schedule" schedule false
      reportCharge "commitment" fromWindows true
      reportCharge "waiting" fromWaiting true
      reportCharge "joint waiting" fromJoint true
    IO.println (s!"  startup debit /s {mean (fun t => weights.missed * t.causes.startup)} " ++
      s!"commitment charge excluding startup {mean (fun t => ({chargedCosts t with
        missed := fromWindows t - t.causes.startup}).weightedSum weights)} " ++
      "(long-run decomposition only)")
    IO.println (s!"  observed excluding startup {mean (fun t => ({t.result.costs with
        missed := t.result.costs.missed - t.causes.startup}).weightedSum weights)} " ++
      s!"charge minus observed {mean (fun t => weights.missed * (fromWindows t - t.result.costs.missed)
        + weights.roughness * pending t)}")
    let margin (t : Trial) := fromWindows t - t.result.costs.missed
    for (t,i) in trials.reverse.zipIdx do
      unless t.causes.startup ≤ t.result.costs.missed do
        throw (IO.userError s!"{label} seed {o.seed+i}: startup debit exceeds all missed samples")
      unless (fromWindows t).isFinite && margin t ≥ -1e-8 * (1+t.result.costs.missed) do
        throw (IO.userError s!"{label} seed {o.seed+i}: missed-frame allowance short by {-margin t}")
    IO.println (s!"  commitment frames /s priced {mean (·.audit.pricedFrames)} " ++
      s!"late outside {mean (·.audit.outsideFrames)} demand adjustment {mean demandAdjustment} " ++
      s!"including partial credit {mean (·.demand.unfilled)} missed cap {mean fromWindows} " ++
      s!"minus observed {mean margin}")
    IO.println (s!"  missed sender deadlines /s physically impossible {mean (·.physical.impossible)} " ++
      s!"remaining lost {mean (·.physical.openLoss)} other {mean (·.physical.openDelay)}")
    IO.println (s!"  physical source /s capture {mean (·.physical.capture)} " ++
      s!"handover {mean (·.physical.handover)} gate {mean (·.physical.gate)}")
    IO.println (s!"  packet loss /s outage {mean (·.physical.outage)} storm {mean (·.physical.storm)} " ++
      s!"MAC {mean (·.physical.mac)} independent {mean (·.physical.drop)}")
    IO.println (s!"  packet deadline /s transit {mean (·.physical.transit)} receiver {mean (·.physical.receiver)} " ++
      s!"recovered loss {mean (·.physical.recoveredLoss)} recovered other {mean (·.physical.recoveredOther)}")
    IO.println (s!"  original bound /s nominal {mean (·.physical.total)} " ++
      s!"extra {mean (fun t => t.physical.total - t.demand.nominal)} " ++
      s!"missed cap {mean (fun t => lower t - t.causes.delivery + t.demand.upper +
        t.supply.floorEarly - t.supply.floorSlack + t.result.resumeLimit +
        t.physical.total - t.demand.nominal)}")
    IO.println (s!"  coded recovery /s copy {mean (·.physical.copy)} decode {mean (·.physical.decode)} " ++
      s!"remaining {mean (fun t => t.physical.total - t.physical.copy - t.physical.decode)}")
    let otherLate (t : Trial) := t.demand.nominal + t.physical.repairedOnWire - t.physical.lostOnWire
    -- Charge only the positions actually requested, at the actual callback.
    -- The schedule and the rounded block price above remain diagnostics.
    let adjustment (t : Trial) := lower t - t.causes.delivery + t.supply.upper +
      t.result.resumeLimit - t.demand.nominal
    let refund (t : Trial) := t.demand.unfilled + (t.supply.scheduled - t.supply.upper)
    for t in trials do
      let old := schedule t + (t.demand.upper - t.supply.grid)
      unless 0 ≤ refund t && (old - t.demand.nominal - adjustment t - refund t).abs ≤ 1e-8 do
        throw (IO.userError "The callback and unused-position credits do not balance")
    IO.println (s!"  playback refund /s unfilled {mean (·.demand.unfilled)} " ++
      s!"callback {mean (fun t => t.supply.scheduled - t.supply.upper)} " ++
      s!"weighted total {mean (fun t => weights.missed * refund t)}")
    let averaged (t : Trial) := t.physical.risk + otherLate t - t.physical.repairedOnWire + adjustment t
    IO.println (s!"  wire risk /s realized {mean (·.physical.lostOnWire)} " ++
      s!"averaged {mean (·.physical.risk)} overlap removed {mean (·.physical.overlap)} " ++
      s!"realized minus averaged {mean (fun t => t.physical.lostOnWire - t.physical.risk)}")
    IO.println (s!"  retry overruns /s realized {mean (·.physical.overrun)} " ++
      s!"averaged {mean (·.physical.overrunRisk)} saved {mean (·.physical.overrunSaved)} " ++
      s!"other selected late {mean (·.physical.residualLate)} " ++
      s!"realized minus averaged {mean (fun t => t.physical.overrun - t.physical.overrunRisk)}")
    IO.println (s!"  original exposure /s background {mean (fun t => t.physical.risk - t.physical.disruption)} " ++
      s!"outages and storm excess {mean (·.physical.disruption)}")
    IO.println (s!"  wire balance /s recovered {mean (·.physical.repairedOnWire)} " ++
      s!"other late {mean otherLate} playback adjustment {mean adjustment} " ++
      s!"missed estimate {mean averaged} (in expectation only)")
    let rankTail (t : Trial) := t.physical.risk - t.physical.rank.potential
    let rankCeiling (t : Trial) := rankTail t + t.physical.rank.unserved
    let rankMiss (t : Trial) :=
      rankCeiling t - t.physical.rank.outside + otherLate t + adjustment t
    for t in trials do
      let v := t.physical.rank
      let tol := 1e-8 * (1 + t.physical.lostOnWire + t.physical.risk + (averaged t).abs)
      unless rankTail t ≥ -tol && v.unserved ≤ v.delayed + v.withheld && v.delayed + v.withheld ≤ v.observed && (rankMiss t).isFinite &&
          (v.observed - v.unserved + v.outside - t.physical.repairedOnWire).abs ≤ tol &&
          (rankMiss t - averaged t - (v.observed - v.potential)).abs ≤ tol do
        throw (IO.userError "Reserved rows disagree with the receiver service charge")
    IO.println (s!"  reserved rows, frames/s physical potential {mean (·.physical.rank.potential)} " ++
      s!"observed {mean (·.physical.rank.observed)} tail {mean rankTail} " ++
      s!"deadline {mean (·.physical.rank.delayed)} withheld {mean (·.physical.rank.withheld)} " ++
      s!"unserved {mean (·.physical.rank.unserved)} " ++
      s!"outside repairs {mean (·.physical.rank.outside)} " ++
      s!"wire ceiling {mean rankCeiling} missed estimate {mean rankMiss} (in expectation only)")
    do
      -- The service price already includes skips at the actual callback.
      -- Preserve signed fluctuations until after averaging over draws.
      let rescued (t : Trial) := t.physical.rank.delayed + t.physical.rank.withheld -
        t.physical.rank.unserved
      let requested (t : Trial) := rankMiss t + rescued t
      let restart := stepPrice cfg.rate tkn.speedBound weights / 3
      -- The roughness bound spans at least three steps across a mute.
      -- Only the speed derivative is priced by the objective.
      let restartBound (t : Trial) := restart * (t.gaps.map OutputGaps.breaks).sum.toFloat /
        (o.seconds.toFloat * R.toFloat)
      let oldCost (t : Trial) := restart * t.result.muted
      let reservedCharge (t : Trial) := weights.missed * requested t + restartBound t
      let jointSaving (t : Trial) := weights.missed * t.silenceRate -
        ({chargedCosts t with missed := requested t}).weightedSum weights
      let clock := (trials.map (fun t => t.weight*t.probeMoment)).sum / o.runs.toFloat
      let sync := weights.sync * ProbeBand.sync (ProbeBand.base cfg params) clock
      let fixed := probeFixed cfg params weights o.cdfPairs
      let combined := fixed + sync + (trials.map (fun t => t.weight * reservedCharge t)).sum / o.runs.toFloat
      let floor := weights.missed * cfg.rate * Float.exp (-maxClockLogRateK)
      unless combined.isFinite && 0 ≤ restart && 0 ≤ fixed && 0 ≤ sync do
        throw (IO.userError "Invalid reserved service or clock price")
      IO.println (s!"  reserved playback /s rescued {mean rescued} requested {mean requested} " ++
        s!"signed saving {mean jointSaving} (window estimates of joint expectations)")
      IO.println (s!"  roughness bound /s by muted slots {mean oldCost} by restarts {mean restartBound} " ++
        s!"one boundary step {fmtF (restart / o.seconds.toFloat) 8}")
      IO.println (s!"  reserved service /s missed and restart roughness {mean reservedCharge} " ++
        s!"timing and smooth excluding sync {fmtF fixed 6} sync {fmtF sync 6} total {fmtF combined 6} " ++
        s!"silence lower {fmtF floor 6} margin {fmtF (floor-combined) 6} " ++
        "(window estimate of long-run expression, no certificate)")
      let pool (f : Trial → Float) := (trials.map fun t => t.weight * f t).sum / o.runs.toFloat
      let device := Readout.deviceSq cfg tkn
      let spread := pool (·.result.readout.1)
      let delay := pool (·.result.readout.2.1)
      let track := pool (·.result.readout.2.2)
      let (s,l,t) := Readout.charges weights device spread delay track
      let smooth := weights.roughness * smoothRoughRate cfg params
      let readoutService := pool reservedCharge
      let total := s + l + t + smooth + readoutService
      let err := pool (·.result.errorSq)
      let control := pool (·.result.estimateSpreadSq)
      let ms := weights.sync * pool (·.result.matched.1)
      let ml := weights.latency * pool (·.result.matched.2.1)
      let mt := weights.tracking * pool (·.result.matched.2.2)
      let matched := ms + ml + mt + smooth + readoutService
      IO.println (s!"  first cover, estimated spread ms {fmtF (1000*Float.sqrt control) 9} " ++
        s!"error RMS ms {fmtF (1000*Float.sqrt err) 9} sync /s {fmtF ms 9} " ++
        s!"latency {fmtF ml 9} tracking {fmtF mt 9} total {fmtF matched 9} " ++
        s!"margin {fmtF (floor-matched) 9} (uses realized error, window estimate only)")
      unless total.isFinite && 0 ≤ s && 0 ≤ l && 0 ≤ t do
        throw (IO.userError "Invalid timing charge on the receiver estimates")
      IO.println (s!"  receiver estimates ms, device RMS {fmtF (1000*Float.sqrt device) 9} " ++
        s!"sync RMS {fmtF (1000*Float.sqrt spread) 9} delay {fmtF (1000*delay) 9} " ++
        s!"tracking RMS {fmtF (1000*Float.sqrt track) 9} (includes probe uncertainty)")
      IO.println (s!"  receiver estimate /s sync {fmtF s 9} latency {fmtF l 9} tracking {fmtF t 9} " ++
        s!"smooth {fmtF smooth 9} service {fmtF readoutService 9} total {fmtF total 9} " ++
        s!"margin {fmtF (floor-total) 9} (window estimate of long-run expression, no certificate)")
      let pc := pool (·.result.pairParts.1)
      let pe := pool (·.result.pairParts.2.1)
      let cross := pool (·.result.pairParts.2.2)
      let grossSync := weights.sync * Readout.pairCeiling pc pe pe
      let pairedSync := weights.sync * (pc+pe+cross)
      IO.println (s!"  paired timing /s control {fmtF (weights.sync*pc) 9} " ++
        s!"relative error {fmtF (weights.sync*pe) 9} interaction {fmtF (weights.sync*cross) 9} " ++
        s!"sync {fmtF pairedSync 9} envelope {fmtF grossSync 9} " ++
        "(observed first covers, posterior calibration unknown)")
      if freshCapacity cfg params then
        let rate (f : DirectAudit → Nat) := cfg.capBlock.toFloat *
          pool (fun t => (t.gaps.map (fun g => f g.checked.service.receipts.direct)).sum.toFloat / scale)
        let mature := pool (fun t =>
          (t.gaps.map (fun g : OutputGaps => g.checked.service.claims.mature)).sum.toFloat / scale)
        -- Per block, mature + (visible - mature) in natural numbers is max(mature,visible).
        let early := pool (fun t =>
          (t.gaps.map (fun g : OutputGaps => g.checked.service.receipts.early)).sum.toFloat / scale)
        let fixed := rate (·.fixed)
        let original := rate (·.original)
        let debit := rate (fun a => a.blocks - a.fixed)
        let credit := weights.missed * max 0 (mature + early - debit)
        let callbacks := (serviceLimits cfg weights).2
        let rest := weights.roughness * carriedRoughRate cfg params +
          weights.missed * sourceRate * jumpShare params + callbacks
        let margin := credit - (grossSync + ml + mt + rest)
        unless margin.isFinite && debit ≥ 0 && fixed ≥ 0 && original ≥ 0 do
          throw (IO.userError "Invalid fixed-index delivery rates")
        IO.println (s!"  direct deadline /s fixed {fmtF fixed 6} original {fmtF original 6} " ++
          s!"debit {fmtF debit 6} mature {fmtF mature 6} early {fmtF early 6} credit {fmtF credit 6} " ++
          s!"pair margin {fmtF margin 6} (window estimates, packet indices agree in expectation only)")
        let windowRate (f : WindowCredits → Nat) := pool (fun t =>
          (t.gaps.map (fun g : OutputGaps => f g.checked.service.claims.windows)).sum.toFloat / scale)
        let ready := windowRate (·.ready)
        let charged := windowRate (·.charged)
        let unseen := pool (fun t =>
          (t.gaps.map (fun g : OutputGaps => min g.slots g.unseenPrefix)).sum.toFloat / scale)
        let windowCredit := weights.missed * max 0 (ready + charged - debit)
        let windowMargin := windowCredit - (grossSync + ml + mt + rest)
        unless windowMargin.isFinite && credit ≤ windowCredit + 1e-8*(1+credit) do
          throw (IO.userError "Invalid receiver window comparison")
        IO.println (s!"  full window /s ready {fmtF ready 6} charged {fmtF charged 6} " ++
          s!"excess {fmtF (windowRate (·.excess)) 6} outside {fmtF (windowRate (·.outside)) 6} " ++
          s!"unseen {fmtF unseen 6} credit {fmtF windowCredit 6} gain {fmtF (windowCredit-credit) 6} " ++
          s!"pair margin {fmtF windowMargin 6} (window estimates only)")
        let leftRate (f : WindowCredits → Nat) := pool (fun t =>
          (t.gaps.map (fun g : OutputGaps => f g.checked.service.claims.remaining)).sum.toFloat / scale)
        let before := weights.missed * windowRate (fun x => x.excess + x.outside)
        let remaining := weights.missed * leftRate (fun x => x.excess + x.outside)
        let recurring := switchRate cfg params 0
        IO.println (s!"  outside rises /s excess {fmtF (leftRate (·.excess)) 6} " ++
          s!"outside {fmtF (leftRate (·.outside)) 6} overlap {fmtF (charged-leftRate (·.charged)) 6} " ++
          s!"weighted residual {fmtF before 6} remaining {fmtF remaining 6} " ++
          s!"(window estimates only), long-run rise allowance {fmtF recurring 6}")
      if 1 < cfg.capBuffer && freshCapacity cfg params then
        let count (t : Trial) := (t.gaps.map fun g => g.checked.service.receipts.atRequest).sum
        let offers := pool fun t => (count t).toFloat / scale
        let slow := cfg.rate / Float.exp maxClockLogRateK
        let z := Float.sqrt (2/pi)
        let paths := speakerMean fun j =>
          if cfg.host j == cfg.sender then 0 else slow*forwardTailUpper pi (o.transit cfg j) z o.cdfPairs
        let queues := speakerMean fun j => supplyQueueRate cfg.rate cfg.capBlock (cfg.host j == cfg.sender)
        let physical := queues + share*(pDrop+pRetry)*slow + paths
        let credit := weights.missed * max 0 (offers - physical)
        let motion := weights.roughness * carriedRoughRate cfg params
        let skips := weights.missed * sourceRate * jumpShare params
        let callbacks := (serviceLimits cfg weights).2
        let rest := motion + skips + callbacks
        let byProbes := credit - (s + l + t + rest)
        let byPairs := credit - (grossSync + ml + mt + rest)
        unless byProbes.isFinite && byPairs.isFinite && pairedSync ≤ grossSync + 1e-8*(1+grossSync) do
          throw (IO.userError "Invalid comparison of receiver proposals with timing costs")
        IO.println (s!"  request comparison /s offers {fmtF offers 6} physical {fmtF physical 6} " ++
          s!"credit {fmtF credit 6} motion {fmtF motion 6} skips {fmtF skips 6} " ++
          s!"callbacks {fmtF callbacks 6} probe margin {fmtF byProbes 6} pair margin {fmtF byPairs 6} " ++
          "(window estimates of open rates, no certificate)")
      -- Issued advances use the complete prefix, including any pre-capture slots.
      if o.windows && o.warm == 0 && trials.all (fun x =>
          x.commands.unseen == 0 && x.gaps.all (·.unseenPrefix == 0)) then
        let (erased, closure) := serviceLimits cfg weights
        let m := weights.missed
        let predicted := pool (·.commands.predictedMuted)
        let byClock := restartSkipRate cfg.rate tkn.speedBound m +
          skipPerMute tkn.speedBound m * (predicted + erased)
        let byCommand := pool advances + erasedSkipPrice tkn.speedBound m * erased
        let pace := weights.roughness * carriedRoughRate cfg params
        let byJump := playbackRateCap m cfg.rate * jumpShare params
        let skips := min (min byClock byCommand) byJump
        let credit := m * pool intervals
        let debit := s + l + t + (pace + byJump + closure)
        IO.println (s!"{label} service comparison /s credit {fmtF credit 9} timing {fmtF (s+l+t) 9} " ++
          s!"roughness {fmtF pace 9} jump {fmtF byJump 9} late {fmtF closure 9} " ++
          s!"net {fmtF (credit-debit) 9} (finite-window estimates of open terms, no certificate)")
        let charge := s + l + t + (pace + (m * predicted + skips + closure))
        unless charge.isFinite && 0 ≤ charge && 0 ≤ byClock && 0 ≤ byCommand && 0 ≤ byJump do
          throw (IO.userError "Invalid playback estimate from issued positions and pace")
        IO.println (s!"  carried receiver /s timing {fmtF (s+l+t) 9} roughness {fmtF pace 9} " ++
          s!"predictions {fmtF (m * predicted) 9} callbacks {fmtF closure 9} " ++
          s!"skips by clock {fmtF byClock 9} by position {fmtF byCommand 9} by jump {fmtF byJump 9} " ++
          s!"total {fmtF charge 9} margin {fmtF (floor-charge) 9} " ++
          "(finite-window estimates of open terms, no certificate)")
    for n in [0:params.fecParities+1] do
      let row (t : Trial) := t.physical.groups[n]?.getD {}
      let covered (t : Trial) := (row t).observed - (row t).parityShort - (row t).dataLate +
        (row t).outsideRepair
      for t in trials do
        unless (covered t - t.physical.repairedOnWire).abs ≤ 1e-8 * (1+t.physical.lostOnWire) do
          throw (IO.userError "Group repair accounting disagrees with actual deadlines")
      let tailRisk (t : Trial) := t.physical.risk - (row t).potential
      let ceiling (t : Trial) := tailRisk t + (row t).parityShort + (row t).dataLate
      let residual (t : Trial) := ceiling t - (row t).outsideRepair
      let groupMiss (t : Trial) := residual t + otherLate t + adjustment t
      for t in trials do
        let tol := 1e-8 * (1 + t.physical.lostOnWire + t.physical.risk + (averaged t).abs)
        unless tailRisk t ≥ -tol && (groupMiss t).isFinite &&
            (groupMiss t - averaged t - ((row t).observed - (row t).potential)).abs ≤ tol do
          throw (IO.userError "Group residual disagrees with the physical playback charge")
      let netRepair (t : Trial) := t.physical.risk - residual t
      IO.println (s!"  group losses ≤ {n}, frames/s potential {mean (fun t => (row t).potential)} " ++
        s!"observed minus potential {mean (fun t => (row t).observed - (row t).potential)} " ++
        s!"short parity {mean (fun t => (row t).parityShort)} late data {mean (fun t => (row t).dataLate)} " ++
        s!"other repairs {mean (fun t => (row t).outsideRepair)} net repair {mean netRepair} " ++
        s!"tail {mean tailRisk} wire ceiling {mean ceiling} " ++
        s!"residual wire losses {mean residual} (expectation only)")
      -- Corrections are signed until the expectation is taken. The threshold
      -- changes neither the controller nor the expected cost.
      reportCharge s!"group ≤ {n}" groupMiss (n == params.fecParities)
    for i in [0:params.fecParities+1] do
      let e := protectionBudget i
      let row (t : Trial) := t.physical.protectionCounts[i]?.getD {}
      let budget (t : Trial) := e * t.physical.risk
      let coeff := weights.missed * e
      let splitWidth := summarizeShifted trials (coeff * background) fun t => coeff * t.physical.disruption
      IO.println (s!"  long-run cutoff {fmtF e 8} weighted width/s capture cap {fmtF (coeff * sourceRate) 5} " ++
        s!"background cap plus estimated disruption {splitWidth} " ++
        s!"exposure estimate {mean (fun t => coeff * t.physical.risk)} (prefix estimates only)")
      let repairBudget (t : Trial) := e * t.physical.repairedOnWire
      let slack (t : Trial) := repairBudget t - (row t).omitted
      let wire (t : Trial) := budget t + (row t).shortfall
      let adjusted (t : Trial) := t.physical.risk - (row t).credit
      let miss (t : Trial) := adjusted t + otherLate t + adjustment t
      let through (t : Trial) := miss t - (row t).crossing
      let withParity (t : Trial) := through t - (row t).laterParity
      let residual (t : Trial) := (row t).later - (row t).laterParity
      let allowance (t : Trial) :=
        let x := row t
        stoppedAllowance e (x.credit + x.crossing) x.crossing t.physical.risk
      for t in trials do
        let tol := 1e-8 * (1+t.physical.lostOnWire)
        let earned := t.physical.priorRepair + t.physical.copyMass + t.physical.rankMass
        unless (row t).credit ≥ -tol && (row t).omitted ≥ -tol &&
            ((row t).credit + (row t).omitted - earned).abs ≤ tol &&
            (1-e)*t.physical.lostOnWire ≤ (row t).credit + (row t).shortfall + tol do
          throw (IO.userError "Capped credit disagrees with the opportunity budget")
        unless (through t).isFinite && (allowance t).isFinite && (row t).crossing ≥ -tol && (row t).later ≥ -tol &&
            ((row t).crossing + (row t).later - (row t).omitted).abs ≤ tol do
          throw (IO.userError "Crossing credit and remaining tail disagree with clipped credit")
        unless 0 ≤ (row t).observedParity && (row t).observedParity ≤ t.physical.repairedOnWire + tol do
          throw (IO.userError "A parity completion must be an actual repair of a lost original")
        let complete := t.physical.risk - earned + otherLate t + adjustment t
        unless (withParity t).isFinite && (row t).laterParity ≥ -tol && residual t ≥ -tol &&
            (withParity t - (complete + residual t)).abs ≤ tol do
          throw (IO.userError "Post-cutoff parity overlaps the stopped credit or exceeds the tail")
        unless (miss t).isFinite && (row t).noChance ≤ (row t).shortfall + tol &&
            (row t).shortfall ≤ (1-e)*t.physical.lostOnWire + tol &&
            (row t).protectedMiss ≤ t.physical.lostOnWire - t.physical.repairedOnWire + tol do
          throw (IO.userError "Invalid protection accounting")
      IO.println (s!"  protection {fmtF e 8} frames/s budget {mean budget} " ++
        s!"protected misses {mean (fun t => (row t).protectedMiss)} " ++
        s!"no chance {mean (fun t => (row t).noChance)} " ++
        s!"partial {mean (fun t => (row t).shortfall - (row t).noChance)} " ++
        s!"wire bound {mean wire} excess over observed {mean (fun t =>
          wire t - (t.physical.lostOnWire - t.physical.repairedOnWire))} (expectation only)")
      IO.println (s!"  capped {fmtF e 8} frames/s credit {mean (fun t => (row t).credit)} " ++
        s!"omitted {mean (fun t => (row t).omitted)} budget {mean budget} " ++
        s!"wire bound {mean adjusted} excess over observed {mean (fun t =>
          adjusted t - (t.physical.lostOnWire - t.physical.repairedOnWire))} (expectation only)")
      -- Both terms are evaluated on exactly the same draws. Neither
      -- the difference nor its sample mean is guaranteed nonnegative.
      IO.println (s!"  paired {fmtF e 8} frames/s repair budget {mean repairBudget} " ++
        s!"budget minus omitted {mean slack} " ++
        s!"weighted omission {mean (fun t => weights.missed * (row t).omitted)} (expectation only)")
      reportCharge s!"capped {fmtF e 8}" miss (i == params.fecParities)
      IO.println (s!"  through {fmtF e 8} frames/s crossing gain {mean (fun t => (row t).crossing)} " ++
        s!"later omitted {mean (fun t => (row t).later)} " ++
        s!"weighted gain {mean (fun t => weights.missed * (row t).crossing)} " ++
        s!"weighted tail {mean (fun t => weights.missed * (row t).later)} (expectation only)")
      -- Only this diagnostic uses the omitted tail to check the bound.
      -- The allowance itself needs neither a full replay nor the eventual outcome.
      IO.println (s!"  stopped {fmtF e 8} frames/s allowance {mean allowance} " ++
        s!"minus later omitted {mean (fun t => allowance t - (row t).later)} " ++
        s!"weighted allowance {mean (fun t => weights.missed * allowance t)} (expectation only)")
      reportCharge s!"through {fmtF e 8}" through (i == params.fecParities)
      IO.println (s!"  post-cutoff parity {fmtF e 8} frames/s gain {mean (fun t => (row t).laterParity)} " ++
        s!"remaining {mean residual} weighted gain {mean (fun t => weights.missed * (row t).laterParity)} " ++
        s!"weighted residual {mean (fun t => weights.missed * residual t)} (expectation only)")
      -- Each allowance applies after averaging. Keep the two signed
      -- estimates separate so the minimum is never taken per trial.
      IO.println (s!"  parity receipts {fmtF e 8} frames/s observed {mean (fun t => (row t).observedParity)} " ++
        s!"observed minus gain {mean (fun t => (row t).observedParity - (row t).laterParity)} " ++
        s!"allowances from stopped mass {mean (fun t => allowance t - (row t).laterParity)} " ++
        s!"from exposure {mean (fun t => budget t - (row t).crossing - (row t).laterParity)} (expectation only)")
      reportCharge s!"with parity {fmtF e 8}" withParity (i == params.fecParities)
      if i == params.fecParities then
        -- The analytic term is paid once outside the importance weights.
        -- The remainder is signed even on histories with no playback.
        let base := weights.sync * staticCap
        let rest (t : Trial) := charge withParity t - weights.sync * t.staticEnvelope
        let fitted := summarizeShifted trials base
        IO.println (s!"  parity and static estimates/s raw {mean (charge withParity)} " ++
          s!"remainder {mean rest} adjusted {fitted rest}")
        if o.warm == 0 then
          let n := o.runs.toFloat
          let v := average fun t => {chargedCosts t with sync := syncDiff t, missed := withParity t}
          let adjusted := {v with sync := v.sync + staticCap}
          let u := adjusted.weightedSum weights
          unless u.isFinite && (u - (base + sum rest/n)).abs ≤ 1e-8 * (1+u.abs) do
            throw (IO.userError "Incorrect static charge or likelihood weighting")
          if u ≥ silence/n then
            IO.println "  coarse finiteness bound for this prefix, adjusted charge reaches silence"
          else if 2*u ≥ silence/n then
            IO.println "  twice the estimated adjusted charge reaches silence on this prefix"
          if adjusted.sync < 0 then
            IO.println "  negative estimated sync after subtraction, sampling error exceeds the estimate"
          IO.println (s!"  adjusted prefix estimates only, charge/floor {ratio u (sum (·.arrival.floor)/n)} " ++
            s!"twice charge/silence {ratio (2*u) (silence/n)} " ++
            s!"charge minus floor {fitted (fun t => rest t - t.arrival.floor)}")
          let previous := u + weights.missed * sum refund / n
          IO.println (s!"  before playback refund, adjusted charge/s {fmtF previous 5} " ++
            s!"charge/floor {ratio previous (sum (·.arrival.floor)/n)} twice charge/silence {ratio (2*previous) (silence/n)}")
          let before := sum (·.arrival.beforeZero) / n
          let credit := weights.missed * before
          let remain (t : Trial) := rest t - weights.missed * t.arrival.beforeZero
          let price := sum (·.arrival.floorFromZero)/n
          let after (v : CostVec Float) := {v with missed := v.missed - before}
          let current := (after adjusted).weightedSum weights
          unless before ≤ observed.missed + 1e-8 && (current + credit - u).abs ≤ 1e-8 * (1+u.abs) do
            throw (IO.userError "The common pre-capture credit must be removed exactly once")
          IO.println (s!"  before capture zero, common mutes/s {mean (·.arrival.beforeZero)} " ++
            s!"cost/s {mean (fun t => weights.missed * t.arrival.beforeZero)}")
          IO.println (s!"  from zero only, blind {mean (fun t => t.result.costs.weightedSum weights -
              weights.missed * t.arrival.beforeZero)} charge {fitted remain} " ++
            s!"floor {mean (·.arrival.floorFromZero)} gap {fitted (fun t => remain t - t.arrival.floorFromZero)} " ++
            s!"charge/floor {ratio current price} twice charge/silence {ratio (2*current) (silence/n-credit)}")
          if current ≥ silence/n-credit then
            IO.println "  coarse finiteness bound from zero, charge reaches silence"
          reportPrefix "from capture zero" weights (after observed) (after adjusted) price (silence/n-credit)
          reportPrefix "parity and static" weights observed adjusted (sum (·.arrival.floor)/n) (silence/n)
          -- The comparison theorem adds the analytic width to full repair
          -- accounting. The sampled parity charge already contains a tail.
          -- Remove it first, then add the width outside the likelihood sum.
          let full (t : Trial) := remain t - weights.missed * residual t
          let width := e * analytic
          let fromZero := after adjusted
          let bounded := {fromZero with missed := fromZero.missed - sum residual/n + width}
          let upper := bounded.weightedSum weights
          let prior := upper + coeff * (peak - analytic)
          let analyticBase := base + weights.missed * width
          unless upper.isFinite && prior ≥ upper &&
              (upper - (analyticBase + sum full/n)).abs ≤ 1e-8 * (1+upper.abs) do
            throw (IO.userError "The analytic repair allowance must replace the sampled tail once")
          IO.println (s!"  analytic allowance from zero, prefix estimates only, cutoff {fmtF e 8} " ++
            s!"peak charge {fmtF prior 5} peak charge/floor {ratio prior price} " ++
            s!"charge {summarizeShifted trials analyticBase full} " ++
            s!"gap {summarizeShifted trials analyticBase (fun t => full t - t.arrival.floorFromZero)} " ++
            s!"charge/floor {ratio upper price} twice charge/silence {ratio (2*upper) (silence/n-credit)}")
          if upper ≥ silence/n-credit then
            IO.println "  coarse finiteness bound from zero, analytic allowance reaches silence"
          reportPrefix "analytic allowance" weights (after observed) bounded price (silence/n-credit)
          if 0 < o.staticRuns then
            -- Retain the signed remainder on the playback draws. Substitute
            -- the independent propagation average once, outside their weights.
            let split := {bounded with sync := v.sync + splitMean.avg}
            let amount := split.weightedSum weights
            let se (f : Trial → Float) := if o.staticRuns < 2 || o.runs < 2 then "n/a" else
              let avg := sum f/n
              let ss := (trials.map fun t => square (t.weight * f t - avg)).sum
              fmtF (Float.sqrt (ss/(n*(n-1)) + square (weights.sync * splitMean.se o.staticRuns.toFloat))) 5
            unless amount.isFinite && (amount - (weights.sync * splitMean.avg +
                weights.missed * width + sum full/n)).abs ≤ 1e-8 * (1+amount.abs) do
              throw (IO.userError "Replaced the propagation average incorrectly")
            IO.println (s!"  split integration from zero, prefix estimates only, charge {fmtF amount 5} (SE {se full}) " ++
              s!"charge/floor {ratio amount price} twice charge/silence {ratio (2*amount) (silence/n-credit)}")
            -- Correct playback with exactly the same static term. Their
            -- paired difference thus has no propagation sampling noise.
            let playback (t : Trial) := t.result.costs.weightedSum weights -
              weights.missed * t.arrival.beforeZero - weights.sync * t.staticEnvelope
            let cost := weights.sync * splitMean.avg + sum playback/n
            let extra := weights.missed * width
            let gap (t : Trial) := full t - playback t
            unless cost.isFinite && (amount - cost - extra - sum gap/n).abs ≤
                1e-8 * (1+amount.abs+cost.abs) do
              throw (IO.userError "Static correction did not cancel in the paired difference")
            IO.println (s!"  playback with split integration/s {fmtF cost 5} (SE {se playback}) " ++
              s!"estimated endpoints/floor {ratio (cost-weights.sync*propagationError) price} to {ratio cost price} " ++
              s!"(exclude sampling error), paired charge minus playback/s {summarizeShifted trials extra gap}")
            if amount ≥ silence/n-credit then
              IO.println "  coarse finiteness bound from zero, split estimate reaches silence"
            if split.sync < 0 then IO.println "  negative sync estimate after propagation subtraction"
            reportPrefix "split integration" weights (after observed) split price (silence/n-credit)
            -- Keep the measured post-cutoff parity credit. Only the remaining
            -- non-parity tail separates this charge from full recovery.
            -- The analytic width bounds that tail in the long run. Do not
            -- clip the signed correction to the width on individual draws.
            let retained := {fromZero with sync := split.sync}
            let total := retained.weightedSum weights
            let tail (t : Trial) := weights.missed * residual t
            let excess (t : Trial) := remain t - t.arrival.floorFromZero
            let change := extra - sum tail/n
            let scale := 1 + amount.abs + total.abs + cost.abs
            unless total.isFinite && (amount - total - change).abs ≤ 1e-8 * scale &&
                (total - weights.sync * splitMean.avg - sum remain/n).abs ≤ 1e-8 * scale &&
                (total - cost - sum (fun t => remain t - playback t)/n).abs ≤ 1e-8 * scale do
              throw (IO.userError "Parity credit or split propagation was applied twice")
            IO.println (s!"  parity and split from zero, prefix estimates only, charge {fmtF total 5} (SE {se remain}) " ++
              s!"gap {fmtF (total-price) 5} (SE {se excess}) charge/floor {ratio total price} " ++
              s!"twice charge/silence {ratio (2*total) (silence/n-credit)}")
            IO.println (s!"  paired parity and split/s omitted {mean tail} analytic width {fmtF extra 5} " ++
              s!"allowance minus omitted {summarizeShifted trials extra (fun t => -tail t)} " ++
              s!"charge minus playback {mean (fun t => remain t - playback t)}")
            if total ≥ silence/n-credit then
              IO.println "  coarse finiteness bound from zero, parity and split estimate reaches silence"
            reportPrefix "parity and split" weights (after observed) retained price (silence/n-credit)
            -- The complete service calculation integrates each useful send
            -- separately. Keep the same floor, clock term and prefix as above.
            let delivered (t : Trial) := service t - weights.missed * t.arrival.beforeZero -
              weights.sync * t.staticEnvelope
            let billed := {retained with missed := sum (fun t => net t + correction t)/n - before}
            let bill := billed.weightedSum weights
            let paired (t : Trial) := delivered t - playback t
            unless bill.isFinite && (bill - weights.sync * splitMean.avg - sum delivered/n).abs ≤
                1e-8 * (scale + bill.abs) do
              throw (IO.userError "The copy split must preserve the full service charge")
            IO.println (s!"  split service from zero, prefix estimates only, charge {fmtF bill 5} (SE {se delivered}) " ++
              s!"gap {fmtF (bill-price) 5} (SE {se (fun t => delivered t - t.arrival.floorFromZero)}) " ++
              s!"charge/floor {ratio bill price} twice charge/silence {ratio (2*bill) (silence/n-credit)}")
            IO.println (s!"  split service paired differences /s minus playback {mean paired} " ++
              s!"minus parity charge {mean (fun t => delivered t - remain t)}")
            if bill ≥ silence/n-credit then
              IO.println "  coarse finiteness bound from zero, split service estimate reaches silence"
            reportPrefixGap trials weights playback splitMean.avg (cost-price) se
            reportPrefix "split service" weights (after observed) billed price (silence/n-credit)
    let credit (t : Trial) := t.physical.priorRepair + t.physical.copyMass + t.physical.rankMass
    IO.println (s!"  repair opportunities /s prior {mean (·.physical.priorRepair)} " ++
      s!"pivotal {mean (·.physical.attempts)} copy {mean (·.physical.copyMass)} " ++
      s!"decode {mean (·.physical.rankMass)}")
    IO.println (s!"  repair credit /s averaged {mean credit} " ++
      s!"realized minus averaged {mean (fun t => t.physical.repairedOnWire - credit t)} " ++
      s!"missed estimate {mean (fun t => averaged t + t.physical.repairedOnWire - credit t)} " ++
      "(in expectation only)")
    IO.println (s!"  deadline mass /s initial misses {mean (·.physical.initialMiss)} " ++
      s!"minus copy {mean (·.physical.laterCopy)} parity {mean (·.physical.laterParity)} " ++
      s!"other systematic completion {mean (·.physical.laterRank)} " ++
      s!"plus unissued or local late {mean (·.physical.outside)}")
    IO.println (s!"  copy credit /s at handover {mean (·.physical.handoverCopy)} " ++
      s!"scheduled {mean (·.physical.scheduledCopy)} requested {mean (·.physical.requestedCopy)} total {mean (·.physical.laterCopy)}")
    IO.println (s!"  service estimate /s net late {mean net} " ++
      s!"realized minus averaged {mean (fun t => t.demand.nominal - net t)} " ++
      s!"playback adjustment {mean correction} missed estimate {mean (fun t => net t + correction t)} " ++
      "(in expectation only)")
    for t in trials do
      let joint := ({chargedCosts t with missed := schedule t}).weightedSum weights
      let diff := weights.missed * (t.demand.nominal - net t)
      unless (service t).isFinite do
        throw (IO.userError "Nonfinite service estimate")
      unless (joint - service t - diff).abs ≤ 1e-8 * (1 + joint + (debit t).abs) do
        throw (IO.userError "Weighted service credits disagree with the schedule correction")
    IO.println (s!"  weighted service /s after initial sends {mean debit} minus copy {mean copy} " ++
      s!"minus parity {mean parity} minus other systematic completion {mean decode} " ++
      s!"total {mean service} (in expectation only)")
    if o.warm == 0 then
      IO.println s!"  service minus arrival floor, prefix estimate only {mean (fun t => service t - t.arrival.floor)}"
    let term (get : WindowTerms Float → Float) := mean fun t => get t.audit.terms
    IO.println s!"  delivery grid only, uncovered blocks {mean (fun t => t.audit.uncovered.toFloat)}"
    IO.println s!"  applied {term (·.applied)} hindsight {term (·.alternative)} gap {term (fun x => x.applied-x.alternative)}"
    IO.println (s!"  weighted late source blocks {mean (·.audit.lateDebit)} allowance {mean (·.audit.lateCap)} " ++
      s!"command price deducted {mean (fun t => t.audit.terms.applied - t.audit.lateDebit)}")
    IO.println (s!"  offer minimum, winning fee {mean (·.audit.winningFee)} " ++
      s!"stored minus raw {mean (·.audit.limiterShift)} " ++
      s!"previous late allowance {mean (·.audit.pricedLateCap)} " ++
      s!"slack removed {mean (fun t => t.audit.pricedLateCap - t.audit.lateCap)}")
    IO.println (s!"  fixed offers, regret {mean (·.audit.menu.regret)} " ++
      s!"signed fee correction {mean (·.audit.menu.priceShift)} " ++
      s!"restriction {mean (·.audit.menu.restriction)} " ++
      s!"before margin {mean (·.audit.menu.beforeMargin)}")
    IO.println (s!"  reachable grid, search {mean (·.audit.menu.search)} " ++
      s!"descent {mean (·.audit.menu.descent)} " ++
      s!"search after opening {mean (fun t => t.audit.menu.search - t.audit.openingRestriction)}")
    IO.println (s!"  offer range, common cap {mean (·.audit.menu.commonCap)} " ++
      s!"old endpoint {mean (·.audit.menu.lowerEndpoint)} " ++
      s!"forecast ceiling {mean (·.audit.menu.forecastCeiling)}")
    IO.println (s!"  offer range, opening common cap {mean (·.audit.openingCommonCap)} " ++
      s!"opening ceiling {mean (fun t => t.audit.openingRestriction - t.audit.openingCommonCap)} " ++
      s!"later ceiling {mean (fun t => t.audit.menu.forecastCeiling -
        (t.audit.openingRestriction - t.audit.openingCommonCap))}")
    IO.println (s!"  waiting, refit {mean (·.audit.waiting.cost.refit)} " ++
      s!"envelope {mean (·.audit.waiting.cost.envelope)} priced {mean (·.audit.waiting.cost.priced)} " ++
      s!"bound {mean (·.audit.waiting.bound)} " ++
      s!"late bound {mean (fun t => t.audit.lateCap + t.audit.waiting.bound - t.audit.menu.forecastCeiling)}")
    IO.println (s!"  waiting, signed error {mean (·.audit.waiting.error)} " ++
      s!"forecast margin {mean (·.audit.waiting.margin)} slack {mean (·.audit.waiting.slack)}")
    IO.println (s!"  waiting, prior {mean (·.audit.waiting.prior)} " ++
      s!"reporting {mean (·.audit.waiting.reporting)} drift {mean (·.audit.waiting.drift)}")
    IO.println (s!"  joint waiting, gain {mean (·.audit.waiting.joint)} " ++
      s!"excess {mean (fun t => t.audit.waiting.joint - t.audit.menu.forecastCeiling)} " ++
      s!"saving {mean (fun t => t.audit.waiting.bound - t.audit.waiting.joint)}")
    reportWaitingFit cfg params trials.reverse
    IO.println (s!"  fixed offers at opening, regret {mean (·.audit.openingRegret)} " ++
      s!"restriction {mean (·.audit.openingRestriction)}")
    IO.println s!"  hysteresis {term (·.hysteresis)} forecast to reports {term (·.prior)} reporting {term (·.reporting)}"
    IO.println s!"  drift {term (·.drift)} minus rejected advantage {term (·.rejected)}"
    IO.println (s!"  priced prior {mean (fun t => t.audit.terms.prior - t.audit.restoredTiming)} " ++
      s!"restored timing {mean (·.audit.restoredTiming)} prior cap {mean (·.audit.priorCap)} " ++
      s!"gap using cap {mean (fun t => t.audit.terms.applied - t.audit.terms.alternative -
        t.audit.terms.prior + t.audit.restoredTiming + t.audit.priorCap)}")
    IO.println (s!"  before downward limit {mean (·.audit.rawGap)} floor price {mean (·.audit.floorCap)} " ++
      s!"held ms {mean (fun t => 1000*t.audit.heldDelay)}")
    IO.println (s!"  spread price on grid {mean (·.audit.gridShift)} " ++
      s!"fractional change {mean (·.audit.fractionalShift)}")
    IO.println (s!"  retained miss term reduction {mean (·.audit.retained)} " ++
      s!"net floor price {mean (fun t => t.audit.floorCap - t.audit.retained)}")
    IO.println (s!"  intermediate deadlines, savings including incumbent price {mean (·.audit.scoreSaved)} " ++
      s!"after switch price {mean (·.audit.capCredit)}")
    IO.println (s!"  initial and large steps, amortized buffer price {mean (·.audit.bufferPrice)} " ++
      s!"forecast gain {mean (·.audit.jumpGain)} coarse hold ceiling {mean (·.audit.holdCeiling)}")
    IO.println (s!"  commanded frames/s added {mean (·.audit.grossRise)} " ++
      s!"net {mean (·.audit.netRise)} balance limit {mean (·.audit.riseLimit)}")
    IO.println s!"  first fill share (zero before a decision) {mean (·.audit.firstShare)}"
    IO.println (s!"  weighted fill/s charged once {mean (fun t => weights.missed*t.audit.grossRise - t.audit.unpaid)} " ++
      s!"unpriced {mean (·.audit.unpaid)} unpriced limit {mean (·.audit.unpaidLimit)}")
    IO.println (s!"  nominal prefix per speaker, unpaid/s {mean (·.audit.prefixUnpaid)} " ++
      s!"deferred once/s {mean (·.audit.prefixDeferred)} " ++
      s!"outstanding/s {mean (fun t => t.audit.prefixUnpaid + t.audit.prefixDeferred)} " ++
      s!"change allowance/s {mean (·.audit.prefixAllowance)} " ++
      s!"opening refund/s {mean (·.audit.prefixRefund)} " ++
      s!"later level changes/s {mean (·.audit.revisions)} recurring price/s {mean (·.audit.recurring)}")
    IO.println (s!"  delivery gap plus commanded fill/s {mean (fun t =>
      t.audit.terms.applied - t.audit.terms.alternative + weights.missed*t.audit.grossRise)} " ++
      s!"fill allowance {mean (·.audit.fillLimit)} bound {mean (fun t => t.audit.pricedBound + t.audit.fillLimit)}")
    IO.println (s!"  one-round fill at stored levels {mean (·.audit.fullBuffer)} " ++
      s!"above posted fill {mean (fun t => t.audit.fullBuffer - t.audit.bufferPrice)}")
    IO.println (s!"  recovery comparisons with exposure {mean (fun t => t.audit.recoveryOffers.toFloat)} " ++
      s!"deferred fill restored in switch cap {mean (·.audit.deferredFill)}")
    IO.println (s!"  hold cap {mean (·.audit.holdCap)} " ++
      s!"gap using hold and floor prices {mean (·.audit.pricedBound)}")
    IO.println s!"  retained delay deducted from switch cap {mean (·.audit.paidRetention)}"
    IO.println s!"  of which beyond the feedback window {mean (·.audit.paidTail)}"
    IO.println (s!"  retention per second, full proposal reserve {mean (·.audit.proposalReserve)} " ++
      s!"round price {mean (fun t => retentionShare params * t.audit.proposalReserve)} " ++
      s!"switch allowance saved at same proposal {mean (·.audit.renewalCredit)}")
    IO.println (s!"  once per commitment/s, available credit {mean (·.audit.roundSaving)} " ++
      s!"fill allowance saved {mean (·.audit.fillSaving)} " ++
      s!"gross allowance {mean (fun t => t.audit.fillLimit + t.audit.fillSaving)}")
    IO.println (s!"  joint switch cap {mean (·.audit.switchCap)} gap plus priced buffering " ++
      s!"{mean (fun t => t.audit.terms.applied - t.audit.terms.alternative + t.audit.bufferPrice)} " ++
      s!"bound {mean (fun t => t.audit.pricedBound + (t.audit.switchCap - t.audit.holdCap))}")
    IO.println s!"  blocked row allowance removed {mean (·.audit.excludedPrior)}"
    IO.println (s!"  one-sided interval cap {mean (·.audit.intervalCap)} " ++
      s!"credit from signed prior {mean (fun t => t.audit.intervalCap - t.audit.terms.prior + t.audit.restoredTiming)} " ++
      s!"gap using signed intervals {mean (·.audit.directBound)}")
  let a := observed
  IO.println (s!"  Weighted sync={fmtF (a.sync*weights.sync)} lat={fmtF (a.latency*weights.latency)} " ++
    s!"track={fmtF (a.tracking*weights.tracking)} rough={fmtF (a.roughness*weights.roughness)} " ++
    s!"miss={fmtF (a.missed*weights.missed)}")

  return samples trials pending

end

-- The replay fixture is data outside the research library. Read it through
-- the same schema and support checks as any user-supplied population.
private def replayPrior : Except String Lean.Json :=
  Lean.Json.parse (include_str "fixtures/historical-prior.json")

/-- All profiles share the physical risk per destination before admission. -/
private def reportPopulationLimits [pop : WorldPrior Float] (rate : Float) (block : Nat) : IO Unit := do
  let (load,starts,callback) : Float × Float × Float := disruptionMoments
  let factor : Float := queueModulationRatio
  let (work,jump,fifo) := disruptionRates rate block
  let total := work + jump + fifo
  let (drop,mac) := densityLossCaps (Float.acos (-1))
  let source := rate * Float.exp maxClockLogRateK
  let risk := min source (source * (drop + mac) + total)
  let (q2,g2,g6,b2) : Float × Float × Float × Float := reportMoments
  let (biasWork,biasRate,biasVariance,biasSq) : Float × Float × Float × Float := biasMoments
  let width := block.toFloat / rate
  let (active,biasBound) := biasWindow width
  let (hostCount,hostCountSq) := regimeCountMoments pop.hostSwitchRate width
  let (linkCount,linkCountSq) := regimeCountMoments pop.linkSwitchRate width
  let quantities := [("target fourth moment (s⁴)", (targetFourth : Float)),
    ("callback fourth moment cap (s⁴)", callback),
    ("device half-step squared envelope (s²)", q2),
    ("Gaussian report second moment cap (s²)", g2),
    ("Gaussian report sixth moment cap (s⁶)", g6),
    ("report volatility sixth moment factor", reportVolatilitySixth),
    ("pause coefficient squared envelope", b2),
    ("timestamp bias work (s/s)", biasWork), ("timestamp bias episodes (/s)", biasRate),
    ("bias load times duration (s)", biasVariance), ("bias amplitude second moment (s²)", biasSq),
    ("bias backlog coefficient", backlogFactor pop.biasCap),
    ("bias activity factor in one nominal block", active),
    ("bias squared envelope in one nominal block (s²)", biasBound),
    ("host regime count in one nominal block", hostCount), ("host count second moment", hostCountSq),
    ("link regime count in one nominal block", linkCount), ("link count second moment", linkCountSq),
    ("queue modulation factor", factor),
    ("five queues, added work cap (s/s)", factor * load),
    ("five queues, episode rate cap (/s)", factor * starts),
    ("work (frames/s)", work), ("episode starts (frames/s)", jump),
    ("callback FIFO (frames/s)", fifo), ("per-remote disruption coefficient (frames/s)", total),
    ("background drop (frames/s)", source * drop), ("quiet MAC exhaustion (frames/s)", source * mac),
    ("per-remote release risk cap (frames/s)", risk)]
  for (name,x) in quantities do
    unless x.isFinite && x > 0 do
      throw (IO.userError s!"{name} is outside the positive Float range for this population")
  IO.println "Float evaluation of population moments. All weight profiles share these terms."
  IO.println s!"Release formula at {fmtF rate 0} Hz, {block} frames per capture block."
  for (name,x) in quantities do
    -- Fixed-point output can silently round a fourth moment to zero or overflow UInt64.
    let value := if 1e-6 ≤ x && x < 1e10 then fmtF x 9
      else if 1e-15 ≤ x && x < 1e-6 then fmtF x 18
      else (positiveNumber x).compress
    IO.println s!"  {name} {value}"
  if risk ≥ rate then
    IO.println "The release risk reaches the nominal frame rate. Coarse finiteness bound."
  IO.println "No playback or oracle simulation. The reported rates use Float arithmetic."

/-- A band can replace any lognormal median and spread. For two durations
the same conditional distribution gives exchangeable, independent draws. -/
private def expandBand (name : String) (j : Lean.Json) : Except String Lean.Json := do
  let .obj fields := j | return j
  unless fields.contains "lower" || fields.contains "upper" || fields.contains "z" do return j
  for (k,_) in fields.toList do
    unless ["lower","upper","z","slope","exchangeable"].contains k do
      throw s!"Unexpected key {name}.{k} in a physical band"
  let read (k : String) : Except String Float := do
    let x := (← (← j.getObjVal? k).getNum?).toFloat
    unless x.isFinite && 0 < x do throw s!"{name}.{k} must be finite and positive"
    return x
  let lo ← read "lower"
  let hi ← read "upper"
  unless lo < hi do throw s!"{name}.lower must be smaller than {name}.upper"
  let law := scaleFromBandK lo hi (← read "z")
  unless law.median.isFinite && law.logSd.isFinite && 0 < law.median && 0 < law.logSd do
    throw s!"{name} cannot be represented at Float precision"
  let center := positiveNumber law.median
  let spread := positiveNumber law.logSd
  let slope := (fields.get? "slope").toList.map fun x => ("slope", x)
  if fields.contains "exchangeable" then
    unless (← (← j.getObjVal? "exchangeable").getBool?) do
      throw s!"Specify both duration centers for nonexchangeable {name}"
    return Lean.Json.mkObj ([("first",center), ("second",center), ("logSd",spread)] ++ slope)
  return Lean.Json.mkObj ([("median",center), ("logSd",spread)] ++ slope)

/-- Reject ignored keys and nonnumeric inputs even if derived FromJson
would accept them. Domain restrictions are shared with the real model. -/
private partial def checkPrior (shape value : Lean.Json) (path : String) :
    Except String Unit := do
  match shape with
  | .obj fields =>
    let input ← value.getObj?
    for (k,_) in input.toList do
      unless fields.contains k do throw s!"Unknown prior parameter {path}.{k}"
    for (k,v) in fields.toList do
      checkPrior v (← value.getObjVal? k) (path ++ "." ++ k)
  | _ =>
    unless (← value.getNum?).toFloat.isFinite do throw s!"{path} must be finite"

/-- A caller may explicitly tie a family of distributions together. This
also reads the original shared-law files. Reject any ambiguous mixture. -/
private def expandSharedLaw (raw : Lean.Json) (shared : String) (keys : List String) :
    Except String Lean.Json := do
  let input ← raw.getObj?
  let some value := input.get? shared | return raw
  let mut result := input.erase shared
  for key in keys do
    if input.contains key then throw s!"Specify either {shared} or separate laws, including {key}"
    result := result.insert key value
  return .obj result

private def decodePrior (raw : Lean.Json) : Except String (WorldPrior Float) := do
  let fields ← raw.getObj?
  if fields.contains "selfRtt" || fields.contains "selfSpread" then
    throw "Remove selfRtt and selfSpread. The shared channel is timed at the sender."
  let rates ← expandSharedLaw raw "switchRate"
    ["hostSwitchRate", "linkSwitchRate", "channelSwitchRate"]
  let times ← expandSharedLaw rates "modulationTime"
    ["hostModulationTime", "linkModulationTime", "deviceModulationTime", "channelModulationTime"]
  let fields ← (← times.getObj?).toList.mapM fun (k,v) => do pure (k, ← expandBand k v)
  let j := Lean.Json.mkObj fields
  let prior : WorldPrior Float ← Lean.fromJson? j
  checkPrior (Lean.toJson prior) j "prior"
  unless prior.positiveInputs.all (0 < ·) do
    throw "Expected positive medians, spreads, network amplitudes and widths"
  unless prior.fractions.all (fun x => 0 < x && x < 1) do
    throw "Probability caps, load caps and nicShare must lie strictly between zero and one"
  return prior

-- The original queue proof assumed a half-load ceiling. Exercise every
-- intensity above that threshold and reject the unstable boundary.
private def testQueueLoads (fixture : Lean.Json) : IO Unit := do
  let mut j := fixture
  for key in ["hostLoadCap", "linkLoadCap", "channelLoadCap", "lossLoadCap",
      "stallCap", "biasCap"] do
    for invalid in [0, 1] do
      if (decodePrior (j.setObjVal! key (Lean.toJson invalid))).toOption.isSome then
        throw (IO.userError s!"Invalid {key} accepted at {invalid}")
    j := j.setObjVal! key (Lean.toJson (0.75 : Float))
  let p ← IO.ofExcept (decodePrior j)
  let unit : Unisono.Spec.Logit Float := ⟨0,0,1⟩
  let _test : WorldPrior Float := {p with
    osLoad := unit, mediumLoad := unit, linkLoad := unit, outageLoad := unit
    lossLoad := unit, channelLoad := unit, stallLoad := unit, biasLoad := unit
    lossShort := ⟨1,1⟩, lossLong := ⟨1,2⟩}
  -- A weight of eight against two unit alternatives and a weight of
  -- four against one alternative both yield a share of four fifths.
  let a := Float.log 8
  let b := Float.log 4
  let loads := [hostBlockLoadK 0 0 a 0 0 0 0 0 false, hostBlockLoadK 0 0 0 0 a 0 0 0 true,
    linkBlockLoadK 0 a 0 0 0 0 0 false, linkBlockLoadK 0 0 0 a 0 0 0 true,
    channelStormLoadK 0 b 0 0, stormLossLoadK 0 b 0 0, macHolLoadK 0 b, devBiasLoadK 0 b]
  unless loads.all (fun load => (load - 0.6).abs < 1e-12) &&
      (stormLossMean1K b - 4).abs < 1e-12 && (stormLossMean2K b - 16).abs < 1e-12 do
    throw (IO.userError "Queue loads or the two burst-loss spreads ignored the supplied law")

private def testSplitScale (fixture : Lean.Json) : IO Unit := do
  for bad in [(0 : Int), -1] do
    if (decodePrior (fixture.setObjVal! "splitCap" (Lean.toJson bad))).toOption.isSome then
      throw (IO.userError "A nonpositive log-odds spread was accepted")
  let p ← IO.ofExcept (decodePrior (fixture.setObjVal! "splitCap" (Lean.toJson (4 : Float))))
  let _p : WorldPrior Float := {p with split := ⟨0,0,1⟩}
  let spread := splitSpreadK (0 : Float) 0 0
  let share := sigmoidK spread
  let unitInfo := 3 + 6 * Float.exp 0.5 + 3 * Float.exp 2
  unless spread == 2 && 0.5 < share && share < 1 &&
      (share + sigmoidK (-spread) - 1).abs < 1e-12 &&
      (splitShiftInfoK (1 : Float) - unitInfo).abs < 1e-12 &&
      splitShiftInfoK spread > unitInfo do
    throw (IO.userError "Directional log odds were clipped or priced as a probability")

private def testSignedPropagation (base : WorldPrior Float) : IO Unit := do
  -- Tilted median of either endpoint. Exactly half its squared mass
  -- clears this cutoff. For decreasing delay one cannot multiply by
  -- the order probability again, because the events reinforce each other.
  let _p : WorldPrior Float := {base with
    sharedNetwork := 1, privateNetwork := 1,
    routeRtt := 0, rtt := ⟨1,-0.5,0.5⟩, splitCap := 0.4, split := ⟨0,0,1⟩}
  let pi := Float.acos (-1)
  let b := Float.exp 1.5
  let pairs := 3
  let cut := productRttSqUpper pi b pairs
  let sel := midpointRttSqUpper pi b pairs
  let order := rttOrderCap pi pairs
  unless (cut-b).abs < 1e-10 && (sel-2*b*order).abs < 1e-10 &&
      0 < order && order < 0.5 && cut*order < sel && truncatedRttSqUpper pi b pairs == sel &&
      (splitOddsBudget pi pairs - (1 + Float.exp 0.5 / 2)).abs < 1e-10 &&
      (staticOffsetSqUpper pi b pairs + splitCredit pi b pairs -
        splitMomentCap 0.4 * sel).abs < 1e-10 do
    throw (IO.userError "RTT cutoff, order or directional split ignored the signed response")
  -- With a negative response the peer only shares the global
  -- innovation. Treating it as another copy of the host changes the cap.
  let _nic : WorldPrior Float := {_p with nic := ⟨0.2,-1,0.5⟩, nicShare := 0.4}
  let (mean,sq) := admittedNicMoments pi 1
  let mass (k : Float) :=
    let z := -k / Float.sqrt 0.75
    normalCdfUpper pi z + normalCdfUpper pi (z/2)
  let cap := 0.08 * Float.exp 1.125
  unless (mean - cap * mass 1).abs < 1e-10 &&
      (sq - square 0.08 * Float.exp 4.5 * mass 2).abs < 1e-10 &&
      mean > cap * 2 * normalCdfUpper pi (-1 / Float.sqrt 0.75) &&
      admittedNicMoments pi 0 == (0,0) do
    throw (IO.userError "NIC selection ignored the covariance with each endpoint")
  -- Negative response shifts the inverse moment toward the selected
  -- endpoint. Reusing the ordinary squared RTT tilt would reverse it.
  let inv := inverseRttSqUpper pi pairs
  let expected := 2 * b * centralCdfUpper pi (1 / Float.sqrt 2) pairs
  unless (inv - expected).abs < 1e-10 && sel < inv &&
      driftRttRisk pi 0 1 pairs == 0 && driftRttRisk pi 1 1 pairs == 1 &&
      pairRateEnvelope ((0,0) : Float × Float) (0,0) == 0 do
    throw (IO.userError "Inverse propagation or clock-drift risk used an incorrect tilt")
  let ppm := 1e-6
  let stretch := Float.exp (2 * maxClockLogRateK)
  let pair (x y a b : Float) := pairRateEnvelope (x * ppm,a * ppm) (y * ppm,b * ppm)
  unless pair 7 7 0 0 == 0 && (pair 7 (-7) 0 0 - 14 * ppm * stretch).abs < 1e-16 &&
      (pair 7 7 2 3 - 5 * ppm * stretch).abs < 1e-16 &&
      pair 0 1e6 0 0 == stretch - 1 do
    throw (IO.userError "Relative drift must cancel common skew and retain both wander bands")
  let _link : WorldPrior Float := {_p with
    beaconLoad := ⟨-3,0,1⟩,
    beaconCap := 0.5, beaconPeriod := ⟨0.2,0.1⟩, linkSwitchRate := ⟨0.01,0.1⟩}
  let atZero := beaconWindowMoment pi 1 0 2
  let atOne := beaconWindowMoment pi 1 1 2
  let count := (regimeCountMoments WorldPrior.linkSwitchRate (1 : Float)).1
  unless beaconTilt (K := Float) 2 == 2 && beaconWindowMoment pi 0 1 1 == 0 &&
      atZero > 0 && (atOne / atZero - count).abs < 1e-10 &&
      beaconPeak ⟨42⟩ 0 0 ≤ beaconPeak ⟨42⟩ 0 1 do
    throw (IO.userError "Beacon peak did not follow the gate and redraw law")
  let _high : WorldPrior Float := {_link with beaconLoad := ⟨3,0,1⟩}
  unless beaconTilt (K := Float) 1 == 0 &&
      beaconWindowMoment pi 1 1 1 == beaconWindowMoment pi 1 0 1 &&
      jitterVolatility (0 : Float) == 1 do
    throw (IO.userError "Invalid saturation bound for beacon or jitter modulation")
  let _flat : WorldPrior Float := {_p with rtt := ⟨1,0,0.5⟩}
  -- At zero loading the two endpoint delays coincide, even with private scores.
  let mid := Float.exp 0.5
  unless (truncatedRttSqUpper pi mid pairs - mid / 2).abs < 1e-10 &&
      (admittedNetExpUpper pi 1 1 - Float.exp 1 * normalCdfUpper pi 0).abs < 1e-10 do
    throw (IO.userError "Equal endpoint delays must be charged once")

private def testPopulation (rate : Float) (block : Nat) : IO Unit := do
  let fixture ← IO.ofExcept replayPrior
  testQueueLoads fixture
  testSplitScale fixture
  let wide := UInt64.size.toFloat
  unless fmtF wide 12 == toString UInt64.size && fmtF (-wide) 6 == "-" ++ toString UInt64.size do
    throw (IO.userError "Large finite moments and costs must survive fixed-point overflow")
  let base ← IO.ofExcept (decodePrior fixture)
  testSignedPropagation base
  -- A two-sample block with one second between outputs. Dropping
  -- the second deadline overcharges misses.
  let _deadline : WorldPrior Float := base
  let pause := pauseSplit 1 1 2
  let slow := Float.exp (-maxClockLogRateK)
  let first := firstLateLimit 1 1 2 pause
  let last := firstLateLimit 1 2 2 pause
  unless 0 < pause && pause < slow && first ≤ firstLateLimit 1 1 2 (slow/2) &&
      0 < last && last < first && lateSlotLimit 1 1 2 pause == first + last &&
      lostCreditLimit 1 1 1 2 pause < 2 * first &&
      lostCreditLimit 2 1 1 2 pause == 2*(first+last) do
    throw (IO.userError "Callback pricing ignored partial blocks")
  -- With log variance v and median exp(1-v/2), t=1 has optimal
  -- tilt one. The two-sample block has more slack on its last sample.
  for slope in [(-1 : Float), 0, 1] do
    let v := 1 + slope * slope
    let _p : WorldPrior Float := {base with callback := ⟨Float.exp (1-v/2), slope, 1⟩}
    let lead := Float.exp (-maxClockLogRateK)
    let a := callbackTilt 1
    let miss := callbackMissLower 1 a
    let single := receiverRate 1 lead 1 callbackTilt
    let pair := receiverRate 1 lead 2 callbackTilt
    unless (a-1).abs < 1e-12 && (miss - Float.exp (-1-v/2)).abs < 1e-12 &&
        (single - lead * miss).abs < 1e-12 && single / 2 < pair && pair < single &&
        receiverRate 1 (2*lead) 1 callbackTilt < single && callbackMissLower 1 0 < miss do
      throw (IO.userError "Receiver lower bound lost a loading, block slack or tilt")
  -- Identical unit log spreads make the change of the upper duration
  -- exact when the first component overtakes the second.
  let exposure (a b : Float) :=
    let _p : WorldPrior Float := {base with outage := ⟨a,b,0,1⟩}
    (outageExposure (0 : Float), (outageSpan : Float))
  let (x,t) := exposure 1 2
  let (y,t') := exposure 2 1
  let (z,_) := exposure 2 2
  unless x > 0 && (y/x-2).abs < 1e-12 && y == z && (t'/t-2).abs < 1e-12 &&
      outageSlots (0 : Float) == 2 && outageSlots (0.5 : Float) == 3 &&
      outagePrice rate 0 0 1 == 0 && outagePrice rate 0 1 0 == 0 do
    throw (IO.userError "Outage window or exposure assumed ordered duration components")
  -- Probe the shared arrival calculation with a fixed nominal coupling.
  -- The worst sign of the OU modulation depends on the supplied coefficient.
  for a in [(-2 : Float), 0, 2] do
    let _p : WorldPrior Float := {base with couplingMod := a}
    let regime (t : Float) : Int := if t < 3 then 0 else 1
    let share := stormShare regime (fun _ => 0.5) 0
    unless (share 2 1 - 0.5 * Float.exp (-a.abs)).abs < 1e-12 && share 3 1 == 0 do
      throw (IO.userError "Storm allowance must use the population modulation and expire on redraw")
  let mute (slope cutoff : Float) :=
    let _p : WorldPrior Float := {base with rtt := ⟨1,slope,1⟩}
    forcedMuteProbUpper (Float.acos (-1)) cutoff 2
  unless 0.5 < mute 1 1 && mute 1 1 < 0.75 && mute 0 1 == 0.5 && mute (-1) 1 == 0.5 &&
      mute 1 0 == 1 && 0 < mute 0 (Float.exp 10) && mute 0 (Float.exp 10) < 1e-20 &&
      (fmtTail (mute 0 (Float.exp 10)) 12).startsWith "10^(" && fmtTail 0 12 == "underflow" do
    throw (IO.userError "RTT gate must respect the slope, shared scores and small upper tails")
  let reject (slope : Float) :=
    let _p : WorldPrior Float := {base with rtt := ⟨1,slope,1⟩}
    longRttMass (Float.acos (-1)) 1 6
  unless reject 0 == 0.5 && reject (-1) == 0.25 && 0.5 < reject 1 && reject 1 < 0.75 do
    throw (IO.userError "Long paths use the larger host score with the supplied loading sign")
  -- Equal common and private variances give endpoint correlation 1/2.
  -- The two half-planes at the median intersect in a 120 degree sector.
  -- Its standard Gaussian mass is exactly 1/3. Doubling the deduction
  -- must break that bound at sufficiently fine resolution.
  do
    let _p : WorldPrior Float := {base with
      sharedNetwork := 3, routeRtt := 4,
      privateNetwork := 13, rtt := ⟨1,1,12⟩}
    let pi := Float.acos (-1)
    let v := rttDeviation pi 1 0.5 16
    let pass := bothRttLower pi 1 16
    let fail := forcedMuteProbUpper pi 1 16
    let reject := longRttMass pi 1 16
    let wrong := (orderStrips pi 0 (2 * orderSlope) 16 17).2
    unless 0.5 < reject && reject ≤ 2/3 && 2/3 < 2*wrong &&
        longRttMass pi 1 0 == 0.5 &&
        sharedRttSd == (13 : Float) && pass ≤ 1/3 && 1/3 < 0.25 + 2*v &&
        2/3 ≤ fail && fail < 0.75 && (pass+fail-1).abs < 1e-12 &&
        rttDeviation pi 1 0.5 0 == 0 do
      throw (IO.userError "Shared route variance must be counted exactly once at the median")
  let originalFields ← IO.ofExcept fixture.getObj?
  -- Test the expanded representation before introducing any explicit
  -- shared laws or physical ranges. No scalar or distribution field
  -- may silently fall back to the regression population.
  for (key,value) in originalFields.toList do
    if (decodePrior (.obj (originalFields.erase key))).toOption.isSome then
      throw (IO.userError s!"Accepted missing population parameter {key}")
    if let .obj fields := value then
      for (field,_) in fields.toList do
        let incomplete := fixture.setObjVal! key (.obj (fields.erase field))
        if (decodePrior incomplete).toOption.isSome then
          throw (IO.userError s!"Accepted missing population parameter {key}.{field}")
  let shared := Lean.Json.mkObj [("median",Lean.toJson 2),("logSd",Lean.toJson 1)]
  let common := ["hostSwitchRate", "linkSwitchRate", "channelSwitchRate",
    "hostModulationTime", "linkModulationTime", "deviceModulationTime", "channelModulationTime"]
  let tied := common.foldl (fun acc k => acc.erase k) originalFields
  let sharedJson := Lean.Json.obj ((tied.insert "switchRate" shared).insert "modulationTime" shared)
  let tiedLaw ← IO.ofExcept (decodePrior sharedJson)
  unless tiedLaw.hostSwitchRate.median == 2 && tiedLaw.channelSwitchRate.median == 2 &&
      tiedLaw.linkSwitchRate.median == 2 && tiedLaw.deviceModulationTime.median == 2 &&
      tiedLaw.targetSwitchRate.median == base.targetSwitchRate.median &&
      (decodePrior (sharedJson.setObjVal! "hostSwitchRate" shared)).toOption.isNone &&
      (decodePrior (sharedJson.setObjVal! "linkModulationTime" shared)).toOption.isNone do
    throw (IO.userError "Ambiguous shared or entity-specific distribution")
  let band ← IO.ofExcept (Lean.Json.parse "{\"lower\":0.001,\"upper\":0.1,\"z\":2}")
  let burst ← IO.ofExcept (Lean.Json.parse
    "{\"lower\":0.001,\"upper\":0.1,\"z\":2,\"slope\":0,\"exchangeable\":true}")
  let modified := ((fixture.setObjVal! "target" band).setObjVal! "channelStorm" burst)
    |>.setObjVal! "outlierCap" (Lean.toJson (base.outlierCap / 2))
  let law ← IO.ofExcept (decodePrior modified)
  for (k,v) in [("extra", Lean.toJson 1), ("selfRtt", Lean.toJson 1), ("selfSpread", Lean.toJson 1),
      ("target", Lean.Json.null), ("startupStd", Lean.toJson 0),
      ("target", band.setObjVal! "z" (Lean.toJson 0)),
      ("target", band.setObjVal! "unused" (Lean.toJson 1))] do
    if (decodePrior (fixture.setObjVal! k v)).toOption.isSome then
      throw (IO.userError s!"Invalid prior accepted at {k}")
  let close (a b : Float) := (a - b).abs ≤ 1e-10 * b.abs
  let original :=
    let _p : WorldPrior Float := base
    devOutProbK (0 : Float) 0 0
  let _p : WorldPrior Float := law
  unless close (targetLatencyK (-2 : Float)) 0.001 && close (targetLatencyK (2 : Float)) 0.1 &&
      close (channelStormMean1K 0 (-2 : Float)) 0.001 && close (channelStormMean2K 0 (2 : Float)) 0.1 &&
      close (devOutProbK (0 : Float) 0 0) (original / 2) &&
      close targetFourth (law.target.median ^ 4 * Float.exp (8 * law.target.logSd ^ 2)) do
    throw (IO.userError "Physical quantiles, outlier cap or target moment did not follow the supplied law")
  let drift (pop : WorldPrior Float) (n : Nat) :=
    let _p : WorldPrior Float := pop
    timestampClockRms n (block.toFloat / rate)
  let d := drift law 1
  let largeSkew := {law with skew := {law.skew with logSd := law.skew.logSd * 2}}
  let largeWander := {law with wander := {law.wander with median := law.wander.median * 2}}
  unless drift law 0 == 0 && d > 0 && close (drift law 2) (2*d) &&
      drift largeSkew 1 > d && drift largeWander 1 > d &&
      close (drift {largeWander with skew := {law.skew with median := 2*law.skew.median}} 1) (2*d) do
    throw (IO.userError "Clock RMS did not follow the skew, wander and interval inputs")
  -- Reconstruct the envelope from means and variances. A repeated host
  -- doubles each amplitude and hence quadruples its variance.
  for model in [law, largeSkew, {largeWander with skew := {law.skew with
      median := law.skew.median / 100}}] do
    let _clock : WorldPrior Float := model
    let skewRms := model.skew.median * Float.exp (model.skew.logSd ^ 2)
    let varianceFactor := Float.exp (model.wander.logSd ^ 2)
    let mean := model.wander.median * varianceFactor.sqrt
    let variance := mean ^ 2 * (varianceFactor - 1)
    let separate := (Float.sqrt 2 * skewRms + 4 * mean) ^ 2 + 4 * variance
    let repeated := (4 * mean) ^ 2 + 8 * variance
    let upper := Float.sqrt (max separate repeated)
    unless close (pairLogRateRms : Float) upper &&
        upper < Float.sqrt 2 * skewRms + 4 * mean * varianceFactor.sqrt do
      throw (IO.userError "Relative clock moment lost the independent or repeated wander bands")
  let slope (pop : WorldPrior Float) :=
    let _p : WorldPrior Float := pop
    (wanderPairSq : Float)
  let slowShort := {law with shortBand := {law.shortBand with median := 2*law.shortBand.median}}
  let slowLong := {law with longBand := {law.longBand with median := 2*law.longBand.median}}
  unless close (slope largeWander) (4*slope law) &&
      slope slowShort < slope law && slope slowLong < slope law &&
      close (slope {slowShort with longBand := slowLong.longBand}) (slope law / 4) &&
      close (slope {law with shortBand := law.longBand, longBand := law.shortBand}) (slope law) do
    throw (IO.userError "Wander slope must use both time distributions and the amplitude law")
  let sample : TimestampTerms Float := ⟨1,0,0,0,0⟩
  unless close (sample.fullWindowSq 2 (1/4)) 2 && close (sample.fullWindowSq 2 0) 1 do
    throw (IO.userError "Full-window cap must charge outliers in the second moment")
  -- With unit loadings and peak logit −2, order two uses η = 1/2.
  -- In three reports there are three pairs that can spoil the median.
  for gain in [(-1 : Float), 1] do
    let _test : WorldPrior Float := {law with
      outlierCap := 1/4, outlier := ⟨-3, 1, 1⟩, outlierMod := gain}
    unless close (outlierTilt 2) 0.5 && close (outlierMajority 0) (Float.exp (-1) / 4) &&
        close (outlierMajority 1) (3 * Float.exp (-1) / 16) &&
        close (captureOutlierRisk 1 1) (9 * Float.exp (-1) / 16) &&
        close (captureOutlierRisk 1 10) 1 &&
        (outlierScan 1 2 : Float × Float × Nat).2.2 == 2 do
      throw (IO.userError "Outlier bound lost the shared score, signed modulation or window size")
  let _saturated : WorldPrior Float := {law with
    outlierCap := 3/4, outlier := ⟨0, 1, 1⟩, outlierMod := 1}
  unless close (outlierTilt 1) 0 && close (outlierMajority 1) 1 &&
      (outlierScan 1 2 : Float × Float × Nat).2.2 == 0 do
    throw (IO.userError "An uninformative outlier bound must retain the probability cap")
  let distinct : WorldPrior Float := {law with
    hostSwitchRate := ⟨2,1⟩, linkSwitchRate := ⟨3,2⟩, channelSwitchRate := ⟨5,3⟩
    shortBand := ⟨4,1⟩, longBand := ⟨8,1⟩, hostJitter := ⟨1,0,1⟩
    linkJitter := ⟨2,-1,1⟩, packetJitter := ⟨4,1,1⟩
    sharedNetwork := 1, privateNetwork := 2, rtt := ⟨2,3,4⟩, routeRtt := 1
    failure := ⟨0,0,1⟩, linkFailureMod := 0, channelFailureMod := 0, retryLimit := 1
    failureCap := 1/2, callback := ⟨2,0,1⟩}
  let _alt : WorldPrior Float := distinct
  do
    -- Cancel each score with a different innovation. Reusing the smooth
    -- propagation law for jumps or link jitter for individual packets fails here.
    let _separate : WorldPrior Float := {distinct with
      pairWander := ⟨2,-1,2⟩, routeJump := ⟨3,2,1⟩, routeRate := ⟨5,2⟩
      directionWander := ⟨7,1,3⟩, routeDirection := -1}
    unless close (dynBasePairAmpK 2 1) 2 && close (dynBaseJmpScaleK 2 (-4)) 3 &&
        close (dynBaseDirAmpK 2 (-1) (-1)) 7 && close (routeJumpRateK 1) (5 * Float.exp 2) &&
        close (txJitScaleK 2 0) 1 && close (ownJitScaleK 2 2) 2 &&
        close (pktJitScaleK 2 (-2)) 4 do
      throw (IO.userError "Propagation, route changes and jitter must use their own scale laws")
  let (a,b,c) := disruptionRates rate block
  let (a',b',c') :=
    let _broad : WorldPrior Float := {distinct with
      loadModulationWidth := 4
      callback := {distinct.callback with median := 2 * distinct.callback.median}}
    disruptionRates rate block
  unless a' > a && b' > b && close c' (16*c) do
    throw (IO.userError "Queue modulation and callback scaling must follow separate inputs")
  let expected := 4 * Float.exp 0.5 + 3 * Float.exp 2 + 5 * Float.exp 4.5
  unless close pathRenewalRate expected && close (forecastWander (1 : Float) 2) 1.5 &&
      close jitterSignal.1 8 && close jitterSignal.2 0.25 &&
      scoreFromLog (2 : Float) 0 == 0 && scoreFromLog (2 : Float) (-0.5) == -4 &&
      combineScores (0 : Float) 1 1 0 (-1) == -1 && combineScores (1 : Float) 0 0 (-2) 0 == -2 do
    throw (IO.userError "Forecast does not follow independent family laws or signed slopes")
  -- Shared slopes cancel in the log rate, leaving only the two
  -- independent unit innovations. The work still sees the shared score.
  let (work, starts) := queueMoments (0.5 : Float) 1 1 ⟨-1,1,1⟩ ⟨1,1,1,1⟩
  unless close work (Float.exp 1 / 2) && close starts (Float.exp 1) &&
      close rttLogVariance (3^2 * (1 + 4 + 1) + 4^2) && close (rttZ (2 : Float)) 0 &&
      close callbackFourth (24 * 2^4 * Float.exp 12) &&
      close callbackTailFourth ((4 * 2)^4 * Float.exp 8) do
    throw (IO.userError "The analytical moments ignored a change of population")
  for n in [0, 1, 3, 6] do
    let _q : WorldPrior Float := { distinct with
      retryLimit := n
      failure := ⟨-5,-1,1⟩, linkFailureMod := -1, channelFailureMod := 0
      drop := ⟨-6,0,1⟩, dropModWidth := 4 }
    let pi := Float.acos (-1)
    let (drop,mac) := densityLossCaps pi
    let norm := if n == 0 then 1 else n.toFloat * Float.sqrt (12*pi)
    let reflected := ((1 + Float.exp (-1)) / 2)^2
    let expectedDrop := 2 * Float.exp (-4.5) * (reflected - (reflected - Float.exp (-1))/Float.sqrt 3)
    let p : Float := 0.5
    let exhausted := p ^ (n + 1).toFloat
    let backoff := if n == 0 then 0 else (2 : Float) ^ (n-1).toFloat
    let maximumMac := Float.exp (-1) + Float.exp (-3)
    let expectedMac := exhausted * (maximumMac - (maximumMac - 2*Float.exp (-2))/Float.sqrt 3) / norm
    -- With one slot of slack, compare the single-exponential recurrence
    -- against the simulator's distribution of successful backoff sizes.
    let mut delayed := 0.0
    for k in [:n] do
      let slots := (2 : Float) ^ k.toFloat
      let mass := retryMass p 0 fun u => macRetryBackoffK p u == slots
      delayed := delayed + mass * Float.exp (-1 / slots)
    unless close drop expectedDrop && close mac expectedMac && !close mac (2*expectedMac) &&
        macRetryBackoffK p 0 == backoff && macExhaustionK p == exhausted &&
        close (retryDelayMass p 1 1) delayed && retryDelayMass p 1 0 == p - exhausted &&
        retryMass p 0 (fun _ => true) == 1 - exhausted do
      throw (IO.userError s!"Inconsistent retry probabilities at retry limit {n}")
  -- Opposite loadings cancel only when the square of the coefficient
  -- and the host queue are integrated against the same OS draw.
  let _pause : WorldPrior Float := {distinct with
    pauseBias := ⟨2,-1/2,1⟩,
    hostLoadCap := 1/2, osLoad := ⟨-2,1,1⟩, osPause := ⟨2,3,-1,1⟩, loadModulationWidth := 1}
  let (device,peak,avg,weighted) : Float × Float × Float × Float := pauseMoments
  let expected := 4 * Float.exp 2 * (1 - 1 / Float.sqrt 3)
  let raw := ((Float.exp 0.5 + Float.exp (-0.5)) / 2) * Float.exp (1/32)
  let mod := Float.exp (-1) * (raw - (raw-1)/Float.sqrt 3)
  -- With two seconds queued and one new second, a cap of three
  -- is reached exactly. Dropping the interaction would give only 7.
  unless close (pauseWorkSq (4 : Float) 6) 9 && 4 + (6 : Float) / 2 < 9 &&
      close (pauseWorkSq (0 : Float) 6) 3 && close (pauseWorkSq (4 : Float) 0) 4 do
    throw (IO.userError "The clipped queue must retain the interaction between old and new work")
  let pause := pauseWindow (2,0,3) / expected
  unless close device expected && close peak (Float.exp (-0.5) / 2) && close avg (mod * peak) &&
      close weighted (5 * Float.exp 0.5 / 2) && !close peak (Float.exp 0.5 / 2) &&
      close pause (Float.sqrt (16*weighted*pause) + 6*avg) && pause < 16*weighted + 12*avg &&
      close (pauseWindow (2,1,0)) (expected * (1 + 2*Float.exp 0.5) * (16*weighted)) do
    throw (IO.userError "Pause bias must share the OS score and use separate work and redraw windows")
  -- A different spread in each law catches using the wrong Gaussian tilt.
  let _reports : WorldPrior Float := {distinct with
    quantization := ⟨4,1⟩, report := ⟨2,1/3⟩, pauseBias := ⟨3,-1,1/2⟩,
    volatilityCenter := 0, volatilityWidth := 2/3}
  let (q2,g2,g6,b2) : Float × Float × Float × Float := reportMoments
  let reflected := (Float.exp 3 + Float.exp (-3)) / 2 * (Float.exp 0.5 + 0.5)
  let factor := reflected - (reflected-1)/Float.sqrt 3
  unless close q2 (4 * Float.exp 2) && close g2 (4 * Float.exp (20/9)) &&
      close b2 (9 * Float.exp 2.5) && close g6 (960 * Float.exp 2 * factor) &&
      !close g6 (960 * Float.exp 2 * reflected) &&
      !close q2 g2 && !close g6 (15 * g2^3) do
    throw (IO.userError "The device report moments must use the respective population spreads")
  -- For log spread 1/3 a single regime pays exp(2/3) in place
  -- of exp(2). One expected redraw already reaches the marginal cap.
  let halfSwitch := 1 / (4 * Float.exp 0.5)
  let single := 960 * Float.exp (2/3) * factor
  unless close (reportWindowSixth (0 : Float)) single &&
      close (reportWindowSixth halfSwitch) (single * (3/2)^2) &&
      close (reportWindowSixth (1 : Float)) g6 do
    throw (IO.userError "Report noise must charge shared scales, host redraws and the marginal cap")
  let excess := ((Float.exp 1 + Float.exp (-1)) / 2 - 1) * (1 - 1 / Float.sqrt 3)
  unless close Transit.jitterMeanGain (1 + excess * (1/4 + (2/3)^2/12)) &&
      !close Transit.jitterMeanGain (jitterVolatility (1 : Float)) do
    throw (IO.userError "Packet jitter must average both the path and its active volatility")
  let _wide : WorldPrior Float := {_reports with volatilityWidth := 4}
  let wide := (Float.exp 6 + Float.exp (-6)) / 2
  unless close reportVolatilitySixth (wide - (wide-1)/Float.sqrt 3) &&
      close Transit.jitterMeanGain (1 + excess) do
    throw (IO.userError "Wide volatility must still respect the sigmoid range")
  -- The episode amplitude is independent of the active duty fraction.
  -- Increasing the mean duration changes arrivals and load times duration in opposite directions.
  let _bias : WorldPrior Float := {distinct with
    biasLoad := ⟨-3,-1,2⟩, biasCap := 1/2, biasDuration := ⟨4,1⟩, biasSize := ⟨2,1⟩}
  let (workB,frequencyB,durationB,amplitudeB) : Float × Float × Float × Float := biasMoments
  unless close workB (Float.exp (-0.5) / 2) && close frequencyB (1/8) &&
      close durationB 2 && close amplitudeB (4 * Float.exp 2) &&
      !close frequencyB (workB / 4) && !close amplitudeB (4 * Float.exp 1) do
    throw (IO.userError "Timestamp bias must use separate load, duration and amplitude distributions")
  let (active,bound) := biasWindow (1 : Float)
  let (hosts,hostsSq) := regimeCountMoments distinct.hostSwitchRate 1
  let (links,linksSq) := regimeCountMoments distinct.linkSwitchRate 1
  unless close (backlogFactor (1/2 : Float)) 4 && close (backlogFactor (4/5 : Float)) 10 &&
      close hosts (1 + 2 * Float.exp 0.5) && close hostsSq (1 + 6 * Float.exp 0.5 + 4 * Float.exp 2) &&
      close links (1 + 3 * Float.exp 2) && close linksSq (1 + 9 * Float.exp 2 + 9 * Float.exp 8) &&
      active == 1 && close bound (amplitudeB * hosts) && !close bound (amplitudeB * links) do
    throw (IO.userError "Bias windows must use the load cap and host redraws, with activity bounded by one")
  -- At unit duration the pre-window tail and the new arrivals cost
  -- four and one times the load respectively. Keep the test below saturation.
  let _mild : WorldPrior Float := {_bias with biasLoad := ⟨-4,0,0⟩, biasDuration := ⟨1,0⟩}
  let load := Float.exp (-4) / 2
  let (mild, _) := biasWindow (1 : Float)
  unless close mild (5 * load) && !close mild (4 * load) && !close mild (6 * load) do
    throw (IO.userError "A bias window must count pre-existing work and new arrivals exactly once")
  let _saturated : WorldPrior Float := {distinct with
    failure := ⟨1,0,0.01⟩, drop := ⟨1,0,0.01⟩, retryLimit := 2}
  let pi := Float.acos (-1)
  unless retryDensity pi (0.01^2) 2 == 1 && densityLossCaps pi == (1, 1/8) do
    throw (IO.userError "Probability ceilings or the narrow-score fallback failed")
  let sw := ({init := 0} : Jumps Nat).push 1 1
  let draws := sampledParams sw ⟨1⟩ ChannelDraw.count
  unless draws 0 ChannelDraw.firstDuration == draws 0.5 ChannelDraw.firstDuration &&
      draws 0 ChannelDraw.firstDuration != draws 1 ChannelDraw.firstDuration &&
      draws 1 ChannelDraw.firstDuration != draws 1 ChannelDraw.secondDuration do
    throw (IO.userError "Channel duration marks must persist until the next switch and then refresh")

@[noinline] private def testExperimentInputs (cfg : AlgConfig (Fin 3) 2 Float) : IO Unit := do
  -- A large negative budget is subject to the same rounding as a surplus.
  let magnitude : Float := 2^25
  let next := magnitude + 1 / 2^27
  unless agrees magnitude next && agrees (-magnitude) (-next) &&
      !agrees (-magnitude) (1-magnitude) && !agrees magnitude (-magnitude) &&
      !agrees (1/0) (1/0) do
    throw (IO.userError "Signed budgets must agree at one ULP and reject a missing charge")
  let fast ← IO.ofExcept (parseOptions {} ["--block-frames", "48", "--lead-us", "1000",
    "--profile", "Stage", "--score-as", "Video"])
  let audit ← IO.ofExcept (parseOptions {} ["--lead-us","1000","--transit-us","25000"])
  unless audit.windows && audit.transit cfg 0 == 25/1000 &&
      audit.deployment.speakerLead == 1/1000 && fast.transit cfg 0 == cfg.speakerLead 0 &&
      (parseOptions {} ["--transit-us","0"]).toOption.isNone &&
      fast.deployment.capBlock == 48 && fast.deployment.outBlock == 48 &&
      fast.deployment.speakerLead == 1/1000 && fast.scoreAs == some "Video" &&
      (parseOptions {} ["--block-frames","0"]).toOption.isNone &&
      (parseOptions {} ["--lead-us","0"]).toOption.isNone &&
      (parseOptions {} ["--score-as","Video","--score-as","Live"]).toOption.isNone do
    throw (IO.userError "Invalid hardware or duplicate objective accepted")
  let line : Timeline := ⟨2,floats [-1,1,3,5]⟩
  let packets := wireSample #[3,1,2] 1
  unless outputSlots line ⟨0,3,1⟩ == 4 && outputSlots line ⟨1,3,1⟩ == 2 &&
      packets.median == some 2 && packets.p95 == some 3 && packets.lost == 1 &&
      (wireSample #[] 2).p95.isNone do
    throw (IO.userError "Silence must include negative startup only at zero and transit must exclude losses")
  let objective ← IO.ofExcept (selectedPrices "Video")
  let v := { CostVec.zero (K := Float) with tracking := 2, missed := 3 }
  let some tie := trackingTie v objective 7 | throw (IO.userError "Missing tracking crossover")
  let price (x : Float) := v.weightedSum { objective with tracking := x }
  unless price tie == 7 && price (tie+1) > 7 && price (tie/2) < 7 &&
      (trackingTie {v with tracking := 0} objective 7).isNone do
    throw (IO.userError "The tracking crossover must reverse the ranking against silence")

set_option maxHeartbeats 400000 in
def main (args : List String) : IO Unit := do
  if args == ["--help"] then
    IO.println "unified-eval (--prior FILE | --proof-prior) [--runs N] [--seed N] [--warm S] [--history S] [--seconds S] [--drain S]"
    IO.println "             [--mesh-us N] [--bands N] [--cdf-pairs N] [--net-tilt N] [--sync-risk NUM DEN] [--jitter-share NUM DEN] [--jump-refill NUM DEN] [--transit-us N] [--trace-levels] [--price-epoch N | --price-epochs FIRST LAST | --price-rise N | --price-higher N J | --price-admission B R] [--windows] [--limits-only] | --self-test"
    IO.println "--prior FILE reads a complete population law in JSON and reports playback estimates."
    IO.println "--prior FILE --limits-only evaluates timing, static propagation, queue and packet-loss bounds for that law."
    IO.println "--proof-prior selects the unmeasured historical inputs for replay."
    IO.println "--print-proof-prior prints an editable JSON example. No law is selected by default."
    IO.println "--profile NAME selects one row (default all, paired on identical seeds)."
    IO.println "--weights JSON replaces the sweep with one controller and objective. Supply all five nonnegative"
    IO.println "numeric fields sync, latency, tracking, roughness and missed. Excludes --profile."
    IO.println "--score-as NAME prices playback with a named objective. Use Custom for the --weights objective."
    IO.println "--score-weights JSON uses separate prices. With no controller selected, it adds that controller"
    IO.println "to the sweep and compares all results at the supplied prices. Choose one scoring objective."
    IO.println "--block-frames N sets both device block sizes. --lead-us N sets the request lead in microseconds."
    IO.println "The example uses 240 frames and 15000 us. Hardware changes keep the prices below fixed."
    IO.println "--transit-us N sets only the proof's transit budget in microseconds and enables --windows."
    IO.println "The default is the hardware request lead. The budget never reaches the controller."
    IO.println "  Name  sync  latency  tracking  roughness  missed"
    for entry in profiles do
      let w := entry.weights
      IO.println s!"  {entry.name}  {w.sync}  {w.latency}  {w.tracking}  {w.roughness}  {w.missed}"
    IO.println "--sync-risk NUM DEN scales both clock variances at admission (default historical benchmark)."
    IO.println "--jitter-share NUM DEN reserves NUM/DEN of deadline slack for jitter and retries."
    IO.println "--jump-refill NUM DEN allows NUM/DEN extra source frames per elapsed slot beyond the speed limit on restarts."
    IO.println "--dev-win-half H sets the median window to 2H+1 reports for both the controller and the bounds."
    IO.println "--windows scores sender decisions, request deadlines and covered clock error from timestamp exchanges."
    IO.println "--price-higher N J replays grid index J at timer N only if it exceeds every issued deadline."
    IO.println "--price-rise N prices a common increase to held deadlines at sender timer epoch N."
    IO.println "  finiteGain clips the nominal continuation to the score window. commandExtraMs measures stored deadlines."
    IO.println "--price-epoch N replays the forecast proposal at sender timer epoch N (first completed round is 1)."
    IO.println "--price-epochs FIRST LAST prices one change at a time on the same draw and reports the gain beyond waiting."
    IO.println "  With multiple runs, EpochFit trains on the first half and scores the second half. Positive gain favors changing."
    IO.println "--price-admission B R reverses the clock admission bit for speaker R's host at capture block B (both zero-based)."
    IO.println "  Only fresh estimates inside the horizon with an outgoing audio packet qualify. Other draws contribute zero."
    IO.println "--static-runs N samples propagation, interface delay, clock drift and peak beacon buffering."
    IO.println "The first draw is at seed + runs, or at seed with --limits-only."
    IO.println "--static-tilt N overrides --net-tilt for those draws only. Both take signed integers."
    IO.println "Negative shifts sample the lower network tail, useful for inverse RTT with a positive slope."
    IO.println "--history sets the simulated past before device startup (defaults to --warm)."
    IO.println "To rescore a path, keep history, warm + seconds, drain and sampling options fixed."
    IO.println "net-tilt shifts half the global network draws by N standard deviations."
    IO.println "The reported means and standard errors include the likelihood ratio."
    return
  if args == ["--print-proof-prior"] then
    IO.println (← IO.ofExcept replayPrior).pretty
    return
  let (law, replayReports, args) ← match args with
    | "--prior" :: file :: rest => do
      let j ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
      pure (← IO.ofExcept (decodePrior j), false, rest)
    | "--proof-prior" :: rest => do
      pure (← IO.ofExcept (replayPrior >>= decodePrior), true, rest)
    | ["--self-test"] => do
      pure (← IO.ofExcept (replayPrior >>= decodePrior), true, args)
    | _ => throw (IO.userError "Select --prior FILE or --proof-prior. See --help.")
  let _inst : WorldPrior Float := law
  if !replayReports && args == ["--self-test"] then
    throw (IO.userError "Run --self-test on its own. It supplies its own test populations.")
  -- Both evaluator kernels receive the same experiment settings.
  -- Start with one FEC group before accounting for path changes.
  let groupSize := 8
  let o ← IO.ofExcept (parseOptions {} (if args == ["--self-test"] then [] else args))
  if o.priceRequest.isSome && o.limitsOnly then throw (IO.userError "Pricing a sender decision requires playback")
  let dep := o.deployment
  if let some name := o.scoreAs then
    let _ ← IO.ofExcept (selectedPrices name o)
    if o.limitsOnly then throw (IO.userError "Repricing requires playback")
  let tkn : TightKnobs Float :=
    { maxLat := 2.0, syncWin := 15.0, syncRisk := o.syncRisk, syncUpdatePeriod := 1.0, maxReplyLag := 0.5
      ctrlMsgsCap := 22, devWinHalf := o.devWinHalf, devClampTol := 0.025
      ermRoundDur := 10.0, ermWindow := 2, latGrid := 100
      priorBlocks := groupSize, bayesMargin := 0.35, bayesShrink := 0.9, bayesRttWeight := 0.55
      bayesMinZ := -2.5, bayesMaxZ := 3.5, jitCap := 0.2, rttFloor := 5e-5
      fecK := groupSize, fecHighNacks := 4, fecLowNackInv := 100
      retxCooldown := 0.1, retxPace := 0.02, retxRttMult := 2.5, jitterShare := o.jitterShare
      delayPad := 0.002, lqrClampDur := 0.05, lqrGateFrac := 1.0 / 3.0, speedBound := exampleSpeedBound
      jumpRefill := o.jumpRefill }
  let cfg : AlgConfig (Fin 3) 2 Float :=
    { rate := dep.rate, sender := 0, host := fun r => if r.val == 0 then 1 else 2
      device := id, messages := 2000, frames := 500000
      devBlockSize := fun d => if d.isSome then dep.outBlock else dep.capBlock
      capBuffer := dep.capBuffer, speakerLead := fun _ => dep.speakerLead }
  if args == ["--self-test"] then
    testPopulation cfg.rate cfg.capBlock
    testExperimentInputs cfg
    let all ← IO.ofExcept (selectedProfiles {})
    testProfilePrices
    -- At d = 112/48000, d * (1000 + 51e6*d) is exactly 280 in ℝ.
    -- A rounded root can fall on either side of the integer. At 281
    -- the root is strictly between frames 112 and 113.
    let tiePrice (x : Float) := x * (1000 + 51e6*x)
    unless restartBudgetValid 0 1 0 && restartBudgetValid 1 0 0 && !restartBudgetValid (1/2) 1 0 &&
        restartFits 1 280 48000 tiePrice 112 && restartFits 1 281 48000 tiePrice 112 &&
        !restartFits 1 281 48000 tiePrice 111 && !restartFits 1 281 48000 tiePrice 113 do
      throw (IO.userError "The restart check must tolerate a rounded tie and detect an incorrect frame")
    testPlaybackComparison
    let names := all.map (·.name)
    unless names == profiles.map (·.name) && names.eraseDups == names do
      throw (IO.userError "Default sweep must include every profile in order")
    let mut seen : List String := []
    for entry in profiles do
      let name := entry.name
      if let some ref := entry.relativeTo then
        unless seen.contains ref do throw (IO.userError s!"Missing earlier profile {ref}")
      seen := name :: seen
      let opts ← IO.ofExcept (parseOptions {} ["--profile", name])
      let batch ← IO.ofExcept (selectedProfiles opts)
      unless batch.map (·.name) == [name] do
        throw (IO.userError "Single-profile selection changed the sweep")
    let one : CostVec Float := {CostVec.zero with missed := 1}
    let two := one.scale 2
    let changes ← IO.ofExcept (pairedCosts [one,two] [two,one])
    unless changes.map (·.missed) == [-1,1] &&
        (pairedCosts [one] [two,one]).toOption.isNone do
      throw (IO.userError "Paired measurements must preserve seed order, sign and count")
    if (selectedProfiles {profile := some ""}).toOption.isSome then
      throw (IO.userError "Unknown profiles must fail")
    let shifts ← IO.ofExcept (parseOptions {} ["--net-tilt", "-1", "--static-tilt", "-2"])
    unless shifts.netTilt == -1 && shifts.staticTilt == some (-2) do
      throw (IO.userError "Signed network shifts were lost")
    let single ← IO.ofExcept (parseOptions {} ["--dev-win-half", "0"])
    unless single.devWinHalf == 0 && (parseOptions {} ["--dev-win-half", "-1"]).toOption.isNone do
      throw (IO.userError "Device window half-width must be a natural number")
    let many ← IO.ofExcept (parseOptions {} ["--price-epochs","2","4"])
    unless many.priceRequest == some (.epoch 2) && many.priceThrough == some 4 &&
        (parseOptions many ["--price-epoch","3"]).toOption.isNone &&
        (parseOptions {} ["--price-epochs","0","3"]).toOption.isNone &&
        (parseOptions {} ["--price-epochs","3","2"]).toOption.isNone do
      throw (IO.userError "Epoch pricing requires one inclusive ordered range")
    let paired ← IO.ofExcept (parseOptions {} ["--price-admission", "0", "1"])
    unless paired.priceRequest == some (.admission 0 1) &&
        (parseOptions paired ["--price-epoch","2"]).toOption.isNone &&
        (parseOptions paired ["--price-epochs","1","2"]).toOption.isNone &&
        (parseOptions paired ["--price-rise","2"]).toOption.isNone &&
        (parseOptions paired ["--price-higher","2","3"]).toOption.isNone &&
        (parseOptions {} ["--price-higher","2","0"]).toOption.isNone &&
        (parseOptions {} ["--price-higher","2","3"]).toOption.map Options.priceRequest == some (some (.higher 2 3)) &&
        (parseOptions {} ["--price-rise","0"]).toOption.isNone &&
        (parseOptions {} ["--price-rise","2"]).toOption.map Options.priceRequest == some (some (.rise 2)) &&
        (parseOptions paired ["--price-admission","2","0"]).toOption.isNone &&
        (parseOptions {} ["--price-admission","1"]).toOption.isNone do
      throw (IO.userError "Expected a single handover and destination")
    let risk ← IO.ofExcept (parseOptions {} ["--sync-risk", "3", "2"])
    unless risk.syncRisk == 3/2 &&
        (parseOptions {} ["--sync-risk", "1", "0"]).toOption.isNone &&
        (parseOptions {} ["--sync-risk", "-1", "1"]).toOption.isNone do
      throw (IO.userError "Sync risk must be a nonnegative multiplier with positive denominator")
    let refill ← IO.ofExcept (parseOptions {} ["--jump-refill", "1", "8"])
    unless refill.jumpRefill == 1/8 && (parseOptions {} ["--jump-refill", "1", "0"]).toOption.isNone do
      throw (IO.userError "Jump allowance must be nonnegative with a positive denominator")
    let share ← IO.ofExcept (parseOptions {} ["--jitter-share", "3", "8"])
    unless share.jitterShare == 3/8 &&
        (parseOptions {} ["--jitter-share", "1", "0"]).toOption.isNone &&
        (parseOptions {} ["--jitter-share", "2", "1"]).toOption.isNone do
      throw (IO.userError "Jitter share must be a fraction between zero and one")
    return ← selfTest cfg tkn
  let batch ← IO.ofExcept (selectedProfiles o)
  let showWeights (label : String) (w : EvalWeights Float) : IO Unit := do
    let number (x : Float) := (positiveNumber x).compress
    IO.println (s!"{label} weights sync={number w.sync} latency={number w.latency} tracking={number w.tracking} " ++
      s!"roughness={number w.roughness} missed={number w.missed}")
  if let some w := o.weights then showWeights "Custom" w
  if let some w := o.scoreWeights then showWeights "Comparison" w
  if o.staticTilt.isSome && o.staticRuns == 0 then
    throw (IO.userError "Use --static-tilt with positive --static-runs")
  if o.runs == 0 || o.seconds == 0 || o.meshUs == 0 || o.bands == 0 || o.drain == 0 then
    throw (IO.userError "Use positive runs, seconds, mesh-us, bands and drain")
  IO.println s!"Controller sync risk multiplier {fmtF tkn.syncRisk 12}"
  IO.println (s!"Hardware rate={dep.rate} blockFrames={cfg.capBlock} " ++
    s!"speakerLeadUs={fmtF (1e6*dep.speakerLead)} lookahead={dep.lookahead}")
  if let some n := o.transitUs then
    IO.println s!"Analysis transit budget {n} us from the earliest capture handover."
  if replayReports then
    IO.println "Prior: unmeasured historical inputs selected explicitly for replay."
  else if o.limitsOnly then
    printTimestampBounds cfg tkn "Population"
    for entry in batch do
      let label := entry.name
      let weights := entry.weights
      let p := deriveParams cfg dep.lookahead weights tkn
      reportRenewalForecast cfg p label
      let b := baseRttCeiling p.syncBudget tkn.maxReplyLag
      let rx ← reportReceiver cfg label weights
      let (capture,room) ← reportCapture cfg tkn.speedBound dep.lookahead label weights o.cdfPairs
      reportComparison label cfg p o.seconds.toFloat (max rx capture) weights o.cdfPairs (o.transit cfg)
      let _ ← reportForcedMiss cfg.rate b weights.missed o.cdfPairs label
      let _ ← reportStatic cfg o label b room tkn weights
      printClockBounds cfg p label
      if 1 < cfg.capBuffer && freshCapacity cfg p then reportTransit cfg p label o
    return ← reportPopulationLimits cfg.rate cfg.capBlock
  else
    IO.println s!"Prior: supplied law. Target median {fmtF (1000 * targetLatencyK (0 : Float)) 6} ms, expected decision renewal rate {fmtF (decisionRenewalRate : Float) 9} /s."
  if o.limitsOnly then
    IO.println "Float evaluation of the bounds. No playback trajectories."
  else
    IO.println "Finite-horizon Float simulation of stepHost. No certified numerical rates or oracle simulation."
    IO.println (s!"H=3 R=2 rate={dep.rate} runs={o.runs} seed={o.seed} warm={o.warm}s history={o.history.getD o.warm}s " ++
      s!"score={o.seconds}s drain={o.drain}s mesh={o.meshUs}us bandSteps={o.bands} netTilt={o.netTilt} priorBlocks={tkn.priorBlocks}")
    IO.println "SE is the between-seed standard error. Finite past and drain bias are excluded."
    IO.println "OutputGaps rows count actual slots per speaker. Runs and longestSlots are clipped to the score window."
    IO.println "Barriers count timely callbacks forced to miss a slot given the last rendered position and arrivals."
    IO.println "Shortage counts misses beyond late slots across callbacks. Service reserve uses the larger count."
    IO.println "Run counts and lengths are diagnostics. Each silent slot counts as one miss regardless of grouping."
    IO.println "Continuity ignores the drain. Muted percent pools speaker slots per draw."
    if o.netTilt != 0 then
      IO.println "Output continuity and Repriced use unnormalized likelihood weights. Estimates can exceed the physical range."
    IO.println "Playback rows are raw per seed. Wire delays are one-way for delivered fresh audio packets."
    IO.println "Repriced rows include likelihood weights. A positive saving means lower loss than silence."
    if o.scoreAs.isSome then
      IO.println "SpeakerSaving includes pending roughness. onlySpeakerLoss keeps this output and charges all other speakers as muted."
      IO.println "FullTiming rows price complete source coverage with independent delays. They omit sync, misses and roughness."
    if o.warm.toFloat < max tkn.syncWin (tkn.ermRoundDur*tkn.ermWindow.toFloat) then
      IO.println "Warning: warm-up shorter than the configured learning history."
  IO.println s!"Fraction of deadline slack for jitter and retries {fmtF tkn.jitterShare 9}"
  let mut results : List (String × List PlaybackSample) := []
  for entry in batch do
    let costs ← runWeightProfile cfg dep.lookahead tkn o entry.name entry.weights replayReports
    if !o.limitsOnly && o.profile.isNone && o.weights.isNone then
      if let some ref := entry.relativeTo then
        let some baseline := results.lookup ref
          | throw (IO.userError s!"Missing reference profile {ref}")
        let delta ← IO.ofExcept (pairedCosts (sampleCosts costs) (sampleCosts baseline))
        IO.println s!"Paired physical differences, {entry.name} minus {ref}, same seeds"
        reportCosts (fun f => summarizeSamples (delta.map f) 0)
      if o.scoreAs.isSome || batch.any (fun p => p.relativeTo == some entry.name) then
        results := (entry.name,costs) :: results
  if let some name := o.scoreAs then
    if o.profile.isNone && o.weights.isNone then
      let some own := results.lookup name | throw (IO.userError s!"Missing playback for {name}")
      let w ← IO.ofExcept (selectedPrices name o)
      let others := results.reverse.filter fun row => row.1 != name
      for (t,i) in own.zipIdx do
        let rows ← others.mapM fun (label,ts) => do
          let some x := ts[i]? | throw (IO.userError "Missing seed in paired playback")
          pure (label,x)
        let verdict ← IO.ofExcept (comparePlaybacks w t rows)
        IO.println s!"Observed comparison {name} seed={o.seed+i}, {verdict}"
      for (label,other) in others do
        let delta ← IO.ofExcept (pairedCosts (sampleCosts own) (sampleCosts other))
        IO.println (s!"Same objective {name}, saving /s using {label} instead of {name} " ++
          summarizeSamples (delta.map fun d => d.weightedSum w) 0)
