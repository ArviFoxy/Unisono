# Design principles

**Use one framework for the whole problem.**

[UnifiedWorld](lean/Unisono/Spec/Models/UnifiedWorld.lean) supplies one
probability law for each known deployment. Evaluate estimation and control
together on the five [objectives](lean/Unisono/Spec/Objectives.lean).
Propose changes to this specification for review if it misses an important
physical effect. A theorem about an isolated component contributes to a
streaming guarantee only when its hypotheses and conclusion connect to
that guarantee.

**What a node knows is part of the problem.**
A node acts only on information available to it locally: its own clock, its own audio device, the messages it actually receives (with their delays and losses), and settings fixed in advance. The specification's solution type enforces this constraint in Lean, and the simulator and all analyses follow the same rule. Centralized and oracle designs remain useful as benchmarks because they set limits that no real system can beat, and their numbers are always labeled as such.

*Why:* Giving a node information it cannot have makes a design appear better than it can be in practice, without that advantage being obvious in the final numbers. An instantaneous average across all receivers, a central solver with access to every link, or the simulator's true noise parameters all improve measured performance, yet none of them is available on a real network. Including information constraints in the problem statement keeps these approaches separated as benchmarks rather than allowing them to distort evaluations of real designs.

**Share the implementation that each result describes.**

The research controller and its proofs use shared Lean kernels instantiated
at `Float` for native experiments and at `ℝ` for analysis. Keep the
deployment contract, algorithm parameters, and objective weights explicit.
Account for numerical and sampling error when connecting a finite run to a
mathematical guarantee.

For shipped code, prove properties of the Aeneas translation of the Rust
core. Run the production engines in `unisono-sim`. The harness supplies
clocks, devices, network faults, and scoring. Its deterministic fixtures
support integration tests and reproducible regressions. They do not define
the research prior.

**Name the evidence and assumptions behind each claim.**

State a theorem's deployment, information, and parameter conditions.
For empirical results report the configuration and variation across seeds.
Show sensitivity to assumptions the controller cannot observe. Keep the
README and proof guide current. Distinguish a pathwise identity, a
full-prior guarantee, and a simulated estimate.

**Use the specified cost for optimality.**

Lower weighted cost is better. `UnifiedOptimalWithin` measures an additive
gap against every admissible competitor under the same prior. Keep all
five weights symbolic. Report unresolved terms and compare against a
strictly positive floor and silence before claiming a useful networked
optimality guarantee.
