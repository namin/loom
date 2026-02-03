# [Olive](https://github.com/namin/olive): Agentic Programming with Velvet

Olive adds partial programs with holes to Velvet. An agent sketches a program with `hole!` placeholders, probes for obligations via `prove_partial`, fills the holes guided by the tight conditions, and verifies the result with `prove_filled`.

## Implementation

- [`Hole.lean`](../Hole.lean) — `hole!` syntax, `prove_partial`, `prove_filled`, and the `report_and_sorry` tactic that collects unsolved goals as obligations.
- [`HoleExamples.lean`](HoleExamples.lean) — Basic examples (max, addOne) from the Hole.lean module.

## Agent Demos

- [`AgentDemo.lean`](AgentDemo.lean) — Sort two integers. The basic sketch/probe/fill/verify loop on a simple if-else with two holes.
- [`AgentDemo2.lean`](AgentDemo2.lean) — Sort three integers. Six branches, six holes. The tight branch conditions (`if_pos`, `if_neg` chains) make it mechanical to read off which permutation goes where.
- [`AgentDemo3.lean`](AgentDemo3.lean) — Integer division (partial correctness). Reveals that loop body holes produce no obligations under partial correctness, since `pure ()` trivially preserves any invariant. Shows the workaround: partially fill the body and hole out the rest.
- [`AgentDemo3t.lean`](AgentDemo3t.lean) — Integer division (total correctness). The decreasing measure forces the loop body hole to produce an obligation (`rOld.toNat < rOld.toNat`), resolving the partial correctness limitation.
