/-
  Agentic Demo 3t: Integer Division under Total Correctness

  Same divMod as AgentDemo3 but with total correctness. Under partial
  correctness, loop body holes produced no obligations (a no-op loop is
  vacuously correct). Under total correctness, the loop must also prove
  a decreasing measure — and `pure ()` can't decrease anything.
-/
import CaseStudies.Velvet.Std
import CaseStudies.Velvet.Hole

set_option loom.semantics.termination "total"
set_option loom.semantics.choice "demonic"

-- ════════════════════════════════════════════════════════════════════════════
-- STEP 1: Sketch with two holes
-- ════════════════════════════════════════════════════════════════════════════

section divModSketch

method divModSketch (a : Int) (b : Int) (mut q : Int) (mut r : Int) return (u : Unit)
  require a ≥ 0
  require b > 0
  ensures a = b * q + r
  ensures 0 ≤ r ∧ r < b
do
  hole! "initialize q and r"
  while b ≤ r
    invariant a = b * q + r
    invariant 0 ≤ r
    done_with r < b
    decreasing r.toNat
  do
    hole! "update q and r"
  return

-- ════════════════════════════════════════════════════════════════════════════
-- STEP 2: Probe
-- ════════════════════════════════════════════════════════════════════════════
--
-- Now we get THREE obligations — unlike partial correctness, the loop body
-- hole is no longer vacuously satisfied:
--
--   □0: { b > 0, a ≥ 0 } hole { a = b * qOld + rOld }          ← init
--   □0: { b > 0, a ≥ 0 } hole { 0 ≤ rOld }                     ← init
--   □0: { a = b * qOld + rOld, 0 ≤ rOld, b ≤ rOld }
--       hole { rOld.toNat < rOld.toNat }                        ← loop body!
--
-- The loop body obligation asks for rOld.toNat < rOld.toNat — the
-- decreasing measure must strictly decrease. Since pure () doesn't change
-- r, this is literally x < x, which is false. The hole must modify r to
-- make it smaller.

prove_partial divModSketch by loom_solve

end divModSketch

-- ════════════════════════════════════════════════════════════════════════════
-- STEP 3: Fill and verify
-- ════════════════════════════════════════════════════════════════════════════
--
-- Init obligations → q := 0, r := a
-- Loop body obligation → must decrease r. Setting r := r - b and q := q + 1
-- gives (r - b).toNat < r.toNat (since b > 0 and b ≤ r).

section divModFilled

method divMod (a : Int) (b : Int) (mut q : Int) (mut r : Int) return (u : Unit)
  require a ≥ 0
  require b > 0
  ensures a = b * q + r
  ensures 0 ≤ r ∧ r < b
do
  q := 0
  r := a
  while b ≤ r
    invariant a = b * q + r
    invariant 0 ≤ r
    done_with r < b
    decreasing r.toNat
  do
    r := r - b
    q := q + 1
  return

prove_filled divMod by loom_solve

end divModFilled
