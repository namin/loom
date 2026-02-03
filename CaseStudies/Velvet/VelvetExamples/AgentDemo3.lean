/-
  Agentic Demo 3: Integer Division (divMod)

  The agent attempts to sketch divMod with two holes:
    • Initialization: what should q and r start at?
    • Loop body: how should q and r be updated each iteration?

  This example reveals an important limitation: in partial correctness,
  loop body holes produce no obligations — `pure ()` trivially preserves
  any invariant (the program just doesn't terminate). The agent must
  adapt its strategy.

  Lesson: under partial correctness, a fully empty loop body hole produces
  no obligations. The workarounds are:
    • Partially fill the body and hole out the rest (attempt 2 below)
    • Use total correctness, where the decreasing measure forces the hole
      to actually do something (see AgentDemo3t.lean)
-/
import CaseStudies.Velvet.Std
import CaseStudies.Velvet.Hole

set_option loom.semantics.termination "partial"
set_option loom.semantics.choice "demonic"

-- ════════════════════════════════════════════════════════════════════════════
-- ATTEMPT 1: Two holes (init + loop body)
-- ════════════════════════════════════════════════════════════════════════════

section attempt1

method divModAttempt1 (a : Int) (b : Int) (mut q : Int) (mut r : Int) return (u : Unit)
  require a ≥ 0
  require b > 0
  ensures a = b * q + r
  ensures 0 ≤ r ∧ r < b
do
  hole! "initialize q and r"
  while b ≤ r
    invariant a = b * q + r
    invariant 0 ≤ r
  do
    hole! "update q and r"
  return

-- Probe: what obligations do we get?
prove_partial divModAttempt1 by loom_solve

-- Result: only the INIT hole produces obligations:
--
--   □0: { a : ℤ, b : ℤ, qOld : ℤ, rOld : ℤ, require_1 : b > 0, require_2 : a ≥ 0 }
--       hole { a = b * qOld + rOld }
--
--   □0: { ... } hole { 0 ≤ rOld }
--
-- The LOOP BODY hole produces nothing! Since hole! = pure (), it doesn't
-- modify state, so the invariant is trivially preserved. Under partial
-- correctness, that's all that's needed — the no-op loop is fine.

end attempt1

-- ════════════════════════════════════════════════════════════════════════════
-- ATTEMPT 2: Partially fill, leave a targeted hole
-- ════════════════════════════════════════════════════════════════════════════
--
-- Strategy: fill the init from attempt 1's obligations (q := 0, r := a),
-- and in the loop body, commit to r := r - b but leave the rest as a hole.
-- The incomplete body breaks the invariant, and the unsolved goal tells
-- the agent what's missing.

section attempt2

method divModAttempt2 (a : Int) (b : Int) (mut q : Int) (mut r : Int) return (u : Unit)
  require a ≥ 0
  require b > 0
  ensures a = b * q + r
  ensures 0 ≤ r ∧ r < b
do
  -- Filled from attempt 1: { a ≥ 0 } hole { a = b*q + r ∧ 0 ≤ r }
  -- Solution: q := 0, r := a gives a = b*0 + a and 0 ≤ a ✓
  q := 0
  r := a
  while b ≤ r
    invariant a = b * q + r
    invariant 0 ≤ r
  do
    r := r - b
    hole! "restore invariant after decrementing r"
  return

prove_partial divModAttempt2 by loom_solve

-- Result: now we get an obligation from the loop body:
--
--   □0: { a : ℤ, b : ℤ, qOld : ℤ, rOld : ℤ,
--          require_1 : b > 0, require_2 : a ≥ 0,
--          r : ℤ,
--          invariant_1 : a = b * 0 + r,    ← q has been inlined as 0
--          invariant_2 : 0 ≤ r,
--          if_pos : b ≤ r }
--       hole
--       { a = b * 0 + (r - b) }
--
-- Reading this: after r := r - b, the invariant requires a = b*q + r,
-- which with q = 0 becomes a = r - b. But from invariant_1 we know a = r,
-- so a = r - b means b = 0 — contradiction with b > 0.
--
-- The obligation is unsatisfiable with pure (), confirming the hole needs
-- real code. The fix: increment q so the invariant becomes
-- a = b * 1 + (r - b) = r, which matches invariant_1. → q := q + 1.

end attempt2

-- ════════════════════════════════════════════════════════════════════════════
-- STEP 3: Fill and verify
-- ════════════════════════════════════════════════════════════════════════════
--
-- From the obligations:
--   Attempt 1, init hole: q := 0, r := a  (satisfies a = b*0 + a and 0 ≤ a)
--   Attempt 2, body hole: q := q + 1      (restores a = b*q + r after r -= b)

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
  do
    r := r - b
    q := q + 1
  return

prove_filled divMod by loom_solve

end divModFilled
